module

public import DogeLib.Script.Proofs.Segment

/-!
# Proofs: skipped blocks of `Script.Eval`

What the loop of `EvalScript` does to bytes in a branch that does not execute.
`evalUntil` is the run to a cursor, from `DogeLib.Script.Proofs.Segment`.

## What a skipped instruction still does

Core checks every instruction before it tests `fExec` (D3, lines 280 to 304), and checks the stacks after it (lines 1033 and 1034).
So a skipped instruction can still fail:

| Check | Error | Hypothesis that excludes it |
| --- | --- | --- |
| A short push | `BAD_OPCODE` | `SkippedBlock`: the bytes are whole instructions |
| More than 520 pushed bytes | `PUSH_SIZE` | `SkippedBlock.op` |
| More than 201 counted opcodes | `OP_COUNT` | `s.opCount + n ≤ maxOpsPerScript` |
| A disabled opcode | `DISABLED_OPCODE` | `SkippedBlock.op` |
| `OP_VERIF` or `OP_VERNOTIF` | `BAD_OPCODE` | `SkippedBlock.op`: the opcode lies outside `0x63` to `0x68` |
| More than 1,000 stack items | `STACK_SIZE` | `s.WithinStackLimit` |

`OP_IF`, `OP_NOTIF`, `OP_ELSE` and `OP_ENDIF` run in a skipped branch too, and change the conditional stack.
Every other opcode only counts.
A skipped `OP_CHECKMULTISIG` adds no key count, a skipped `OP_CODESEPARATOR` leaves the separator cursor, and no skipped opcode reads the checker.

## The theorems

- `SkippedBlock d block d' n`: `block` is a sequence of whole instructions that pass the checks above.
  Its conditionals take the nesting depth from `d` to `d'` and never go below 0, and `n` of its opcodes count.
- `evalUntil_skippedBlock`: below a false entry of the conditional stack, the run over `block` changes the `d` entries above that entry into `d'` entries.
  It moves the cursor past the block and adds `n` to the opcode count, and changes nothing else.
- `evalUntil_skipped`: for `d = d' = 0` and any skipped branch, only the cursor and the opcode count change.
- `evalUntil_if_skipped`: `OP_IF body OP_ENDIF` on a false condition, and `OP_NOTIF body OP_ENDIF` on a true one, pop the condition and skip `body`.
- `evalUntil_else_skipped`: `OP_ELSE body OP_ENDIF` after a taken branch skips `body` and closes the conditional.
- `SkippedBlock.opcode`, `SkippedBlock.push`, `SkippedBlock.conditional`, `SkippedBlock.lift`: the blocks of one opcode, one push and one nested conditional, and a block at a greater depth.

Each theorem holds for every checker, also for no checker, and gives the same state.
With no checker, an executed signature opcode is `unsupported`, and so is an executed lock-time opcode with its flag set (`execOpcode_signature_none`, `execOpcode_cltv`, `execOpcode_csv`).
So no instruction of a skipped block reaches a checker call.

These theorems are statements about the definitions. They do not say that the definitions match Core.
-/

@[expose] public section

namespace DogeLib.Script

open DogeLib.Transaction

variable {checker : Option SignatureChecker} {flags : UInt32} {script : List UInt8}

/--
`SkippedBlock d block d' n`: the bytes `block` are whole instructions that a skipped branch passes over.
`d` is the number of conditionals that the block may close or switch: the entries of the conditional stack above the false entry that makes the branch skipped.
`d'` is that number after the block, and `n` is the number of its opcodes above `OP_16`, which count toward `MAX_OPS_PER_SCRIPT`.

The constructors follow Core's loop (D3, lines 282 to 304 and 437 to 476):

- `op`: an instruction outside `OP_IF` to `OP_ENDIF`. It pushes at most 520 bytes and is not disabled.
  The range `0x63` to `0x68` also holds `OP_VERIF` and `OP_VERNOTIF`, which give `BAD_OPCODE` in a skipped branch, so no constructor admits them.
- `opIf`: `OP_IF` or `OP_NOTIF` opens a conditional.
- `opElse`: `OP_ELSE` switches a conditional that the block may switch, so the depth is at least 1.
- `opEndif`: `OP_ENDIF` closes such a conditional.
- `append`: one block after another.
-/
inductive SkippedBlock : Nat → List UInt8 → Nat → Nat → Prop where
  /-- The empty block. -/
  | nil (d : Nat) : SkippedBlock d [] d 0
  /-- One instruction outside `OP_IF` to `OP_ENDIF` that pushes at most 520 bytes and is not disabled. -/
  | op (d : Nat) {o : UInt8} {lengthField data : List UInt8} :
      InstructionEncoding o lengthField data → data.length ≤ maxScriptElementSize → isDisabled o = false →
      (o < 0x63 ∨ 0x68 < o) → SkippedBlock d (o :: lengthField ++ data) d (countOp o 0)
  /-- `OP_IF` (`0x63`) or `OP_NOTIF` (`0x64`): one conditional more. -/
  | opIf (d : Nat) {o : UInt8} : (o = 0x63 ∨ o = 0x64) → SkippedBlock d [o] (d + 1) 1
  /-- `OP_ELSE` (`0x67`) at a depth of at least 1. -/
  | opElse (d : Nat) : SkippedBlock (d + 1) [0x67] (d + 1) 1
  /-- `OP_ENDIF` (`0x68`): one conditional fewer. -/
  | opEndif (d : Nat) : SkippedBlock (d + 1) [0x68] d 1
  /-- One block and then another. -/
  | append {d₁ d₂ d₃ m n : Nat} {x y : List UInt8} :
      SkippedBlock d₁ x d₂ m → SkippedBlock d₂ y d₃ n → SkippedBlock d₁ (x ++ y) d₃ (m + n)

/--
The run over a skipped block.
Let `block` be a `SkippedBlock` from depth `d` to depth `d'` with `n` counted opcodes, at the cursor of `s`.
Let the conditional stack of `s` be `v ++ w`, where `v` has a false entry and `w` has `d` entries.
Let the opcode count stay at most 201, and let `s` be within the stack limit.
Then the run to the end of the block succeeds, for every checker.
The final state is `s` with the cursor after the block, the opcode count raised by `n`, and the conditional stack `v ++ w'`, where `w'` has `d'` entries.
Both stacks and the separator cursor are those of `s`.
-/
theorem evalUntil_skippedBlock {d d' n : Nat} {block : List UInt8} (h : SkippedBlock d block d' n) :
    ∀ {s : ExecState} {tail : List UInt8} {v w : List Bool}, script.drop s.pc = block ++ tail →
      s.vfExec = v ++ w → w.length = d → false ∈ v →
      s.opCount + n ≤ maxOpsPerScript → s.WithinStackLimit →
      ∃ w', w'.length = d' ∧ evalUntil checker flags script (s.pc + block.length) s =
        .ok { s with pc := s.pc + block.length, opCount := s.opCount + n, vfExec := v ++ w' } := by
  induction h with
  | nil d =>
    intro s tail v w hd hv hw hf hc hl
    refine ⟨w, hw, ?_⟩
    rw [evalUntil_of_le (by simp)]
    cases s
    simp_all
  | @op d o lf data henc hp hdis hop =>
    intro s tail v w hd hv hw hf hc hl
    refine ⟨w, hw, ?_⟩
    have hx : s.fExec = false := by rw [fExec_eq_false_iff, hv]; simp [hf]
    have hr := readInstruction_of_drop henc hd
    rw [evalUntil_step (by simp) (Nat.le_refl _) hr,
      evalInstruction_skipped hx hop hp (by rw [countOp_eq_add]; exact hc) hdis hl]
    simp only [countOp_eq_add o s.opCount, ← hv]
  | @opIf d o ho =>
    intro s tail v w hd hv hw hf hc hl
    refine ⟨w ++ [false], by simp [hw], ?_⟩
    have hx : s.fExec = false := by rw [fExec_eq_false_iff, hv]; simp [hf]
    have hc' : countOp o s.opCount = s.opCount + 1 := by rcases ho with rfl | rfl <;> simp [countOp]
    have hl' := hl
    simp only [ExecState.WithinStackLimit] at hl'
    simp only [List.length_singleton]
    rw [evalUntil_op (rest := tail) (by simpa using hd) (by rcases ho with rfl | rfl <;> decide)
      (.inr (by rcases ho with rfl | rfl <;> decide)) (by rw [hc']; exact hc)
      (by rcases ho with rfl | rfl <;> decide), hx, execOpcode_if_skipped ho]
    simp [Nat.not_lt.mpr hl', hc', hv]
  | opElse d =>
    intro s tail v w hd hv hw hf hc hl
    have hne : w ≠ [] := by intro h; simp [h] at hw
    have hw' : w = w.dropLast ++ [w.getLast hne] := (List.dropLast_concat_getLast hne).symm
    refine ⟨w.dropLast ++ [!w.getLast hne], by simp [hw], ?_⟩
    have hl' := hl
    simp only [ExecState.WithinStackLimit] at hl'
    simp only [List.length_singleton]
    rw [evalUntil_op (rest := tail) (by simpa using hd) (by decide) (.inr (by decide))
      (by simpa [countOp] using hc) (by decide),
      execOpcode_else (v := v ++ w.dropLast) (b := w.getLast hne)
        (by rw [List.append_assoc, ← hw']; exact hv)]
    simp [Nat.not_lt.mpr hl', countOp]
  | opEndif d =>
    intro s tail v w hd hv hw hf hc hl
    have hne : w ≠ [] := by intro h; simp [h] at hw
    have hw' : w = w.dropLast ++ [w.getLast hne] := (List.dropLast_concat_getLast hne).symm
    refine ⟨w.dropLast, by simp [hw], ?_⟩
    have hl' := hl
    simp only [ExecState.WithinStackLimit] at hl'
    simp only [List.length_singleton]
    rw [evalUntil_op (rest := tail) (by simpa using hd) (by decide) (.inr (by decide))
      (by simpa [countOp] using hc) (by decide),
      execOpcode_endif (v := v ++ w.dropLast) (b := w.getLast hne)
        (by rw [List.append_assoc, ← hw']; exact hv)]
    simp [Nat.not_lt.mpr hl', countOp]
  | @append d₁ d₂ d₃ m n x y hx hy ihx ihy =>
    intro s tail v w hd hv hw hf hc hl
    obtain ⟨w₁, hw₁, h₁⟩ := ihx (s := s) (tail := y ++ tail) (by simpa using hd) hv hw hf (by omega) hl
    have hd₂ : script.drop (s.pc + x.length) = y ++ tail := by
      rw [← List.drop_drop, hd, List.append_assoc, List.drop_left]
    obtain ⟨w₂, hw₂, h₂⟩ := ihy (s := { s with pc := s.pc + x.length, opCount := s.opCount + m, vfExec := v ++ w₁ })
      (tail := tail) hd₂ rfl hw₁ hf (by simp only; omega) hl
    refine ⟨w₂, hw₂, ?_⟩
    rw [evalUntil_of_evalUntil_ok (stop₁ := s.pc + x.length) (by simp) h₁]
    simp only [List.length_append, ← Nat.add_assoc] at h₂ ⊢
    rw [h₂]

/--
A skipped block with balanced conditionals.
Let `block` be a `SkippedBlock` from depth 0 to depth 0 with `n` counted opcodes, at the cursor of a state `s` in a skipped branch (`s.fExec = false`).
Let the opcode count stay at most 201, and let `s` be within the stack limit.
Then the run to the end of the block succeeds, for every checker.
It moves the cursor past the block and adds `n` to the opcode count.
The main stack, the altstack, the conditional stack and the separator cursor are unchanged.
-/
theorem evalUntil_skipped {n : Nat} {block tail : List UInt8} {s : ExecState} (h : SkippedBlock 0 block 0 n)
    (hd : script.drop s.pc = block ++ tail) (hx : s.fExec = false)
    (hc : s.opCount + n ≤ maxOpsPerScript) (hl : s.WithinStackLimit) :
    evalUntil checker flags script (s.pc + block.length) s =
      .ok { s with pc := s.pc + block.length, opCount := s.opCount + n } := by
  obtain ⟨w', hw', h'⟩ := evalUntil_skippedBlock (checker := checker) (flags := flags) h hd
    (v := s.vfExec) (w := []) (by simp) rfl ((fExec_eq_false_iff s).mp hx) hc hl
  rw [h', List.length_eq_zero_iff.mp hw', List.append_nil]

/-- For every skipped block from depth `d` to depth `d'` and every `k`: the same bytes are a skipped block from depth `d + k` to depth `d' + k`. -/
theorem SkippedBlock.lift {d d' n : Nat} {block : List UInt8} (h : SkippedBlock d block d' n) (k : Nat) :
    SkippedBlock (d + k) block (d' + k) n := by
  induction h with
  | nil d => exact .nil _
  | op d henc hp hdis hop => exact .op _ henc hp hdis hop
  | opIf d ho =>
    have := SkippedBlock.opIf (d + k) ho
    rwa [Nat.add_right_comm] at this
  | opElse d =>
    have := SkippedBlock.opElse (d + k)
    rwa [Nat.add_right_comm] at this
  | opEndif d =>
    have := SkippedBlock.opEndif (d + k)
    rwa [Nat.add_right_comm] at this
  | append _ _ ihx ihy => exact .append ihx ihy

/--
For every opcode `o` above `OP_PUSHDATA4` that is not disabled and lies outside `OP_IF` to `OP_ENDIF`: the byte `o` is a skipped block at every depth.
It counts when it is above `OP_16`.
-/
theorem SkippedBlock.opcode (d : Nat) {o : UInt8} (hop : 0x4e < o) (hdis : isDisabled o = false)
    (hr : o < 0x63 ∨ 0x68 < o) : SkippedBlock d [o] d (countOp o 0) :=
  .op (lengthField := []) (data := []) d (instructionEncoding_opcode hop) (by simp) hdis hr

/-- For every `data` of at most 520 bytes: the push `CScript() << data` is a skipped block at every depth, and does not count. -/
theorem SkippedBlock.push (d : Nat) {data : List UInt8} (h : data.length ≤ maxScriptElementSize) :
    SkippedBlock d (pushEncoding data) d 0 := by
  obtain ⟨o, lf, hh, henc⟩ := pushHeader_encoding data (by simp only [maxScriptElementSize] at h; omega)
  obtain ⟨h1, h2, h3⟩ := pushOpcode_skipFacts (pushHeader_cons_opcode_le hh)
  have := SkippedBlock.op d henc h h1 (.inl h2)
  rw [h3] at this
  simpa [pushEncoding, hh] using this

/--
For every skipped block `inner` from depth `d + 1` to depth `d + 1` with `n` counted opcodes:
`OP_IF inner OP_ENDIF` and `OP_NOTIF inner OP_ENDIF` are skipped blocks from depth `d` to depth `d` with `n + 2` counted opcodes.
`inner` may hold `OP_ELSE` for this conditional.
-/
theorem SkippedBlock.conditional {d n : Nat} {o : UInt8} {inner : List UInt8} (ho : o = 0x63 ∨ o = 0x64)
    (h : SkippedBlock (d + 1) inner (d + 1) n) : SkippedBlock d (o :: inner ++ [0x68]) d (n + 2) := by
  have := (SkippedBlock.opIf d ho).append (h.append (.opEndif d))
  simpa [Nat.add_comm, Nat.add_left_comm] using this

/--
A skipped `OP_ELSE` arm.
Let the bytes at the cursor of `s` be `OP_ELSE body OP_ENDIF`, where `body` is a `SkippedBlock` from depth 0 to depth 0 with `n` counted opcodes.
Let the last entry of the conditional stack be true: the first arm of the conditional was taken.
Let the opcode count stay at most 201, and let `s` be within the stack limit.
Then the run to the cursor after `OP_ENDIF` succeeds, for every checker.
It removes that last entry, moves the cursor past the three parts and adds `n + 2` to the opcode count.
The main stack, the altstack and the separator cursor are unchanged.
`body` has no `OP_ELSE` for this conditional, because its depth starts at 0.
-/
theorem evalUntil_else_skipped {n : Nat} {body tail : List UInt8} {s : ExecState} {v : List Bool}
    (h : SkippedBlock 0 body 0 n) (hd : script.drop s.pc = 0x67 :: body ++ 0x68 :: tail)
    (hv : s.vfExec = v ++ [true]) (hc : s.opCount + (n + 2) ≤ maxOpsPerScript) (hl : s.WithinStackLimit) :
    evalUntil checker flags script (s.pc + (body.length + 2)) s =
      .ok { s with pc := s.pc + (body.length + 2), opCount := s.opCount + (n + 2), vfExec := v } := by
  have hl' := hl
  simp only [ExecState.WithinStackLimit] at hl'
  -- `OP_ELSE`
  have h1 : evalUntil checker flags script (s.pc + 1) s =
      .ok { s with pc := s.pc + 1, opCount := s.opCount + 1, vfExec := v ++ [false] } := by
    rw [evalUntil_op hd (by decide) (.inr (by decide)) (by simp [countOp]; omega) (by decide),
      execOpcode_else (s := { s with opCount := countOp 0x67 s.opCount }) (v := v) (b := true) hv]
    simp [Nat.not_lt.mpr hl', countOp]
  -- The skipped body.
  have hd2 : script.drop (s.pc + 1) = body ++ 0x68 :: tail := by
    rw [← List.drop_drop, hd]; rfl
  have h2 := evalUntil_skipped (checker := checker) (flags := flags) h
    (s := ⟨s.stack, s.altstack, s.pc + 1, s.beginCodeHash, v ++ [false], s.opCount + 1⟩) hd2
    (by simp [ExecState.fExec]) (by simp only; omega) hl
  -- `OP_ENDIF`
  have hd3 : script.drop (s.pc + 1 + body.length) = 0x68 :: tail := by
    rw [← List.drop_drop, hd2, List.drop_left]
  have h3 := evalUntil_op (checker := checker) (flags := flags)
    (s := ⟨s.stack, s.altstack, s.pc + 1 + body.length, s.beginCodeHash, v ++ [false], s.opCount + 1 + n⟩)
    hd3 (by decide) (.inr (by decide)) (by simp [countOp]; omega) (by decide)
  rw [execOpcode_endif (v := v) (b := false) rfl] at h3
  rw [evalUntil_of_evalUntil_ok (stop₁ := s.pc + 1) (by omega) h1,
    evalUntil_of_evalUntil_ok (stop₁ := s.pc + 1 + body.length) (by omega) h2]
  simp only [Nat.not_lt.mpr hl', countOp, ite_false] at h3
  rw [show s.pc + (body.length + 2) = s.pc + 1 + body.length + 1 by omega, h3]
  simp
  omega

/--
A conditional that is not taken.
Let the bytes at the cursor of `s` be `o body OP_ENDIF`, where `body` is a `SkippedBlock` from depth 0 to depth 0 with `n` counted opcodes.
Let the branch of `s` execute, and let the top item `x` of the main stack select the skip:
`o` is `OP_IF` and `CastToBool x` is false, or `o` is `OP_NOTIF` and `CastToBool x` is true.
Let the opcode count stay at most 201, and let `s` be within the stack limit.
Then the run to the cursor after `OP_ENDIF` succeeds, for every checker.
It pops `x`, moves the cursor past the three parts and adds `n + 2` to the opcode count.
The altstack, the conditional stack and the separator cursor are unchanged.
`body` has no `OP_ELSE` for this conditional, because its depth starts at 0.
-/
theorem evalUntil_if_skipped {n : Nat} {o : UInt8} {body tail : List UInt8} {s : ExecState}
    {rest : List (List UInt8)} {x : List UInt8}
    (h : SkippedBlock 0 body 0 n) (hd : script.drop s.pc = o :: body ++ 0x68 :: tail)
    (ho : (o = 0x63 ∧ castToBool x = false) ∨ (o = 0x64 ∧ castToBool x = true))
    (hx : s.fExec = true) (hs : s.stack = rest ++ [x])
    (hc : s.opCount + (n + 2) ≤ maxOpsPerScript) (hl : s.WithinStackLimit) :
    evalUntil checker flags script (s.pc + (body.length + 2)) s =
      .ok { s with stack := rest, pc := s.pc + (body.length + 2), opCount := s.opCount + (n + 2) } := by
  have hl' := hl
  simp only [ExecState.WithinStackLimit, hs, List.length_append, List.length_singleton] at hl'
  have hl2 : ¬maxStackItems < rest.length + s.altstack.length := by omega
  have ho' : o = 0x63 ∨ o = 0x64 := by rcases ho with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
  have hcount : countOp o s.opCount = s.opCount + 1 := by rcases ho' with rfl | rfl <;> simp [countOp]
  -- `OP_IF` or `OP_NOTIF`
  have h1 : evalUntil checker flags script (s.pc + 1) s =
      .ok { s with stack := rest, pc := s.pc + 1, opCount := s.opCount + 1, vfExec := s.vfExec ++ [false] } := by
    rw [evalUntil_op hd (by rcases ho' with rfl | rfl <;> decide) (.inl hx) (by rw [hcount]; omega)
      (by rcases ho' with rfl | rfl <;> decide), hx]
    rcases ho with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
    · rw [execOpcode_if (s := { s with opCount := countOp 0x63 s.opCount }) (rest := rest) (x := x) hs]
      simp [hl2, hb, countOp]
    · rw [execOpcode_notif (s := { s with opCount := countOp 0x64 s.opCount }) (rest := rest) (x := x) hs]
      simp [hl2, hb, countOp]
  -- The skipped body.
  have hd2 : script.drop (s.pc + 1) = body ++ 0x68 :: tail := by
    rw [← List.drop_drop, hd]; rfl
  have h2 := evalUntil_skipped (checker := checker) (flags := flags) h
    (s := ⟨rest, s.altstack, s.pc + 1, s.beginCodeHash, s.vfExec ++ [false], s.opCount + 1⟩) hd2
    (by simp [ExecState.fExec]) (by simp only; omega) (by simp only [ExecState.WithinStackLimit]; omega)
  -- `OP_ENDIF`
  have hd3 : script.drop (s.pc + 1 + body.length) = 0x68 :: tail := by
    rw [← List.drop_drop, hd2, List.drop_left]
  have h3 := evalUntil_op (checker := checker) (flags := flags)
    (s := ⟨rest, s.altstack, s.pc + 1 + body.length, s.beginCodeHash, s.vfExec ++ [false], s.opCount + 1 + n⟩)
    hd3 (by decide) (.inr (by decide)) (by simp [countOp]; omega) (by decide)
  rw [execOpcode_endif (v := s.vfExec) (b := false) rfl] at h3
  rw [evalUntil_of_evalUntil_ok (stop₁ := s.pc + 1) (by omega) h1,
    evalUntil_of_evalUntil_ok (stop₁ := s.pc + 1 + body.length) (by omega) h2]
  simp only [hl2, countOp, ite_false] at h3
  rw [show s.pc + (body.length + 2) = s.pc + 1 + body.length + 1 by omega, h3]
  simp
  omega

/-! ## Example

A real block meets the predicate: `OP_IF OP_NOP OP_ENDIF` is a skipped block from depth 0 to depth 0 with three counted opcodes.
-/

example : SkippedBlock 0 [0x63, 0x61, 0x68] 0 3 :=
  SkippedBlock.conditional (inner := [0x61]) (.inl rfl)
    (SkippedBlock.opcode 1 (o := 0x61) (by decide) (by decide) (.inl (by decide)))

end DogeLib.Script
