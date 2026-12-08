module

public import DogeLib.Script.Proofs.SkippedBlock

/-!
# Proofs: an altstack counter loop of `Script.Eval`

A counter slot is the bytes `OP_IF body OP_FROMALTSTACK OP_1ADD OP_TOALTSTACK OP_ENDIF`.
It pops a selector from the main stack.
A true selector runs `body` and then adds one to the number on top of the altstack.
A false selector skips the slot.
A list of slots, one after another, counts the true selectors.

## One slot

- `evalUntil_counterSlot_false`: a false selector pops the selector and moves past the slot. The counter is unchanged.
- `evalUntil_counterSlot_enter`: a true selector gives the state `ExecState.enterSlot`, in which the body starts.
- `evalUntil_counterSlot_true`: when the body succeeds and keeps the conditional stack, the slot replaces the counter `x` by `encode (a + 1)`, where `x` decodes as `a`.
- `evalUntil_counterTail`: the four opcodes after the body.

## The loop

`CounterSlot` pairs a body with `run`, a function of the main stack that says what the executed body does.
`CounterSlot.Sound` is the contract that links `run` to the interpreter, and each use proves it for its bodies.
`runCounterSlots` is the list of slots as a function of the main stack, with no interpreter state.

- `evalUntil_counterSlots`: the run over the slots is `runCounterSlots`.
  On success the counter is the initial counter plus the number of true selectors, and the first failure of an executed body is the result.

## Hypotheses

| Limit | What happens outside the hypothesis |
| --- | --- |
| `a + slots.length ≤ 2^31 − 1`, a sufficient bound | A counter above four bytes makes the next `OP_1ADD` give `UNKNOWN_ERROR` |
| The opcode count leaves room for every slot | `OP_COUNT`, in an executed or a skipped slot |
| The start state is within the stack limit | `STACK_SIZE` after the first instruction |
| The bodies are skippable (`SkippedBlock`) | A skipped body can give `BAD_OPCODE`, `PUSH_SIZE` or `DISABLED_OPCODE`, or change the conditional stack |
| An executed body keeps the altstack, the conditional stack and the separator cursor | The body can change the counter or the branch of the loop |

The counter decodes without the minimal requirement, because `MINIMALDATA` is unsupported.
`OP_CHECKLOCKTIMEVERIFY` and `OP_CHECKSEQUENCEVERIFY` in a body are covered by the contract of that body, for the flags and the checker of the run.

## A worked use

`hashGuardSlot` is the slot with the body `OP_HASH160 <h> OP_EQUALVERIFY`.
`hashGuardSlot_sound` proves its contract, and `evalUntil_hashGuardSlots` is the loop theorem for a list of such slots.

These theorems are statements about the definitions. They do not say that the definitions match Core.
-/

@[expose] public section

namespace DogeLib.Script

open DogeLib.Transaction

variable {checker : Option SignatureChecker} {flags : UInt32} {script : List UInt8}

/-! ## One slot -/

/-- The end of a counter slot: `OP_FROMALTSTACK OP_1ADD OP_TOALTSTACK OP_ENDIF` (`0x6c`, `0x8b`, `0x6b`, `0x68`). -/
def counterTail : List UInt8 := [0x6c, 0x8b, 0x6b, 0x68]

/--
The bytes of one counter slot with the body `body`: `OP_IF body OP_FROMALTSTACK OP_1ADD OP_TOALTSTACK OP_ENDIF`.
The slot pops its selector from the main stack. When the selector is true it runs `body` and adds one to the number on top of the altstack.
-/
def counterSlot (body : List UInt8) : List UInt8 := 0x63 :: body ++ counterTail

/-- For every body: its counter slot has the bytes of the body and five opcodes. -/
theorem counterSlot_length (body : List UInt8) : (counterSlot body).length = body.length + 5 := by
  simp [counterSlot, counterTail]

/--
The end of an executed counter slot.
Let the bytes at the cursor of `t` be `OP_FROMALTSTACK OP_1ADD OP_TOALTSTACK OP_ENDIF`.
Let the branch of `t` execute, with a conditional stack `v ++ [true]`, and let the top item `x` of the altstack decode as the four-byte script number `a`.
The decode has no minimal requirement, because `MINIMALDATA` is unsupported.
Let the opcode count stay at most 201, and let `t` be within the stack limit.
Then the run over the four opcodes succeeds, for every checker.
It replaces `x` by `encode (a + 1)`, removes the last entry of the conditional stack and adds 4 to the opcode count.
The main stack and the separator cursor are unchanged.
`a + 1` is at most 2^31, so the result has at most five bytes and no `int64_t` operation of Core overflows (`numericOperand_add_one_le`).
-/
theorem evalUntil_counterTail {t : ExecState} {tail : List UInt8} {v : List Bool} {A : List (List UInt8)}
    {x : List UInt8} {a : Int}
    (hd : script.drop t.pc = counterTail ++ tail) (hx : t.fExec = true) (hv : t.vfExec = v ++ [true])
    (hA : t.altstack = A ++ [x]) (ha : ScriptNum.decode x false = .ok a)
    (hc : t.opCount + 4 ≤ maxOpsPerScript) (hl : t.WithinStackLimit) :
    evalUntil checker flags script (t.pc + 4) t =
      .ok { t with altstack := A ++ [ScriptNum.encode (a + 1)], vfExec := v, opCount := t.opCount + 4,
                   pc := t.pc + 4 } := by
  have hl' := hl
  simp only [ExecState.WithinStackLimit, hA, List.length_append, List.length_singleton] at hl'
  -- `OP_FROMALTSTACK`
  have h1 : evalUntil checker flags script (t.pc + 1) t =
      .ok ⟨t.stack ++ [x], A, t.pc + 1, t.beginCodeHash, t.vfExec, t.opCount + 1⟩ := by
    rw [evalUntil_op (rest := [0x8b, 0x6b, 0x68] ++ tail) hd (by decide) (.inl hx) (by simp [countOp]; omega)
      (by decide),
      execOpcode_fromAltStack (s := { t with opCount := countOp 0x6c t.opCount }) (rest := A) (x := x) hA]
    simp [countOp]; omega
  have hx2 : (⟨t.stack ++ [x], A, t.pc + 1, t.beginCodeHash, t.vfExec, t.opCount + 1⟩ : ExecState).fExec = true := hx
  -- `OP_1ADD`
  have hd2 : script.drop (t.pc + 1) = 0x8b :: ([0x6b, 0x68] ++ tail) := by
    rw [← List.drop_drop, hd]; rfl
  have h2 := evalUntil_op (checker := checker) (flags := flags)
    (s := ⟨t.stack ++ [x], A, t.pc + 1, t.beginCodeHash, t.vfExec, t.opCount + 1⟩) hd2 (by decide) (.inl hx2)
    (by simp [countOp]; omega) (by decide)
  rw [hx2, execOpcode_1add (rest := t.stack) (x := x) (a := a) rfl ha] at h2
  -- `OP_TOALTSTACK`
  have hd3 : script.drop (t.pc + 1 + 1) = 0x6b :: ([0x68] ++ tail) := by
    rw [← List.drop_drop, hd2]; rfl
  have h3 := evalUntil_op (checker := checker) (flags := flags)
    (s := ⟨t.stack ++ [ScriptNum.encode (a + 1)], A, t.pc + 1 + 1, t.beginCodeHash, t.vfExec, t.opCount + 1 + 1⟩)
    hd3 (by decide) (.inl hx) (by simp [countOp]; omega) (by decide)
  rw [show (⟨t.stack ++ [ScriptNum.encode (a + 1)], A, t.pc + 1 + 1, t.beginCodeHash, t.vfExec,
      t.opCount + 1 + 1⟩ : ExecState).fExec = true from hx,
    execOpcode_toAltStack (rest := t.stack) (x := ScriptNum.encode (a + 1)) rfl] at h3
  -- `OP_ENDIF`
  have hd4 : script.drop (t.pc + 1 + 1 + 1) = 0x68 :: tail := by
    rw [← List.drop_drop, hd3]; rfl
  have h4 := evalUntil_op (checker := checker) (flags := flags)
    (s := ⟨t.stack, A ++ [ScriptNum.encode (a + 1)], t.pc + 1 + 1 + 1, t.beginCodeHash, t.vfExec,
      t.opCount + 1 + 1 + 1⟩)
    hd4 (by decide) (.inr (by decide)) (by simp [countOp]; omega) (by decide)
  rw [execOpcode_endif (v := v) (b := true) (by exact hv)] at h4
  simp only [countOp, List.length_append, List.length_singleton, show (0x60 : UInt8) < 0x8b by decide,
    show (0x60 : UInt8) < 0x6b by decide, show (0x60 : UInt8) < 0x68 by decide, ite_true,
    show ¬maxStackItems < t.stack.length + 1 + A.length by omega,
    show ¬maxStackItems < t.stack.length + (A.length + 1) by omega, ite_false] at h2 h3 h4
  rw [evalUntil_of_evalUntil_ok (stop₁ := t.pc + 1) (by omega) h1,
    evalUntil_of_evalUntil_ok (stop₁ := t.pc + 1 + 1) (by omega) h2,
    evalUntil_of_evalUntil_ok (stop₁ := t.pc + 1 + 1 + 1) (by omega) h3]
  exact h4

/--
A counter slot with a false selector.
Let the bytes at the cursor of `s` be the counter slot of `body`, where `body` is a `SkippedBlock` from depth 0 to depth 0 with `n` counted opcodes.
Let the branch of `s` execute, and let `CastToBool` of the top item `sel` of the main stack be false.
Let the opcode count stay at most 201, and let `s` be within the stack limit.
Then the run over the slot succeeds, for every checker.
It pops `sel`, moves the cursor past the slot and adds `n + 5` to the opcode count.
The altstack, and so the counter, is unchanged.
-/
theorem evalUntil_counterSlot_false {n : Nat} {body tail : List UInt8} {s : ExecState}
    {rest : List (List UInt8)} {sel : List UInt8}
    (h : SkippedBlock 0 body 0 n) (hd : script.drop s.pc = counterSlot body ++ tail)
    (hx : s.fExec = true) (hs : s.stack = rest ++ [sel]) (hsel : castToBool sel = false)
    (hc : s.opCount + (n + 5) ≤ maxOpsPerScript) (hl : s.WithinStackLimit) :
    evalUntil checker flags script (s.pc + (body.length + 5)) s =
      .ok { s with stack := rest, pc := s.pc + (body.length + 5), opCount := s.opCount + (n + 5) } := by
  have hb : SkippedBlock 0 (body ++ [0x6c, 0x8b, 0x6b]) 0 (n + 3) := by
    have h1 := SkippedBlock.opcode 0 (o := 0x6c) (by decide) (by decide) (.inr (by decide))
    have h2 := SkippedBlock.opcode 0 (o := 0x8b) (by decide) (by decide) (.inr (by decide))
    have h3 := SkippedBlock.opcode 0 (o := 0x6b) (by decide) (by decide) (.inr (by decide))
    exact h.append (h1.append (h2.append h3))
  have := evalUntil_if_skipped (checker := checker) (flags := flags) (o := 0x63) (tail := tail) hb
    (by simpa [counterSlot, counterTail] using hd) (.inl ⟨rfl, hsel⟩) hx hs (by omega) hl
  simpa [Nat.add_assoc] using this

/--
The state after `OP_IF` popped a true selector from the state `s`: the main stack `rest`, one more true entry on the conditional stack, one more counted opcode, and the cursor after `OP_IF`.
The body of a counter slot starts in this state.
-/
def ExecState.enterSlot (s : ExecState) (rest : List (List UInt8)) : ExecState :=
  { s with stack := rest, vfExec := s.vfExec ++ [true], opCount := s.opCount + 1, pc := s.pc + 1 }

/--
Let `s` be a state in an executing branch, at a counter slot, and let `CastToBool` of its top stack item `sel` be true.
Then the run over `OP_IF` gives `s.enterSlot rest`, where `rest` is the main stack below `sel`.
The opcode count must stay at most 201, and `s` must be within the stack limit.
-/
theorem evalUntil_counterSlot_enter {body tail : List UInt8} {s : ExecState}
    {rest : List (List UInt8)} {sel : List UInt8}
    (hd : script.drop s.pc = counterSlot body ++ tail)
    (hx : s.fExec = true) (hs : s.stack = rest ++ [sel]) (hsel : castToBool sel = true)
    (hc : s.opCount + 1 ≤ maxOpsPerScript) (hl : s.WithinStackLimit) :
    evalUntil checker flags script (s.pc + 1) s = .ok (s.enterSlot rest) := by
  have hl' := hl
  simp only [ExecState.WithinStackLimit, hs, List.length_append, List.length_singleton] at hl'
  rw [evalUntil_op (rest := body ++ counterTail ++ tail) (by simpa [counterSlot] using hd) (by decide)
    (.inl hx) (by simp [countOp]; omega) (by decide), hx,
    execOpcode_if (s := { s with opCount := countOp 0x63 s.opCount }) (rest := rest) (x := sel) hs]
  simp [ExecState.enterSlot, hsel, countOp, show ¬maxStackItems < rest.length + s.altstack.length by omega]

/--
A counter slot with a true selector whose body succeeds.
Let the bytes at the cursor of `s` be the counter slot of `body`, and let the branch of `s` execute with a true selector on top of the main stack `rest ++ [sel]`.
Let the run over `body` from `s.enterSlot rest` succeed with `t`, at the cursor after `body`.
Let `t` have the conditional stack of the body's start, `s.vfExec ++ [true]`, and an altstack `A ++ [x]`, where `x` decodes as the four-byte script number `a`.
Let the opcode count stay at most 201.
Then the run over the slot gives `t` with `x` replaced by `encode (a + 1)`, the conditional stack of `s`, 4 more counted opcodes, and the cursor after the slot.

A body that fails needs no theorem of its own.
By `evalUntil_eq_evalUntil_andThen`, the run over the slot is then that rejection or that unsupported result.
-/
theorem evalUntil_counterSlot_true {body tail : List UInt8} {s t : ExecState}
    {rest A : List (List UInt8)} {sel x : List UInt8} {a : Int}
    (hd : script.drop s.pc = counterSlot body ++ tail)
    (hx : s.fExec = true) (hs : s.stack = rest ++ [sel]) (hsel : castToBool sel = true)
    (hl : s.WithinStackLimit)
    (hbody : evalUntil checker flags script (s.pc + 1 + body.length) (s.enterSlot rest) = .ok t)
    (hpc : t.pc = s.pc + 1 + body.length) (hv : t.vfExec = s.vfExec ++ [true])
    (hA : t.altstack = A ++ [x]) (ha : ScriptNum.decode x false = .ok a)
    (hc : t.opCount + 4 ≤ maxOpsPerScript) (hc0 : s.opCount + 1 ≤ maxOpsPerScript) :
    evalUntil checker flags script (s.pc + (body.length + 5)) s =
      .ok { t with altstack := A ++ [ScriptNum.encode (a + 1)], vfExec := s.vfExec, opCount := t.opCount + 4,
                   pc := s.pc + (body.length + 5) } := by
  have h1 := evalUntil_counterSlot_enter (checker := checker) (flags := flags) hd hx hs hsel hc0 hl
  have hlt : t.WithinStackLimit := by
    rcases evalUntil_ok_stackLimit hbody with h | h
    · rw [h]
      simp only [ExecState.WithinStackLimit, ExecState.enterSlot, hs, List.length_append,
        List.length_singleton] at hl ⊢
      omega
    · exact h
  have hxt : t.fExec = true := by
    simp only [ExecState.fExec, hv] at hx ⊢
    simpa using hx
  have hdt : script.drop t.pc = counterTail ++ tail := by
    rw [hpc, Nat.add_assoc, ← List.drop_drop, hd]
    simp only [counterSlot, List.cons_append, List.append_assoc]
    rw [Nat.add_comm, List.drop_succ_cons, List.drop_left]
  have h3 := evalUntil_counterTail (checker := checker) (flags := flags) hdt hxt hv hA ha hc hlt
  rw [evalUntil_of_evalUntil_ok (stop₁ := s.pc + 1) (by omega) h1,
    evalUntil_of_evalUntil_ok (stop₁ := s.pc + 1 + body.length) (by omega) hbody]
  rw [show s.pc + (body.length + 5) = t.pc + 4 by omega, h3]


/-! ## The loop -/

/-- What the executed body of a counter slot does to the main stack. -/
inductive BodyOutcome where
  /-- The body succeeds and leaves this main stack. -/
  | ok (stack : List (List UInt8))
  /-- The body gives this error. -/
  | rejected (error : ScriptError)
  /-- The body needs a capability that the evaluator lacks. -/
  | unsupported (reason : Unsupported)

/--
One counter slot together with a description of its body.
`run` is a function of the main stack alone.
`CounterSlot.Sound` states that the body behaves as `run` says.
-/
structure CounterSlot where
  /-- The bytes of the body. -/
  body : List UInt8
  /-- The number of opcodes above `OP_16` in the body. -/
  ops : Nat
  /-- What the executed body does to the main stack. -/
  run : List (List UInt8) → BodyOutcome

/-- The bytes of the slot: `counterSlot` of its body. -/
def CounterSlot.bytes (slot : CounterSlot) : List UInt8 := counterSlot slot.body

/--
The contract of a counter slot at cursor `p` of `script`, in a fixed context.
The context is the conditional stack `v` and the separator cursor `bch` at the start of the slot, and the number `m` of items on the altstack.

1. Skipped, the body is a `SkippedBlock` from depth 0 to depth 0 with `ops` counted opcodes.
2. Executed, the body acts on the main stack as `run` says.
   Take any state `u` at the start of the body, in an executing branch with the conditional stack `v ++ [true]`, the separator cursor `bch` and `m` items on the altstack.
   Let its opcode count leave room for `ops` more, and let it be within the stack limit.
   Then the run over the body is the outcome of `run` on the main stack of `u`.
   A success changes only the main stack, the cursor and the opcode count, which grows by `ops`.

So an executed body keeps the altstack, the conditional stack and the separator cursor, and counts the same opcodes as when skipped.
An executed `OP_CHECKMULTISIG` adds its key count, so a body in which it succeeds with a key count above 0 does not meet the contract.
`run` can depend on `m`, for a body whose pushes can reach the limit of 1,000 stack items.
-/
def CounterSlot.Sound (checker : Option SignatureChecker) (flags : UInt32) (script : List UInt8)
    (v : List Bool) (bch m p : Nat) (slot : CounterSlot) : Prop :=
  SkippedBlock 0 slot.body 0 slot.ops ∧
  ∀ u : ExecState, u.pc = p + 1 → u.fExec = true → u.vfExec = v ++ [true] → u.beginCodeHash = bch →
    u.altstack.length = m →
    u.opCount + slot.ops ≤ maxOpsPerScript → u.WithinStackLimit →
    evalUntil checker flags script (p + 1 + slot.body.length) u =
      match slot.run u.stack with
      | .ok S => .ok { u with stack := S, pc := p + 1 + slot.body.length, opCount := u.opCount + slot.ops }
      | .rejected e => .rejected e
      | .unsupported r => .unsupported r

/-- The bytes of the slots, one after another. -/
def counterSlotsBytes (slots : List CounterSlot) : List UInt8 := (slots.map CounterSlot.bytes).flatten

/-- The opcodes that the slots count: for each slot, those of its body and the five of the slot. An executed slot and a skipped slot count the same. -/
def counterSlotsOps (slots : List CounterSlot) : Nat := (slots.map fun slot => slot.ops + 5).sum

/-- Every slot of the list meets `CounterSlot.Sound` at its own cursor, where the first slot starts at `p`. -/
def CounterSlotsSound (checker : Option SignatureChecker) (flags : UInt32) (script : List UInt8)
    (v : List Bool) (bch m : Nat) : Nat → List CounterSlot → Prop
  | _, [] => True
  | p, slot :: rest =>
    slot.Sound checker flags script v bch m p ∧
      CounterSlotsSound checker flags script v bch m (p + slot.bytes.length) rest

/-- The outcome of a list of counter slots on the main stack. -/
inductive CounterOutcome where
  /-- Every executed body succeeded. `stack` is the main stack after the last slot, and `count` is the number of true selectors. -/
  | ok (stack : List (List UInt8)) (count : Nat)
  /-- The first failure is this error. -/
  | rejected (error : ScriptError)
  /-- The first failure is an unsupported result. -/
  | unsupported (reason : Unsupported)

/-- One more true selector in a successful outcome. A failure is unchanged. -/
def CounterOutcome.succ : CounterOutcome → CounterOutcome
  | .ok S k => .ok S (k + 1)
  | r => r

/--
The slots on the main stack `S`, without the interpreter.
Each slot pops its selector, the top item.
A true selector under `CastToBool` runs the body's `run` on the rest of the stack, and a false selector leaves that rest.
The result is the main stack after the last slot with the number of true selectors, or the first failure.
A slot that finds the stack empty gives `UNBALANCED_CONDITIONAL`, the error of `OP_IF` (D3, lines 444 and 445).
-/
def runCounterSlots : List CounterSlot → List (List UInt8) → CounterOutcome
  | [], S => .ok S 0
  | slot :: rest, S =>
    match S.getLast? with
    | none => .rejected .unbalancedConditional
    | some sel =>
      if castToBool sel then
        match slot.run S.dropLast with
        | .ok S' => (runCounterSlots rest S').succ
        | .rejected e => .rejected e
        | .unsupported r => .unsupported r
      else runCounterSlots rest S.dropLast

/--
The counter after `k` true selectors, from the item `x` that decodes as `a`.
When no slot executes, the item stays `x`, which need not be the minimal encoding of `a`.
After one executed slot or more, the item is `encode (a + k)`.
-/
def counterTop (x : List UInt8) (a : Int) (k : Nat) : List UInt8 :=
  if k = 0 then x else ScriptNum.encode (a + k)

/--
The altstack counter loop.
Let the bytes at the cursor of `s` be the counter slots `slots`, and let the branch of `s` execute within the stack limit.
Let the altstack be `A ++ [x]`, where `x` decodes as the four-byte script number `a`, with `a + slots.length ≤ 2^31 − 1`.
Let the opcode count leave room for `counterSlotsOps slots`, and let every slot meet its contract (`CounterSlotsSound`).
Then for every checker the run over the slots is `runCounterSlots slots` on the main stack of `s`:

- A success with the stack `S` and `k` true selectors gives `s` with the main stack `S` and the altstack `A ++ [counterTop x a k]`.
  The cursor is after the slots, and the opcode count is `counterSlotsOps slots` higher.
  So the counter is the initial counter plus the number of true selectors.
- A failure of an executed body, or a missing selector, is the result of the run.

The bound on `a` keeps every intermediate counter within four bytes, whichever selectors are true.
It is sufficient, not exact: `OP_1ADD` gives `UNKNOWN_ERROR` only on a counter that has reached five bytes.
-/
theorem evalUntil_counterSlots (slots : List CounterSlot) :
    ∀ {s : ExecState} {tail : List UInt8} {A : List (List UInt8)} {x : List UInt8} {a : Int},
      script.drop s.pc = counterSlotsBytes slots ++ tail → s.fExec = true → s.WithinStackLimit →
      s.altstack = A ++ [x] → ScriptNum.decode x false = .ok a → a + slots.length ≤ 2 ^ 31 - 1 →
      s.opCount + counterSlotsOps slots ≤ maxOpsPerScript →
      CounterSlotsSound checker flags script s.vfExec s.beginCodeHash (A.length + 1) s.pc slots →
      evalUntil checker flags script (s.pc + (counterSlotsBytes slots).length) s =
        match runCounterSlots slots s.stack with
        | .ok S k =>
          .ok { s with stack := S, altstack := A ++ [counterTop x a k],
                       pc := s.pc + (counterSlotsBytes slots).length,
                       opCount := s.opCount + counterSlotsOps slots }
        | .rejected e => .rejected e
        | .unsupported r => .unsupported r := by
  induction slots with
  | nil =>
    intro s tail A x a hd hx hl hA ha hb hc hsound
    rw [evalUntil_of_le (by simp [counterSlotsBytes])]
    cases s
    simp_all [runCounterSlots, counterTop, counterSlotsBytes, counterSlotsOps]
  | cons slot rest ih =>
    intro s tail A x a hd hx hl hA ha hb hc hsound
    obtain ⟨⟨hskip, hrun⟩, hsound'⟩ := hsound
    have hlen : (counterSlotsBytes (slot :: rest)).length =
        slot.body.length + 5 + (counterSlotsBytes rest).length := by
      simp [counterSlotsBytes, CounterSlot.bytes, counterSlot_length]
    have hops : counterSlotsOps (slot :: rest) = slot.ops + 5 + counterSlotsOps rest := by
      simp [counterSlotsOps]
    have hd1 : script.drop s.pc = counterSlot slot.body ++ (counterSlotsBytes rest ++ tail) := by
      simpa [counterSlotsBytes, CounterSlot.bytes] using hd
    have hd2 : script.drop (s.pc + (slot.body.length + 5)) = counterSlotsBytes rest ++ tail := by
      rw [← List.drop_drop, hd1, ← counterSlot_length, List.drop_left]
    rw [hops] at hc
    have hb' : a + rest.length + 1 ≤ 2 ^ 31 - 1 := by
      simp only [List.length_cons] at hb
      omega
    have hsound'' : CounterSlotsSound checker flags script s.vfExec s.beginCodeHash (A.length + 1)
        (s.pc + (slot.body.length + 5)) rest := by
      simpa [CounterSlot.bytes, counterSlot_length] using hsound'
    rw [hlen, hops]
    rcases List.eq_nil_or_concat s.stack with hs | ⟨below, sel, hs⟩
    · -- No selector: `OP_IF` on an empty stack.
      have h1 : evalUntil checker flags script (s.pc + 1) s = .rejected .unbalancedConditional := by
        rw [evalUntil_op (rest := slot.body ++ counterTail ++ (counterSlotsBytes rest ++ tail))
          (by simpa [counterSlot] using hd1) (by decide) (.inl hx) (by simp [countOp]; omega) (by decide), hx,
          execOpcode_if_empty (.inl rfl) (by exact hs)]
      rw [evalUntil_eq_evalUntil_andThen (stop₁ := s.pc + 1) (by omega), h1]
      simp [runCounterSlots, hs]
    · rw [List.concat_eq_append] at hs
      have hl' := hl
      simp only [ExecState.WithinStackLimit, hs, List.length_append, List.length_singleton] at hl'
      have hAl : s.altstack.length = A.length + 1 := by simp [hA]
      by_cases hsel : castToBool sel = true
      · -- A true selector: the body runs.
        have h1 := evalUntil_counterSlot_enter (checker := checker) (flags := flags) hd1 hx hs hsel
          (by omega) hl
        have hxu : (s.enterSlot below).fExec = true := by
          simp only [ExecState.fExec, ExecState.enterSlot] at hx ⊢
          simpa using hx
        have hu := hrun (s.enterSlot below) rfl hxu rfl rfl (by simp [ExecState.enterSlot, hA])
          (by simp only [ExecState.enterSlot]; omega)
          (by simp only [ExecState.WithinStackLimit, ExecState.enterSlot]; omega)
        simp only [ExecState.enterSlot] at hu
        cases hout : slot.run below with
        | ok S' =>
          rw [hout] at hu
          have h2 := evalUntil_counterSlot_true (checker := checker) (flags := flags) (A := A) (x := x) (a := a)
            hd1 hx hs hsel hl hu rfl rfl hA ha (by simp only; omega) (by omega)
          rw [evalUntil_of_evalUntil_ok (stop₁ := s.pc + (slot.body.length + 5)) (by omega) h2]
          have hlim : S'.length + (A.length + 1) ≤ maxStackItems := by
            rcases evalUntil_ok_stackLimit hu with h | h
            · have := congrArg ExecState.stack h
              simp only at this
              rw [this]; omega
            · simpa [ExecState.WithinStackLimit, hA] using h
          have ha' : ScriptNum.decode (ScriptNum.encode (a + 1)) false = .ok (a + 1) := by
            have := ScriptNum.decode_default_natAbs_le ha
            exact ScriptNum.decode_encode_default false (by omega)
          have := ih (s := ⟨S', A ++ [ScriptNum.encode (a + 1)], s.pc + (slot.body.length + 5), s.beginCodeHash,
              s.vfExec, s.opCount + 1 + slot.ops + 4⟩) (tail := tail) (A := A) (x := ScriptNum.encode (a + 1))
            (a := a + 1) hd2 hx (by simpa [ExecState.WithinStackLimit] using hlim) rfl ha' (by omega)
            (by simp only; omega) hsound''
          simp only [← Nat.add_assoc] at this ⊢
          rw [this]
          simp only [runCounterSlots, hs, List.getLast?_concat, List.dropLast_concat, hsel, ite_true, hout]
          cases runCounterSlots rest S' with
          | ok S'' k =>
            simp only [CounterOutcome.succ, EvalResult.ok.injEq, ExecState.mk.injEq, true_and]
            refine ⟨?_, by omega⟩
            simp only [counterTop, Nat.succ_ne_zero, ite_false]
            split
            · rename_i hk; subst hk; simp
            · rw [show a + 1 + (k : Int) = a + ((k + 1 : Nat) : Int) by push_cast; omega]
          | rejected e => rfl
          | unsupported r => rfl
        | rejected e =>
          rw [hout] at hu
          rw [evalUntil_of_evalUntil_ok (stop₁ := s.pc + 1) (by omega) h1,
            evalUntil_eq_evalUntil_andThen (stop₁ := s.pc + 1 + slot.body.length) (by omega)]
          simp only [ExecState.enterSlot]
          rw [hu]
          simp [runCounterSlots, hs, hsel, hout]
        | unsupported r =>
          rw [hout] at hu
          rw [evalUntil_of_evalUntil_ok (stop₁ := s.pc + 1) (by omega) h1,
            evalUntil_eq_evalUntil_andThen (stop₁ := s.pc + 1 + slot.body.length) (by omega)]
          simp only [ExecState.enterSlot]
          rw [hu]
          simp [runCounterSlots, hs, hsel, hout]
      · -- A false selector: the slot is skipped.
        have hsel' : castToBool sel = false := by simpa using hsel
        have h1 := evalUntil_counterSlot_false (checker := checker) (flags := flags) hskip hd1 hx hs hsel'
          (by omega) hl
        rw [evalUntil_of_evalUntil_ok (stop₁ := s.pc + (slot.body.length + 5)) (by omega) h1]
        have := ih (s := ⟨below, s.altstack, s.pc + (slot.body.length + 5), s.beginCodeHash, s.vfExec,
            s.opCount + (slot.ops + 5)⟩) (tail := tail) (A := A) (x := x) (a := a) hd2 hx
          (by simp only [ExecState.WithinStackLimit]; omega) hA ha (by omega) (by simp only; omega) hsound''
        simp only [← Nat.add_assoc] at this ⊢
        rw [this]
        simp only [runCounterSlots, hs, List.getLast?_concat, List.dropLast_concat, hsel', Bool.false_eq_true,
          ite_false]


/-! ## A worked use: hash-guarded slots

A template of the loop in DogeLib's own terms.
Slot `j` has the body `OP_HASH160 <h_j> OP_EQUALVERIFY`.
A true selector must come with a preimage of `h_j` below it, and then adds one to the counter.
-/

/-- The body `OP_HASH160 <h> OP_EQUALVERIFY`: it consumes a preimage of `h`. -/
def hashGuardBody (h : List UInt8) : List UInt8 := 0xa9 :: pushEncoding h ++ [0x88]

/--
What `hashGuardBody h` does to the main stack `S`, with `m` items on the altstack.
An empty stack gives `INVALID_STACK_OPERATION`, from `OP_HASH160`.
The push of `h` gives `STACK_SIZE` when the two stacks would hold more than 1,000 items.
Then `OP_EQUALVERIFY` pops the digest and `h` when `Hash160` of the top item is `h`, and gives `EQUALVERIFY` otherwise.
-/
def hashGuardRun (m : Nat) (h : List UInt8) (S : List (List UInt8)) : BodyOutcome :=
  match S.getLast? with
  | none => .rejected .invalidStackOperation
  | some x =>
    if maxStackItems < S.length + 1 + m then .rejected .stackSize
    else if (Cryptography.Hash.hash160 ⟨x.toArray⟩).toList = h then .ok S.dropLast
    else .rejected .equalVerify

/-- The counter slot with the body `hashGuardBody h`. Its body counts two opcodes. -/
def hashGuardSlot (m : Nat) (h : List UInt8) : CounterSlot := ⟨hashGuardBody h, 2, hashGuardRun m h⟩

/--
Let `h` have at most 520 bytes, and let the body `hashGuardBody h` start at the cursor `p + 1`.
Then the slot `hashGuardSlot m h` meets its contract at `p`, for every checker, conditional stack and separator cursor.
-/
theorem hashGuardSlot_sound {v : List Bool} {bch m p : Nat} {h rest : List UInt8}
    (hh : h.length ≤ maxScriptElementSize) (hd : script.drop (p + 1) = hashGuardBody h ++ rest) :
    (hashGuardSlot m h).Sound checker flags script v bch m p := by
  constructor
  · have h1 := SkippedBlock.opcode 0 (o := 0xa9) (by decide) (by decide) (.inr (by decide))
    have h2 := SkippedBlock.opcode 0 (o := 0x88) (by decide) (by decide) (.inr (by decide))
    exact h1.append ((SkippedBlock.push 0 hh).append h2)
  · intro u hpc hx hv hb hm hc hl
    have hl' := hl
    simp only [ExecState.WithinStackLimit] at hl'
    have hlen : (hashGuardSlot m h).body.length = 1 + (pushEncoding h).length + 1 := by
      simp [hashGuardSlot, hashGuardBody]; omega
    have hc' : u.opCount + 2 ≤ maxOpsPerScript := hc
    have hd1 : script.drop u.pc = 0xa9 :: (pushEncoding h ++ ([0x88] ++ rest)) := by
      rw [hpc, hd]; simp [hashGuardBody]
    rw [hlen, ← hpc]
    show _ = match hashGuardRun m h u.stack with | .ok S => _ | .rejected e => _ | .unsupported r => _
    rcases List.eq_nil_or_concat u.stack with hs | ⟨S, x, hs⟩
    · have h1 : evalUntil checker flags script (u.pc + 1) u = .rejected .invalidStackOperation := by
        rw [evalUntil_op hd1 (by decide) (.inl hx) (by simp [countOp]; omega) (by decide), hx,
          execOpcode_hash_underflow (by decide) (by exact hs)]
      rw [evalUntil_eq_evalUntil_andThen (stop₁ := u.pc + 1) (by omega), h1]
      simp [hashGuardRun, hs]
    · rw [List.concat_eq_append] at hs
      have hsl : u.stack.length = S.length + 1 := by simp [hs]
      -- `OP_HASH160`
      have h1 : evalUntil checker flags script (u.pc + 1) u =
          .ok ⟨S ++ [(Cryptography.Hash.hash160 ⟨x.toArray⟩).toList], u.altstack, u.pc + 1, u.beginCodeHash,
            u.vfExec, u.opCount + 1⟩ := by
        rw [evalUntil_op hd1 (by decide) (.inl hx) (by simp [countOp]; omega) (by decide), hx,
          execOpcode_hash160 (s := { u with opCount := countOp 0xa9 u.opCount }) (rest := S) (x := x) hs]
        simp [countOp]
        omega
      -- The push of `h`.
      have hd2 : script.drop (u.pc + 1) = pushEncoding h ++ ([0x88] ++ rest) := by
        rw [← List.drop_drop, hd1]; rfl
      have h2 := evalUntil_push (checker := checker) (flags := flags)
        (s := ⟨S ++ [(Cryptography.Hash.hash160 ⟨x.toArray⟩).toList], u.altstack, u.pc + 1, u.beginCodeHash,
          u.vfExec, u.opCount + 1⟩) hd2 hh hx (by simp only; omega)
      simp only [List.length_append, List.length_singleton, hm] at h2
      rw [evalUntil_of_evalUntil_ok (stop₁ := u.pc + 1) (by omega) h1,
        evalUntil_eq_evalUntil_andThen (stop₁ := u.pc + 1 + (pushEncoding h).length) (by omega), h2]
      by_cases hsz : maxStackItems < S.length + 1 + 1 + m
      · simp [hashGuardRun, hs, hsz]
      · simp only [hsz, ite_false, EvalResult.andThen_ok]
        -- `OP_EQUALVERIFY`
        have hd3 : script.drop (u.pc + 1 + (pushEncoding h).length) = 0x88 :: rest := by
          rw [← List.drop_drop, hd2, List.drop_left]; rfl
        have h3 := evalUntil_op (checker := checker) (flags := flags)
          (s := ⟨S ++ [(Cryptography.Hash.hash160 ⟨x.toArray⟩).toList] ++ [h], u.altstack,
            u.pc + 1 + (pushEncoding h).length, u.beginCodeHash, u.vfExec, u.opCount + 1⟩)
          hd3 (by decide) (.inl hx) (by simp [countOp]; omega) (by decide)
        rw [show u.pc + (1 + (pushEncoding h).length + 1) = u.pc + 1 + (pushEncoding h).length + 1 by omega,
          h3, show (⟨S ++ [(Cryptography.Hash.hash160 ⟨x.toArray⟩).toList] ++ [h], u.altstack,
            u.pc + 1 + (pushEncoding h).length, u.beginCodeHash, u.vfExec, u.opCount + 1⟩ : ExecState).fExec =
            true from hx]
        by_cases heq : (Cryptography.Hash.hash160 ⟨x.toArray⟩).toList = h
        · rw [execOpcode_equalVerify_eq (rest := S) (x := h) (by simp [heq])]
          have hsz' : ¬maxStackItems < S.length + m := by omega
          have hsz'' : ¬maxStackItems < S.length + (2 + m) := by omega
          simp [hashGuardRun, hs, hsz', hsz'', heq, countOp, hm, hashGuardSlot, Nat.add_assoc]
        · rw [execOpcode_equalVerify_ne (rest := S) (x1 := (Cryptography.Hash.hash160 ⟨x.toArray⟩).toList)
            (x2 := h) (by simp) heq]
          simp [hashGuardRun, hs, hsz, heq]

/--
Let each hash have at most 520 bytes, and let the hash-guarded slots of `hashes` start at the cursor `p`.
Then every slot meets its contract, for every checker, conditional stack and separator cursor.
-/
theorem hashGuardSlots_sound {v : List Bool} {bch m : Nat} :
    ∀ (hashes : List (List UInt8)) (p : Nat) (tail : List UInt8),
      (∀ h ∈ hashes, h.length ≤ maxScriptElementSize) →
      script.drop p = counterSlotsBytes (hashes.map (hashGuardSlot m)) ++ tail →
      CounterSlotsSound checker flags script v bch m p (hashes.map (hashGuardSlot m))
  | [], _, _, _, _ => trivial
  | h :: hs, p, tail, hh, hd => by
    have hd1 : script.drop p = 0x63 :: (hashGuardBody h ++
        (counterTail ++ (counterSlotsBytes (hs.map (hashGuardSlot m)) ++ tail))) := by
      simpa [counterSlotsBytes, CounterSlot.bytes, counterSlot, hashGuardSlot] using hd
    refine ⟨hashGuardSlot_sound (hh h (by simp)) (by rw [← List.drop_drop, hd1]; rfl), ?_⟩
    refine hashGuardSlots_sound hs _ tail (fun h' hm => hh h' (by simp [hm])) ?_
    have hd2 : script.drop p = (hashGuardSlot m h).bytes ++ (counterSlotsBytes (hs.map (hashGuardSlot m)) ++ tail) := by
      simpa [counterSlotsBytes] using hd
    rw [← List.drop_drop, hd2, List.drop_left]

/-- For all hashes: their hash-guarded slots count seven opcodes each. -/
theorem counterSlotsOps_hashGuard (m : Nat) (hashes : List (List UInt8)) :
    counterSlotsOps (hashes.map (hashGuardSlot m)) = 7 * hashes.length := by
  induction hashes with
  | nil => rfl
  | cons h hs ih =>
    simp only [counterSlotsOps, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih]
    simp only [hashGuardSlot]
    omega

/--
The loop of hash-guarded slots.
Let the bytes at the cursor of `s` be the hash-guarded slots of `hashes`, each hash of at most 520 bytes.
Let the branch of `s` execute within the stack limit, with an altstack `A ++ [x]`, where `x` decodes as the four-byte script number `a`.
Let `a + hashes.length ≤ 2^31 − 1`, and let the opcode count leave room for seven opcodes for each slot.
Then for every checker the run over the slots is `runCounterSlots` on the main stack of `s`.
A success leaves the counter `counterTop x a k`, where `k` is the number of true selectors, each of which came with a preimage of its hash.
A missing preimage or selector, a wrong preimage, or a stack above 1,000 items gives the error of `hashGuardRun` or of `runCounterSlots`.
The theorem follows from `evalUntil_counterSlots`, with every contract proved by `hashGuardSlots_sound`.
-/
theorem evalUntil_hashGuardSlots {hashes : List (List UInt8)} {s : ExecState} {tail : List UInt8}
    {A : List (List UInt8)} {x : List UInt8} {a : Int}
    (hh : ∀ h ∈ hashes, h.length ≤ maxScriptElementSize)
    (hd : script.drop s.pc = counterSlotsBytes (hashes.map (hashGuardSlot (A.length + 1))) ++ tail)
    (hx : s.fExec = true) (hl : s.WithinStackLimit) (hA : s.altstack = A ++ [x])
    (ha : ScriptNum.decode x false = .ok a) (hb : a + hashes.length ≤ 2 ^ 31 - 1)
    (hc : s.opCount + 7 * hashes.length ≤ maxOpsPerScript) :
    evalUntil checker flags script
        (s.pc + (counterSlotsBytes (hashes.map (hashGuardSlot (A.length + 1)))).length) s =
      match runCounterSlots (hashes.map (hashGuardSlot (A.length + 1))) s.stack with
      | .ok S k =>
        .ok { s with stack := S, altstack := A ++ [counterTop x a k],
                     pc := s.pc + (counterSlotsBytes (hashes.map (hashGuardSlot (A.length + 1)))).length,
                     opCount := s.opCount + 7 * hashes.length }
      | .rejected e => .rejected e
      | .unsupported r => .unsupported r := by
  have := evalUntil_counterSlots (checker := checker) (flags := flags) (hashes.map (hashGuardSlot (A.length + 1)))
    hd hx hl hA ha (by simpa using hb) (by rw [counterSlotsOps_hashGuard]; exact hc)
    (hashGuardSlots_sound hashes s.pc tail hh hd)
  rw [counterSlotsOps_hashGuard] at this
  exact this

end DogeLib.Script
