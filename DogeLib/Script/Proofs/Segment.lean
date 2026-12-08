module

public import DogeLib.Script.Proofs.Eval
public import DogeLib.Script.Proofs.SignatureCode

/-!
# Proofs: parts of a run of `Script.Eval`

`evalLoop` runs a whole script and ends with the check of the conditional stack.
A proof about a script that is built from parts needs the run over one part.
`evalUntil checker flags script stop s` is that run: the instructions of `evalLoop` from the state `s`, until the cursor reaches `stop`.
It keeps the whole script, because a signature opcode hashes the script from the separator cursor to its end.

## Composition

- `evalLoop_eq_evalUntil_andThen`: the loop is the run to any cursor, and then the loop from the state that the run gives. No hypothesis.
- `evalUntil_eq_evalUntil_andThen`: the same for a run to a later cursor.
- `evalLoop_of_evalUntil_ok`, `evalUntil_of_evalUntil_ok`: the forms for a run that succeeded.
- `evalLoop_eq_evalUntil_length`: the loop is the run to the end of the script, and then the check of the conditional stack.
- `evalLoop_append`: for a script `a ++ b`, the loop is the run to `a.length`, and then the loop from that state.
  `evalUntil_append_ok_pc`: when `a` ends at an instruction boundary and the run starts at a boundary at or before it, that state has the cursor `a.length`.

## The state after a run

- `evalUntil_ok_pc`, `evalUntil_ok_pc_eq`: the cursor moves forward, and stops exactly at a `stop` that is an instruction boundary.
- `evalUntil_ok_wellFormed`, `evalUntil_ok_stackLimit`: a successful run keeps `ExecState.WellFormed`, and its state is the start state or within the stack limit.

## One instruction at a known place

- `evalUntil_step`, `evalUntil_op`, `evalUntil_push`: the run over one instruction, one opcode, and one executed push.
- `readInstruction_of_drop`, `readInstruction_opcode`: the reader on bytes that start with an instruction encoding.
- `evalInstruction_run`: the step for an executed instruction or an opcode from `OP_IF` to `OP_ENDIF`.

## The second part alone

- `evalLoop_append_shift`, `evalLoop_append_right`: the loop over `a ++ b` from a state whose cursor and separator cursor lie in `b` is the loop over `b` alone, with both cursors shifted by `a.length`.
- `readInstruction_append_shift`, `execOpcode_append_shift`, `evalInstruction_append_shift`, `effectiveScriptCode_append_shift`: the same shift for the reader, one opcode, one step and the script code.

The hypothesis on the separator cursor is needed.
With the separator cursor inside `a`, a signature opcode of `b` hashes bytes of `a`, and the script `b` alone has no such run.
The first part alone has no theorem here for the same reason: the script code of a signature opcode in `a` extends over `b`.

These theorems are statements about the definitions. They do not say that the definitions match Core.
-/

@[expose] public section

namespace DogeLib.Script

open DogeLib.Transaction

variable {checker : Option SignatureChecker} {flags : UInt32} {script : List UInt8}

/-! ## The run to a cursor -/

/-- `r.andThen k` continues a successful result `r` with `k`, and keeps a rejection or an unsupported result. -/
def EvalResult.andThen (r : EvalResult) (k : ExecState → EvalResult) : EvalResult :=
  match r with
  | .ok s => k s
  | .rejected e => .rejected e
  | .unsupported u => .unsupported u

/-- `r.map f` applies `f` to the state of a successful result `r`, and keeps a rejection or an unsupported result. -/
def EvalResult.map (r : EvalResult) (f : ExecState → ExecState) : EvalResult :=
  r.andThen fun s => .ok (f s)

/--
The loop of `EvalScript` (D3, lines 273 to 1035) from state `s`, until the cursor is at or after `stop`.
It runs the instructions of `evalLoop`, with the same checker, flags and script.
It stops with `ok` at the first cursor at or after `stop`, or at the end of the script.
It does not check the conditional stack there, so it is not a call of `EvalScript`.
-/
def evalUntil (checker : Option SignatureChecker) (flags : UInt32) (script : List UInt8) (stop : Nat)
    (s : ExecState) : EvalResult :=
  if stop ≤ s.pc then .ok s
  else
    match hr : readInstruction script s.pc with
    | .atEnd => .ok s
    | .truncated .. => .rejected .badOpcode
    | .instruction i =>
      have := readInstruction_progress hr
      match evalInstruction checker script flags s i with
      | .next t => evalUntil checker flags script stop { t with pc := i.next }
      | .rejected e => .rejected e
      | .unsupported u => .unsupported u
termination_by script.length - s.pc
decreasing_by omega

/-- For every continuation `k` and state `s`: a successful result continues with `k`. -/
@[simp] theorem EvalResult.andThen_ok (s : ExecState) (k : ExecState → EvalResult) :
    (EvalResult.ok s).andThen k = k s := rfl

/-- For every continuation `k` and error `e`: a rejection stays that rejection. -/
@[simp] theorem EvalResult.andThen_rejected (e : ScriptError) (k : ExecState → EvalResult) :
    (EvalResult.rejected e).andThen k = .rejected e := rfl

/-- For every continuation `k` and reason `u`: an unsupported result stays that result. -/
@[simp] theorem EvalResult.andThen_unsupported (u : Unsupported) (k : ExecState → EvalResult) :
    (EvalResult.unsupported u).andThen k = .unsupported u := rfl

/-- For every stop cursor and state whose cursor is at or after it: the run to the stop cursor is the state. -/
theorem evalUntil_of_le {stop : Nat} {s : ExecState} (h : stop ≤ s.pc) :
    evalUntil checker flags script stop s = .ok s := by
  rw [evalUntil]
  simp [h]

/-- For every stop cursor and state whose cursor is at or after the end of the script: the run is the state. -/
theorem evalUntil_atEnd {stop : Nat} {s : ExecState} (h : script.length ≤ s.pc) :
    evalUntil checker flags script stop s = .ok s := by
  have hr := readInstruction_atEnd_iff.mpr h
  rw [evalUntil]
  split
  · rfl
  · split <;> simp_all

/-- For every state before the stop cursor at which `readInstruction` finds a short push: the run gives `BAD_OPCODE`. -/
theorem evalUntil_truncated {stop : Nat} {s : ExecState} {o : UInt8} {p : ShortPart} {c : Nat}
    (hlt : s.pc < stop) (h : readInstruction script s.pc = .truncated o p c) :
    evalUntil checker flags script stop s = .rejected .badOpcode := by
  rw [evalUntil]
  split
  · omega
  · split <;> simp_all

/--
Let `s` be a state before the stop cursor, and let `readInstruction` read the instruction `i` at `s.pc`.
Then the run continues from the step's state with the cursor at `i.next`.
A rejection or an unsupported result of the step is the result of the run.
-/
theorem evalUntil_instruction {stop : Nat} {s : ExecState} {i : Instruction} (hlt : s.pc < stop)
    (h : readInstruction script s.pc = .instruction i) :
    evalUntil checker flags script stop s =
      match evalInstruction checker script flags s i with
      | .next t => evalUntil checker flags script stop { t with pc := i.next }
      | .rejected e => .rejected e
      | .unsupported u => .unsupported u := by
  rw [evalUntil]
  split
  · omega
  · split <;> (try simp_all) <;> rfl

/--
Composition at a cursor.
Take any checker, flag set, script, cursor `stop` and state `s`.
The loop from `s` is the run from `s` to `stop`, and then the loop from the state that the run gives.
A rejection or an unsupported result of the run is the result of the loop.
The theorem has no hypothesis: `stop` need not be an instruction boundary, and then the run ends at the first cursor after it.
-/
theorem evalLoop_eq_evalUntil_andThen (stop : Nat) (s : ExecState) :
    evalLoop checker flags script s =
      (evalUntil checker flags script stop s).andThen (evalLoop checker flags script) := by
  induction s using evalLoop.induct (checker := checker) (flags := flags) (script := script) with
  | case1 s hr _ | case2 s hr _ =>
    rw [evalUntil_atEnd (readInstruction_atEnd_iff.mp hr)]
    rfl
  | case3 s o p c hr =>
    by_cases hstop : stop ≤ s.pc
    · rw [evalUntil_of_le hstop]; rfl
    · rw [evalUntil_truncated (by omega) hr, evalLoop_truncated hr]; rfl
  | case4 s i hr _ u hu ih =>
    by_cases hstop : stop ≤ s.pc
    · rw [evalUntil_of_le hstop]; rfl
    · rw [evalUntil_instruction (by omega) hr, evalLoop_instruction hr, hu]
      exact ih
  | case5 s i hr _ e he =>
    by_cases hstop : stop ≤ s.pc
    · rw [evalUntil_of_le hstop]; rfl
    · rw [evalUntil_instruction (by omega) hr, evalLoop_instruction hr, he]; rfl
  | case6 s i hr _ u hu =>
    by_cases hstop : stop ≤ s.pc
    · rw [evalUntil_of_le hstop]; rfl
    · rw [evalUntil_instruction (by omega) hr, evalLoop_instruction hr, hu]; rfl

/--
Composition of two runs.
Take any cursors `stop₁ ≤ stop₂` and any state `s`.
The run from `s` to `stop₂` is the run from `s` to `stop₁`, and then the run to `stop₂` from the state that it gives.
-/
theorem evalUntil_eq_evalUntil_andThen {stop₁ stop₂ : Nat} (hle : stop₁ ≤ stop₂) (s : ExecState) :
    evalUntil checker flags script stop₂ s =
      (evalUntil checker flags script stop₁ s).andThen (evalUntil checker flags script stop₂) := by
  induction s using evalLoop.induct (checker := checker) (flags := flags) (script := script) with
  | case1 s hr _ | case2 s hr _ =>
    rw [evalUntil_atEnd (stop := stop₁) (readInstruction_atEnd_iff.mp hr)]
    rfl
  | case3 s o p c hr =>
    by_cases hstop : stop₁ ≤ s.pc
    · rw [evalUntil_of_le hstop]; rfl
    · rw [evalUntil_truncated (by omega) hr, evalUntil_truncated (by omega) hr]; rfl
  | case4 s i hr _ u hu ih =>
    by_cases hstop : stop₁ ≤ s.pc
    · rw [evalUntil_of_le hstop]; rfl
    · rw [evalUntil_instruction (by omega) hr, evalUntil_instruction (by omega) hr, hu]
      exact ih
  | case5 s i hr _ e he =>
    by_cases hstop : stop₁ ≤ s.pc
    · rw [evalUntil_of_le hstop]; rfl
    · rw [evalUntil_instruction (by omega) hr, evalUntil_instruction (by omega) hr, he]; rfl
  | case6 s i hr _ u hu =>
    by_cases hstop : stop₁ ≤ s.pc
    · rw [evalUntil_of_le hstop]; rfl
    · rw [evalUntil_instruction (by omega) hr, evalUntil_instruction (by omega) hr, hu]; rfl

/-- For every stop cursor: if the run from `s` succeeds with `t`, the loop from `s` is the loop from `t`. -/
theorem evalLoop_of_evalUntil_ok {stop : Nat} {s t : ExecState}
    (h : evalUntil checker flags script stop s = .ok t) :
    evalLoop checker flags script s = evalLoop checker flags script t := by
  rw [evalLoop_eq_evalUntil_andThen stop s, h]
  rfl

/-- For all cursors `stop₁ ≤ stop₂`: if the run from `s` to `stop₁` succeeds with `t`, the run from `s` to `stop₂` is the run from `t` to `stop₂`. -/
theorem evalUntil_of_evalUntil_ok {stop₁ stop₂ : Nat} {s t : ExecState} (hle : stop₁ ≤ stop₂)
    (h : evalUntil checker flags script stop₁ s = .ok t) :
    evalUntil checker flags script stop₂ s = evalUntil checker flags script stop₂ t := by
  rw [evalUntil_eq_evalUntil_andThen hle s, h]
  rfl

/--
One instruction of a run.
Let `s` be a state before the stop cursor, and let the instruction `i` at `s.pc` end at or after the stop cursor.
Then the run is the step's state with the cursor at `i.next`.
A rejection or an unsupported result of the step is the result of the run.
-/
theorem evalUntil_step {stop : Nat} {s : ExecState} {i : Instruction} (hlt : s.pc < stop) (hle : stop ≤ i.next)
    (h : readInstruction script s.pc = .instruction i) :
    evalUntil checker flags script stop s =
      match evalInstruction checker script flags s i with
      | .next t => .ok { t with pc := i.next }
      | .rejected e => .rejected e
      | .unsupported u => .unsupported u := by
  rw [evalUntil_instruction hlt h]
  split
  · rw [evalUntil_of_le (by exact hle)]
  · rfl
  · rfl

/--
For every stop cursor and state `s`: if the run succeeds with `t`, the cursor of `t` is at or after that of `s`.
It is at or after the stop cursor, or at or after the end of the script.
-/
theorem evalUntil_ok_pc {stop : Nat} {s t : ExecState} (h : evalUntil checker flags script stop s = .ok t) :
    s.pc ≤ t.pc ∧ (stop ≤ t.pc ∨ script.length ≤ t.pc) := by
  induction s using evalLoop.induct (checker := checker) (flags := flags) (script := script) with
  | case1 s hr _ | case2 s hr _ =>
    have hle := readInstruction_atEnd_iff.mp hr
    rw [evalUntil_atEnd hle] at h
    cases h
    exact ⟨Nat.le_refl _, .inr hle⟩
  | case3 s o p c hr =>
    by_cases hstop : stop ≤ s.pc
    · rw [evalUntil_of_le hstop] at h; cases h; exact ⟨Nat.le_refl _, .inl hstop⟩
    · rw [evalUntil_truncated (by omega) hr] at h; cases h
  | case4 s i hr _ u hu ih =>
    by_cases hstop : stop ≤ s.pc
    · rw [evalUntil_of_le hstop] at h; cases h; exact ⟨Nat.le_refl _, .inl hstop⟩
    · rw [evalUntil_instruction (by omega) hr, hu] at h
      have := (readInstruction_consumes hr).1
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨by simp only at h1; omega, h2⟩
  | case5 s i hr _ e he =>
    by_cases hstop : stop ≤ s.pc
    · rw [evalUntil_of_le hstop] at h; cases h; exact ⟨Nat.le_refl _, .inl hstop⟩
    · rw [evalUntil_instruction (by omega) hr, he] at h; cases h
  | case6 s i hr _ u hu =>
    by_cases hstop : stop ≤ s.pc
    · rw [evalUntil_of_le hstop] at h; cases h; exact ⟨Nat.le_refl _, .inl hstop⟩
    · rw [evalUntil_instruction (by omega) hr, hu] at h; cases h

/--
For every state `s` that satisfies `ExecState.WellFormed` and every stop cursor: if the run succeeds with `t`, then `t` satisfies `ExecState.WellFormed`.
Either `t` is `s`, or `t` is within the stack limit.
-/
theorem evalUntil_ok_wellFormed {stop : Nat} {s t : ExecState} (hs : s.WellFormed script)
    (h : evalUntil checker flags script stop s = .ok t) :
    t.WellFormed script ∧ (t = s ∨ t.WithinStackLimit) := by
  induction s using evalLoop.induct (checker := checker) (flags := flags) (script := script) with
  | case1 s hr _ | case2 s hr _ =>
    rw [evalUntil_atEnd (readInstruction_atEnd_iff.mp hr)] at h
    cases h
    exact ⟨hs, .inl rfl⟩
  | case3 s o p c hr =>
    by_cases hstop : stop ≤ s.pc
    · rw [evalUntil_of_le hstop] at h; cases h; exact ⟨hs, .inl rfl⟩
    · rw [evalUntil_truncated (by omega) hr] at h; cases h
  | case4 s i hr _ u hu ih =>
    by_cases hstop : stop ≤ s.pc
    · rw [evalUntil_of_le hstop] at h; cases h; exact ⟨hs, .inl rfl⟩
    · rw [evalUntil_instruction (by omega) hr, hu] at h
      obtain ⟨hw, hl⟩ := evalInstruction_wellFormed hs hr hu
      obtain ⟨h1, h2⟩ := ih hw h
      refine ⟨h1, .inr ?_⟩
      rcases h2 with h2 | h2
      · exact h2 ▸ hl
      · exact h2
  | case5 s i hr _ e he =>
    by_cases hstop : stop ≤ s.pc
    · rw [evalUntil_of_le hstop] at h; cases h; exact ⟨hs, .inl rfl⟩
    · rw [evalUntil_instruction (by omega) hr, he] at h; cases h
  | case6 s i hr _ u hu =>
    by_cases hstop : stop ≤ s.pc
    · rw [evalUntil_of_le hstop] at h; cases h; exact ⟨hs, .inl rfl⟩
    · rw [evalUntil_instruction (by omega) hr, hu] at h; cases h

/--
Let the cursor of `s` be an instruction boundary of the script, and let `stop` be an instruction boundary at or after it.
If the run succeeds with `t`, the cursor of `t` is exactly `stop`.
-/
theorem evalUntil_ok_pc_eq {stop : Nat} {s t : ExecState} (hs : IsBoundary script s.pc)
    (hstop : IsBoundary script stop) (hle : s.pc ≤ stop)
    (h : evalUntil checker flags script stop s = .ok t) : t.pc = stop := by
  induction s using evalLoop.induct (checker := checker) (flags := flags) (script := script) with
  | case1 s hr _ | case2 s hr _ =>
    have hend := readInstruction_atEnd_iff.mp hr
    rw [evalUntil_atEnd hend] at h
    cases h
    have := hstop.le_length
    omega
  | case3 s o p c hr =>
    by_cases hstop' : stop ≤ s.pc
    · rw [evalUntil_of_le hstop'] at h; cases h; omega
    · rw [evalUntil_truncated (by omega) hr] at h; cases h
  | case4 s i hr _ u hu ih =>
    by_cases hstop' : stop ≤ s.pc
    · rw [evalUntil_of_le hstop'] at h; cases h; omega
    · rw [evalUntil_instruction (by omega) hr, hu] at h
      rcases hs.not_inside hr hstop with h' | h'
      · omega
      · exact ih (.step hs hr) h' h
  | case5 s i hr _ e he =>
    by_cases hstop' : stop ≤ s.pc
    · rw [evalUntil_of_le hstop'] at h; cases h; omega
    · rw [evalUntil_instruction (by omega) hr, he] at h; cases h
  | case6 s i hr _ u hu =>
    by_cases hstop' : stop ≤ s.pc
    · rw [evalUntil_of_le hstop'] at h; cases h; omega
    · rw [evalUntil_instruction (by omega) hr, hu] at h; cases h

/--
The loop as a run to the end of the script.
For every state `s`: the loop from `s` is the run from `s` to the end of the script, and then the check of the conditional stack (D3, lines 1042 and 1043).
-/
theorem evalLoop_eq_evalUntil_length (s : ExecState) :
    evalLoop checker flags script s =
      (evalUntil checker flags script script.length s).andThen fun t =>
        if t.vfExec = [] then .ok t else .rejected .unbalancedConditional := by
  rw [evalLoop_eq_evalUntil_andThen script.length s]
  cases h : evalUntil checker flags script script.length s with
  | ok t =>
    have hle : script.length ≤ t.pc := by
      rcases (evalUntil_ok_pc h).2 with h' | h' <;> exact h'
    simp only [EvalResult.andThen_ok]
    exact evalLoop_atEnd hle
  | rejected e => rfl
  | unsupported u => rfl

/--
For every stop cursor and state `s`: if the run succeeds with `t`, then `t` is `s`, or `t` is within the stack limit.
The run checks the limit after each instruction, not on the stacks of `s`.
-/
theorem evalUntil_ok_stackLimit {stop : Nat} {s t : ExecState}
    (h : evalUntil checker flags script stop s = .ok t) : t = s ∨ t.WithinStackLimit := by
  induction s using evalLoop.induct (checker := checker) (flags := flags) (script := script) with
  | case1 s hr _ | case2 s hr _ =>
    rw [evalUntil_atEnd (readInstruction_atEnd_iff.mp hr)] at h
    cases h
    exact .inl rfl
  | case3 s o p c hr =>
    by_cases hstop : stop ≤ s.pc
    · rw [evalUntil_of_le hstop] at h; cases h; exact .inl rfl
    · rw [evalUntil_truncated (by omega) hr] at h; cases h
  | case4 s i hr _ u hu ih =>
    by_cases hstop : stop ≤ s.pc
    · rw [evalUntil_of_le hstop] at h; cases h; exact .inl rfl
    · rw [evalUntil_instruction (by omega) hr, hu] at h
      have hu' : u.WithinStackLimit := evalInstruction_stackSize hu
      have hl : ({ u with pc := i.next } : ExecState).WithinStackLimit := hu'
      rcases ih h with h' | h'
      · exact .inr (h' ▸ hl)
      · exact .inr h'
  | case5 s i hr _ e he =>
    by_cases hstop : stop ≤ s.pc
    · rw [evalUntil_of_le hstop] at h; cases h; exact .inl rfl
    · rw [evalUntil_instruction (by omega) hr, he] at h; cases h
  | case6 s i hr _ u hu =>
    by_cases hstop : stop ≤ s.pc
    · rw [evalUntil_of_le hstop] at h; cases h; exact .inl rfl
    · rw [evalUntil_instruction (by omega) hr, hu] at h; cases h

/-! ## One instruction at a known place

These theorems read one instruction from the bytes at the cursor, written as `script.drop s.pc = bytes ++ rest`.
A proof about a script built from parts uses them part by part, with `evalUntil_of_evalUntil_ok` between the parts.
-/

/-- For every opcode `o` and count `k`: the count after `o` is `k` plus the count after `o` from 0, which is 1 for an opcode above `OP_16` and 0 otherwise. -/
theorem countOp_eq_add (o : UInt8) (k : Nat) : countOp o k = k + countOp o 0 := by
  simp only [countOp]
  split <;> omega

/-- For every opcode above `OP_PUSHDATA4`: the opcode alone is one whole instruction. -/
theorem instructionEncoding_opcode {o : UInt8} (h : 0x4e < o) : InstructionEncoding o [] [] :=
  ⟨by rw [lengthFieldWidth_of_gt h]; rfl, by rw [pushSize_of_gt h]; rfl⟩

/--
For every script and cursor `pc` whose bytes start with an instruction encoding `o :: lengthField ++ data`:
the reader reads that instruction, with the pushed bytes `data`, and moves the cursor past it.
-/
theorem readInstruction_of_drop {pc : Nat} {o : UInt8} {lengthField data rest : List UInt8}
    (henc : InstructionEncoding o lengthField data)
    (hd : script.drop pc = (o :: lengthField ++ data) ++ rest) :
    readInstruction script pc =
      .instruction ⟨o, o :: lengthField ++ data, data, pc + (o :: lengthField ++ data).length⟩ :=
  readInstruction_eq_instruction_iff.mpr ⟨lengthField, rest, henc, rfl, hd, rfl⟩

/-- For every script and cursor `pc` whose bytes start with an opcode `o` above `OP_PUSHDATA4`: the reader reads that one byte, pushes nothing, and moves the cursor by one. -/
theorem readInstruction_opcode {pc : Nat} {o : UInt8} {rest : List UInt8} (hd : script.drop pc = o :: rest)
    (hop : 0x4e < o) : readInstruction script pc = .instruction ⟨o, [o], [], pc + 1⟩ :=
  readInstruction_of_drop (instructionEncoding_opcode hop) hd

/-- For every state: the branch is skipped (`fExec = false`) if and only if the conditional stack has a false entry. -/
theorem fExec_eq_false_iff (s : ExecState) : s.fExec = false ↔ false ∈ s.vfExec := by
  simp [ExecState.fExec]

/--
Let the instruction `i` pass the push size, opcode count and disabled checks in the state `s`.
Let the branch execute, or let the opcode lie from `OP_IF` to `OP_ENDIF` (`0x63` to `0x68`).
Then the step runs `execOpcode` with the branch flag of `s`, and rejects a result with more than 1,000 items on the two stacks.
The theorem extends `evalInstruction_exec` to the conditional opcodes of a skipped branch.
-/
theorem evalInstruction_run {s : ExecState} {i : Instruction}
    (hx : s.fExec = true ∨ (0x63 ≤ i.opcode ∧ i.opcode ≤ 0x68)) (hp : i.pushed.length ≤ maxScriptElementSize)
    (hc : countOp i.opcode s.opCount ≤ maxOpsPerScript) (hd : isDisabled i.opcode = false) :
    evalInstruction checker script flags s i =
      match execOpcode checker script flags s.fExec { s with opCount := countOp i.opcode s.opCount } i.opcode
          i.pushed i.next with
      | .next t => if maxStackItems < t.stack.length + t.altstack.length then .rejected .stackSize else .next t
      | .rejected e => .rejected e
      | .unsupported u => .unsupported u := by
  have hx' : ((s.fExec || (decide (0x63 ≤ i.opcode) && decide (i.opcode ≤ 0x68))) = true) := by
    rcases hx with h | ⟨h1, h2⟩ <;> simp_all
  have hf : ({ s with opCount := countOp i.opcode s.opCount } : ExecState).fExec = s.fExec := rfl
  simp only [evalInstruction, Nat.not_lt.mpr hp, Nat.not_lt.mpr hc, hd, ite_false, Bool.false_eq_true, hf, hx',
    ite_true]
  rfl

/--
One opcode of a run.
Let the bytes at the cursor of `s` start with an opcode `op` above `OP_PUSHDATA4` that is not disabled and keeps the opcode count at most 201.
Let the branch execute, or let `op` lie from `OP_IF` to `OP_ENDIF`.
Then the run to the next cursor is `execOpcode` on `s` with the new count, followed by the stack check, with the cursor after the opcode.
-/
theorem evalUntil_op {s : ExecState} {op : UInt8} {rest : List UInt8} (hd : script.drop s.pc = op :: rest)
    (hop : 0x4e < op) (hx : s.fExec = true ∨ (0x63 ≤ op ∧ op ≤ 0x68))
    (hc : countOp op s.opCount ≤ maxOpsPerScript) (hdis : isDisabled op = false) :
    evalUntil checker flags script (s.pc + 1) s =
      match execOpcode checker script flags s.fExec { s with opCount := countOp op s.opCount } op [] (s.pc + 1) with
      | .next t => if maxStackItems < t.stack.length + t.altstack.length then .rejected .stackSize
        else .ok { t with pc := s.pc + 1 }
      | .rejected e => .rejected e
      | .unsupported u => .unsupported u := by
  rw [evalUntil_step (stop := s.pc + 1) (Nat.lt_succ_self _) (Nat.le_refl _) (readInstruction_opcode hd hop),
    evalInstruction_run hx (by simp) hc hdis]
  cases execOpcode checker script flags s.fExec { s with opCount := countOp op s.opCount } op [] (s.pc + 1) with
  | next t => by_cases h : maxStackItems < t.stack.length + t.altstack.length <;> simp [h]
  | rejected e => rfl
  | unsupported u => rfl

/-- For every length `n` and bytes `o :: lengthField` of the header of `CScript() << vch` for `n` bytes: `o` is a push opcode, at most `OP_PUSHDATA4`. -/
theorem pushHeader_cons_opcode_le {n : Nat} {o : UInt8} {lengthField : List UInt8}
    (h : pushHeader n = o :: lengthField) : o ≤ 0x4e := by
  unfold pushHeader at h
  split at h
  · rename_i hn
    obtain ⟨rfl, -⟩ := List.cons.inj h
    have : n.toUInt8.toNat = n := by simp [Nat.toUInt8, Nat.mod_eq_of_lt (show n < 256 by omega)]
    exact UInt8.le_iff_toNat_le.mpr (by rw [this]; simp; omega)
  · split at h
    · obtain ⟨rfl, -⟩ := List.cons.inj h; decide
    · split at h
      · obtain ⟨rfl, -⟩ := List.cons.inj h; decide
      · obtain ⟨rfl, -⟩ := List.cons.inj h; decide

/-- A push opcode is not disabled, lies below `OP_IF`, and does not count. -/
theorem pushOpcode_skipFacts {o : UInt8} (h : o ≤ 0x4e) :
    isDisabled o = false ∧ o < 0x63 ∧ countOp o 0 = 0 := by
  have key : ∀ n, n < 79 → isDisabled n.toUInt8 = false ∧ n.toUInt8 < 0x63 ∧ countOp n.toUInt8 0 = 0 := by
    decide
  have hle := UInt8.le_iff_toNat_le.mp h
  simpa using key o.toNat (by simp at hle; omega)

/--
One executed push of a run.
Let the branch of `s` execute, with an opcode count of at most 201, and let the bytes at its cursor start with `CScript() << data` for `data` of at most 520 bytes.
Then the run to the cursor after the push adds `data` to the main stack.
It gives `STACK_SIZE` when the two stacks would then hold more than 1,000 items.
-/
theorem evalUntil_push {s : ExecState} {data rest : List UInt8}
    (hd : script.drop s.pc = pushEncoding data ++ rest) (hp : data.length ≤ maxScriptElementSize)
    (hx : s.fExec = true) (hc : s.opCount ≤ maxOpsPerScript) :
    evalUntil checker flags script (s.pc + (pushEncoding data).length) s =
      if maxStackItems < s.stack.length + 1 + s.altstack.length then .rejected .stackSize
      else .ok { s with stack := s.stack ++ [data], pc := s.pc + (pushEncoding data).length } := by
  obtain ⟨o, lf, hh, henc⟩ := pushHeader_encoding data (by simp only [maxScriptElementSize] at hp; omega)
  have hle := pushHeader_cons_opcode_le hh
  obtain ⟨h1, -, h3⟩ := pushOpcode_skipFacts hle
  have hb : pushEncoding data = o :: lf ++ data := by simp [pushEncoding, hh]
  rw [hb] at hd ⊢
  have hcount : countOp o s.opCount = s.opCount := by rw [countOp_eq_add, h3]; rfl
  rw [evalUntil_step (by simp) (Nat.le_refl _) (readInstruction_of_drop henc hd),
    evalInstruction_exec hx hp (by rw [hcount]; exact hc) h1, execOpcode_push hle]
  simp only [hcount, List.length_append, List.length_singleton]
  by_cases hm : maxStackItems < s.stack.length + 1 + s.altstack.length
  · simp [hm]
  · simp [hm]

/-! ## A script of two parts -/

/--
Composition for a script `a ++ b`.
Take any checker, flag set and state `s`.
The loop over `a ++ b` is the run to the cursor `a.length`, and then the loop over `a ++ b` from the state that the run gives.
The run and the loop both read `a ++ b`, so a signature opcode in either part has the script code of the whole script.
`evalUntil_append_ok_pc` gives the cursor after the run.
-/
theorem evalLoop_append (a b : List UInt8) (s : ExecState) :
    evalLoop checker flags (a ++ b) s =
      (evalUntil checker flags (a ++ b) a.length s).andThen (evalLoop checker flags (a ++ b)) :=
  evalLoop_eq_evalUntil_andThen a.length s

/--
Let `a` end at an instruction boundary of `a ++ b`, and let the cursor of `s` be an instruction boundary within `a`.
If the run to `a.length` succeeds with `t`, the cursor of `t` is `a.length`, the start of `b`.
-/
theorem evalUntil_append_ok_pc {a b : List UInt8} {s t : ExecState} (ha : IsBoundary (a ++ b) a.length)
    (hs : IsBoundary (a ++ b) s.pc) (hle : s.pc ≤ a.length)
    (h : evalUntil checker flags (a ++ b) a.length s = .ok t) : t.pc = a.length :=
  evalUntil_ok_pc_eq hs ha hle h

/-! ## The second part alone

A signature opcode hashes the script from the separator cursor to its end (`effectiveScriptCode`).
So the run of `b` inside `a ++ b` equals the run of the script `b` alone only when the separator cursor lies in `b`.
The theorems of this section state that case.
In every other case, use `evalLoop_append`, which keeps the whole script.
-/

/-- The state `s` with its cursor and its separator cursor moved forward by `d` bytes. -/
def ExecState.shift (d : Nat) (s : ExecState) : ExecState :=
  { s with pc := s.pc + d, beginCodeHash := s.beginCodeHash + d }

/-- `r.map f` applies `f` to the state of a successful step `r`, and keeps a rejection or an unsupported result. -/
def StepResult.map (r : StepResult) (f : ExecState → ExecState) : StepResult :=
  match r with
  | .next s => .next (f s)
  | .rejected e => .rejected e
  | .unsupported u => .unsupported u

/-- For all scripts `a` and `b`, every cursor `k` of `b` and all signatures: the script code of `a ++ b` from `k + a.length` is the script code of `b` from `k`. -/
theorem effectiveScriptCode_append_shift (a b : List UInt8) (k : Nat) (sigs : List (List UInt8)) :
    effectiveScriptCode (a ++ b) (k + a.length) sigs = effectiveScriptCode b k sigs := by
  have hd : (a ++ b).drop (k + a.length) = b.drop k := by
    rw [Nat.add_comm, ← List.drop_drop, List.drop_left]
  simp only [effectiveScriptCode, hd]

/--
For all scripts `a` and `b` and every cursor `pc`: the reader on `a ++ b` at `pc + a.length` gives the result of the reader on `b` at `pc`.
The next cursor of an instruction and the cursor of a short push are `a.length` higher.
-/
theorem readInstruction_append_shift (a b : List UInt8) (pc : Nat) :
    readInstruction (a ++ b) (pc + a.length) =
      match readInstruction b pc with
      | .instruction i => .instruction { i with next := i.next + a.length }
      | .atEnd => .atEnd
      | .truncated o p c => .truncated o p (c + a.length) := by
  have hd : (a ++ b).drop (pc + a.length) = b.drop pc := by
    rw [Nat.add_comm, ← List.drop_drop, List.drop_left]
  unfold readInstruction
  rw [hd]
  split <;> simp <;> omega

private theorem checkSigStep_append_shift (c : SignatureChecker) (a b : List UInt8) (s : ExecState) (op : UInt8) :
    checkSigStep c (a ++ b) flags (s.shift a.length) op =
      (checkSigStep c b flags s op).map (ExecState.shift a.length) := by
  unfold checkSigStep
  simp only [ExecState.shift, effectiveScriptCode_append_shift]
  repeat' split
  all_goals rfl

private theorem checkMultisigStep_append_shift (c : SignatureChecker) (a b : List UInt8) (s : ExecState)
    (op : UInt8) :
    checkMultisigStep c (a ++ b) flags (s.shift a.length) op =
      (checkMultisigStep c b flags s op).map (ExecState.shift a.length) := by
  unfold checkMultisigStep
  simp only [ExecState.shift, effectiveScriptCode_append_shift]
  repeat' split
  all_goals first
    | rfl
    | (rename_i r hloop
       cases r with
       | next t => exact absurd rfl (multisigLoop_multisigCheck_error hloop t)
       | rejected e => rfl
       | unsupported u => rfl)

private theorem checkLockTimeStep_shift (c : SignatureChecker) (d : Nat) (s : ExecState) :
    checkLockTimeStep c (s.shift d) = (checkLockTimeStep c s).map (ExecState.shift d) := by
  unfold checkLockTimeStep
  dsimp only [ExecState.shift]
  repeat' split
  all_goals rfl

private theorem checkSequenceStep_shift (c : SignatureChecker) (d : Nat) (s : ExecState) :
    checkSequenceStep c (s.shift d) = (checkSequenceStep c s).map (ExecState.shift d) := by
  unfold checkSequenceStep
  dsimp only [ExecState.shift]
  repeat' split
  all_goals rfl

/--
One opcode under the shift, for all scripts `a` and `b` and every other argument.
Take the opcode on `a ++ b`, from the shifted state and with the shifted next cursor.
Its result is the shifted result of the opcode on `b`.
-/
theorem execOpcode_append_shift (a b : List UInt8) (fExec : Bool) (s : ExecState) (op : UInt8)
    (pushed : List UInt8) (next : Nat) :
    execOpcode checker (a ++ b) flags fExec (s.shift a.length) op pushed (next + a.length) =
      (execOpcode checker b flags fExec s op pushed next).map (ExecState.shift a.length) := by
  unfold execOpcode
  split <;> (try rfl)
  split <;> (try rfl)
  split <;> first | rfl | skip
  all_goals dsimp only [ExecState.shift, numUnary, numBinary, hashTop]
  all_goals first | rfl | skip
  all_goals repeat' split
  all_goals first
    | rfl
    | exact checkLockTimeStep_shift _ a.length s
    | exact checkSequenceStep_shift _ a.length s
    | exact checkSigStep_append_shift _ a b s _
    | exact checkMultisigStep_append_shift _ a b s _

/--
One step under the shift, for all scripts `a` and `b`, every checker, flag set, state `s` and instruction `i`.
Take the step on `a ++ b`, from the shifted state and with the shifted next cursor.
Its result is the shifted result of the step on `b`.
-/
theorem evalInstruction_append_shift (a b : List UInt8) (s : ExecState) (i : Instruction) :
    evalInstruction checker (a ++ b) flags (s.shift a.length) { i with next := i.next + a.length } =
      (evalInstruction checker b flags s i).map (ExecState.shift a.length) := by
  have ho : (s.shift a.length).opCount = s.opCount := rfl
  by_cases hA : maxScriptElementSize < i.pushed.length
  · simp [evalInstruction, hA, StepResult.map]
  by_cases hB : maxOpsPerScript < countOp i.opcode s.opCount
  · simp [evalInstruction, hA, hB, ho, StepResult.map]
  by_cases hC : isDisabled i.opcode = true
  · simp [evalInstruction, hA, hB, hC, ho, StepResult.map]
  simp only [evalInstruction, hA, hB, hC, ho, ite_false, Bool.false_eq_true]
  have hf : ({ s.shift a.length with opCount := countOp i.opcode s.opCount } : ExecState) =
      ({ s with opCount := countOp i.opcode s.opCount } : ExecState).shift a.length := rfl
  rw [hf]
  generalize ({ s with opCount := countOp i.opcode s.opCount } : ExecState) = s'
  have hx : (s'.shift a.length).fExec = s'.fExec := rfl
  rw [hx]
  by_cases hc : (s'.fExec || decide (99 ≤ i.opcode) && decide (i.opcode ≤ 104)) = true
  · simp only [hc, ↓reduceIte]
    rw [execOpcode_append_shift]
    cases execOpcode checker b flags s'.fExec s' i.opcode i.pushed i.next with
    | next t =>
      by_cases hm : maxStackItems < t.stack.length + t.altstack.length
      · simp [StepResult.map, ExecState.shift, hm]
      · simp [StepResult.map, ExecState.shift, hm]
    | rejected e => rfl
    | unsupported u => rfl
  · simp only [hc]
    by_cases hm : maxStackItems < s'.stack.length + s'.altstack.length
    · simp [StepResult.map, ExecState.shift, hm]
    · simp [StepResult.map, ExecState.shift, hm]

/--
The second part alone, from the state of that part.
Let `a` and `b` be scripts, and let `s` be a state of a run of `b`, for any checker and flag set.
Move both cursors of `s` forward by `a.length`, and run the loop over `a ++ b` from that state.
The result is the loop over `b` from `s`, with both cursors of the final state moved forward by `a.length`.
Every opcode is covered, including the signature opcodes and `OP_CODESEPARATOR`.
The separator cursor of the shifted state is at or after `a.length`, so no script code reads a byte of `a`.
-/
theorem evalLoop_append_shift (a b : List UInt8) (s : ExecState) :
    evalLoop checker flags (a ++ b) (s.shift a.length) =
      (evalLoop checker flags b s).map (ExecState.shift a.length) := by
  induction s using evalLoop.induct (checker := checker) (flags := flags) (script := b) with
  | case1 s hr _ | case2 s hr _ =>
    have hle := readInstruction_atEnd_iff.mp hr
    rw [evalLoop_atEnd hle, evalLoop_atEnd (by simp [ExecState.shift]; omega)]
    show (if s.vfExec = [] then _ else _) = _
    split <;> rfl
  | case3 s o p c hr =>
    have h := readInstruction_append_shift a b s.pc
    rw [hr] at h
    rw [evalLoop_truncated hr, evalLoop_truncated (s := s.shift a.length) h]
    rfl
  | case4 s i hr _ u hu ih =>
    have h := readInstruction_append_shift a b s.pc
    rw [hr] at h
    rw [evalLoop_instruction hr, evalLoop_instruction (s := s.shift a.length) h, evalInstruction_append_shift, hu]
    exact ih
  | case5 s i hr _ e he =>
    have h := readInstruction_append_shift a b s.pc
    rw [hr] at h
    rw [evalLoop_instruction hr, evalLoop_instruction (s := s.shift a.length) h, evalInstruction_append_shift, he]
    rfl
  | case6 s i hr _ u hu =>
    have h := readInstruction_append_shift a b s.pc
    rw [hr] at h
    rw [evalLoop_instruction hr, evalLoop_instruction (s := s.shift a.length) h, evalInstruction_append_shift, hu]
    rfl

/--
The second part alone, from a state of the whole script.
Let `t` be a state whose cursor and separator cursor are both at or after `a.length`.
Then the loop over `a ++ b` from `t` is the loop over `b` from `t` with both cursors moved back by `a.length`, and both cursors of the final state moved forward again.
A state after an executed `OP_CODESEPARATOR` at the end of `a` meets the hypothesis on the separator cursor.
A state whose separator cursor lies inside `a` does not: a signature opcode of `b` then hashes bytes of `a`.
-/
theorem evalLoop_append_right {a b : List UInt8} {t : ExecState} (hpc : a.length ≤ t.pc)
    (hb : a.length ≤ t.beginCodeHash) :
    evalLoop checker flags (a ++ b) t =
      (evalLoop checker flags b
        { t with pc := t.pc - a.length, beginCodeHash := t.beginCodeHash - a.length }).map
        (ExecState.shift a.length) := by
  have ht : t = ExecState.shift a.length
      { t with pc := t.pc - a.length, beginCodeHash := t.beginCodeHash - a.length } := by
    cases t
    simp only [ExecState.shift, ExecState.mk.injEq, true_and, and_true]
    simp only at hpc hb
    omega
  conv => lhs; rw [ht]
  exact evalLoop_append_shift a b _

end DogeLib.Script
