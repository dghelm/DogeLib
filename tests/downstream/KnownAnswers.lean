module

public import DogeLib.Script.CoreVerifier
public import DogeLib.Script.MultisigRecovery
public import Lean.Data.Json.Parser

/-!
# Two Core-signed spends through the compiled specification

A downstream project checks its own bytes against DogeLib in this way.
The program reads two records of `tests/script/signed-spends/recovery.jsonl`.
Dogecoin Core's signer at `e0a1c157791544e818c901bd9341896965afbf9d` wrote the transactions, the output script and the expected results, as that directory's README records.
No DogeLib result supplies an expectation.

- `multisig-12` is a 2-of-3 spend with keys 1 and 2, and Core's `VerifyScript` accepts it.
- `multisig-output-value` changes the output value after signing, and Core rejects it with `EVAL_FALSE`.

For each record, the program checks four results:

1. `Transaction.decodeBaseComplete` reads the whole transaction.
2. `multisigRecoveryScript` and `p2shScriptPubKey` give the record's redeem script and output script from its keys.
3. `verifyLegacySpend` with `coreVerifier` and the record's flags gives Core's verdict.
4. A rejection has Core's `ScriptError` name.

The four checks are compiled checks of two inputs, not a proof of agreement with Core.
Run it from `tests/downstream`, or give the path of the fixture as the only argument.
-/

namespace ConsumerKnownAnswers

open DogeLib.Script DogeLib.Transaction

/-- The value of one hexadecimal digit, or `none` for another character. -/
def hexDigit (c : Char) : Option UInt8 :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat).toUInt8
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10).toUInt8
  else none

/-- The bytes of a lowercase hexadecimal string of even length, or `none`. -/
def parseHex (s : String) : Option (List UInt8) :=
  let rec go : List Char → Option (List UInt8)
    | [] => some []
    | hi :: lo :: rest => do
      let h ← hexDigit hi
      let l ← hexDigit lo
      return (h * 16 + l) :: (← go rest)
    | [_] => none
  go s.toList

/-- One string field of a record. -/
def field (j : Lean.Json) (name : String) : Except String String := do
  (← j.getObjVal? name).getStr?

/-- One hexadecimal field of a record, as bytes. -/
def hexField (j : Lean.Json) (name : String) : Except String (List UInt8) := do
  match parseHex (← field j name) with
  | some bytes => pure bytes
  | none => throw s!"{name} is not hexadecimal"

/-- Check one record, and return the description of each failed check. -/
def checkRecord (j : Lean.Json) : Except String (List String) := do
  let id ← field j "id"
  let keys ← (← (← j.getObjVal? "keys").getArr?).toList.mapM (hexField · "pubkey_hex")
  let flags ← (← j.getObjVal? "flags").getNat?
  let index ← (← j.getObjVal? "input_index").getNat?
  let valid ← (← j.getObjVal? "core_valid").getBool?
  let error ← field j "core_error"
  let redeem ← hexField j "redeem_script_hex"
  let prev ← hexField j "script_pubkey_hex"
  let txBytes ← hexField j "tx_hex"
  let mut failures : List String := []
  match keys with
  | [k1, k2, k3, recovery] =>
    let built := multisigRecoveryScript 2 [k1, k2, k3] recovery
    unless built == redeem do failures := failures ++ [s!"{id}: multisigRecoveryScript differs from redeem_script_hex"]
    unless p2shScriptPubKey built == prev do
      failures := failures ++ [s!"{id}: p2shScriptPubKey differs from script_pubkey_hex"]
  | _ => failures := failures ++ [s!"{id}: expected four keys"]
  let tx ← match Transaction.decodeBaseComplete txBytes with
    | .ok tx => pure tx
    | .error _ => throw s!"{id}: tx_hex does not decode as one complete base transaction"
  let some prevScript := DogeLib.Serialization.CountedList.ofList? prev
    | throw s!"{id}: script_pubkey_hex exceeds the counted-list bound"
  if flags ≥ 2 ^ 32 then throw s!"{id}: flags exceed 32 bits"
  if index ≥ 2 ^ 32 then throw s!"{id}: input_index exceeds 32 bits"
  let nIn := index.toUInt32
  if hi : nIn.toNat < tx.inputs.val.length then
    if hn : tx.inputs.val.length < 2 ^ 32 then
      if ho : tx.outputs.val.length < 2 ^ 32 then
        let ctx : InputContext := ⟨tx, nIn, hi, hn, ho⟩
        let got := verifyLegacySpend ctx ⟨prevScript⟩ flags.toUInt32 coreVerifier
        let agrees := match got with
          | .accepted => valid && error == "OK"
          | .rejected e => !valid && e.name == error
          | .unsupported _ => false
        unless agrees do
          failures := failures ++ [s!"{id}: got {repr got}, Core gives valid={valid}, error={error}"]
        return failures
      else throw s!"{id}: too many outputs"
    else throw s!"{id}: too many inputs"
  else throw s!"{id}: input_index selects no input"

/-- The two records that the program checks. -/
def selected : List String := ["multisig-12", "multisig-output-value"]

end ConsumerKnownAnswers

open ConsumerKnownAnswers in
/-- Read the fixture, check the two selected records, and return 0 only if every check passes. -/
public def main (args : List String) : IO UInt32 := do
  let path : System.FilePath := args.headD "../script/signed-spends/recovery.jsonl"
  let lines := ((← IO.FS.readFile path).splitOn "\n").filter (!·.isEmpty)
  let mut seen : List String := []
  let mut failures : List String := []
  for text in lines do
    let j ← IO.ofExcept (Lean.Json.parse text)
    let id ← IO.ofExcept (field j "id")
    if selected.contains id then
      seen := seen ++ [id]
      match checkRecord j with
      | .ok fs => failures := failures ++ fs
      | .error e => failures := failures ++ [e]
  for id in selected do
    unless seen.count id == 1 do failures := failures ++ [s!"{id}: expected exactly one record"]
  for f in failures do IO.eprintln s!"FAIL {f}"
  IO.println s!"downstream known answers: {seen.length} records, {failures.length} failures"
  return if failures.isEmpty then 0 else 1
