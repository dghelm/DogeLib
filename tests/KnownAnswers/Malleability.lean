import DogeLib.Block.Proofs.Malleability
import KnownAnswers.Common

/-!
# One spend and its S twin

A Pay to Public Key Hash (P2PKH) spend and the same spend with S replaced by `n - S`.
Both pass the script loop of `CheckInputs` at the flags of `ConnectBlock`, and they have different transaction IDs.
The check instantiates `DogeLib.Block.checkInputScripts_p2pkh_negateS` on real bytes. It constructs no proof term.

## Provenance

- The spend is the case `P2PKH` of Core's `src/test/data/script_tests.json`, line 1277, as `tests/script/corpus/script_tests.jsonl` records it with its transactions.
  Core expects `OK` for it with no flags.
- The twin signature, the twin transaction and both transaction IDs come from a Python computation, not from DogeLib.
  It reads R and S from the DER bytes, writes `n - S` as a DER integer, and hashes each serialization twice with `hashlib.sha256`.
  The IDs are in the order of the digest bytes. Core displays them reversed.
- Core's verdicts for the twin come from the Core harness (`core-oracle`, `script.verify_legacy`) at `e0a1c157`, run on 2026-11-30.
  It accepted both transactions with the flags 1, 5 and 517, and it rejected the twin with `SIG_HIGH_S` with the flags 13 and 525.
  The flags 1, 5 and 517 are `P2SH`, with `DERSIG`, and with `CHECKLOCKTIMEVERIFY`: `connectScriptFlags` at the heights 0, 1,034,383 and 3,464,751.
  The flags 13 and 525 add `LOW_S`.
-/

namespace KnownAnswers.Malleability

open DogeLib.Script DogeLib.Transaction DogeLib.Block

/-- The signature of the corpus spend, with its hash-type byte. S is at most half the group order. -/
def sigHex := "304402206e05a6fe23c59196ffe176c9ddc31e73a9885638f9d1328d47c0c703863b8876022076feb53811aa5b04e0e79f938eb19906cc5e67548bc555a8e8b8b0fc603d840c01"

/-- The same signature with S replaced by `n - S`, from the Python computation. -/
def twinHex := "304502206e05a6fe23c59196ffe176c9ddc31e73a9885638f9d1328d47c0c703863b887602210089014ac7ee55a4fb1f18606c714e66f7ee50759223834a92d719ad906ff8bd3501"

/-- The public key of the corpus spend. -/
def keyHex := "038282263212c609d9ea2a6e3e172de238d8c39cabd5ac1ca10646e23fd5f51508"

/-- The 20 bytes of the key hash in the previous `scriptPubKey`. -/
def keyHashHex := "1018853670f9f3b0582c5b9ee8ce93764ac32b93"

/-- The spending transaction of the corpus case. -/
def txHex := "010000000165727fadbeecb61845edbaee327c61f78c44faa34063d27e0cc94699e8ae2069000000006a47304402206e05a6fe23c59196ffe176c9ddc31e73a9885638f9d1328d47c0c703863b8876022076feb53811aa5b04e0e79f938eb19906cc5e67548bc555a8e8b8b0fc603d840c0121038282263212c609d9ea2a6e3e172de238d8c39cabd5ac1ca10646e23fd5f51508ffffffff0100000000000000000000000000"

/-- The transaction with the twin signature, from the Python computation. -/
def twinTxHex := "010000000165727fadbeecb61845edbaee327c61f78c44faa34063d27e0cc94699e8ae2069000000006b48304502206e05a6fe23c59196ffe176c9ddc31e73a9885638f9d1328d47c0c703863b887602210089014ac7ee55a4fb1f18606c714e66f7ee50759223834a92d719ad906ff8bd350121038282263212c609d9ea2a6e3e172de238d8c39cabd5ac1ca10646e23fd5f51508ffffffff0100000000000000000000000000"

/-- The double SHA-256 of `txHex`, in digest order. -/
def txidHex := "af53db5c83e6cd2485de55fa5b6be362f6dde32c067ddea5488ffd932c2cde8f"

/-- The double SHA-256 of `twinTxHex`, in digest order. -/
def twinTxidHex := "b6fcd933f45101217575b49fe64b07e5539fd7e56b7f34ee55d0e74249f5abff"

/-- Compare the spend and its twin with the recorded bytes, IDs and verdicts. -/
def check : IO Nat := do
  let hex (s : String) : IO (List UInt8) :=
    match KnownAnswers.Sha256Cavp.parseHex s with
    | .ok b => pure b.toList
    | .error e => throw (IO.userError e)
  let sig ← hex sigHex
  let twin ← hex twinHex
  let key ← hex keyHex
  let h ← hex keyHashHex
  let txBytes ← hex txHex
  let twinTxBytes ← hex twinTxHex
  let tx ← match Transaction.decodeBaseComplete txBytes with
    | .ok tx => pure tx
    | .error _ => throw (IO.userError "the corpus transaction does not decode")
  let some spkBytes := DogeLib.Serialization.CountedList.ofList? (p2pkhScriptPubKey h)
    | throw (IO.userError "scriptPubKey bound")
  let some ssBytes := DogeLib.Serialization.CountedList.ofList? (pushScript [negateS sig, key])
    | throw (IO.userError "scriptSig bound")
  let coin : Coin := ⟨⟨0, ⟨spkBytes⟩⟩, 0, false⟩
  let tx' := tx.withScriptSig 0 ⟨ssBytes⟩
  let mut failures := 0
  let mut checks := 0
  let expect (label : String) (ok : Bool) : IO Nat := do
    unless ok do IO.eprintln s!"FAIL malleability: {label}"
    return if ok then 0 else 1
  -- The hypotheses of the theorem on these bytes.
  for (label, ok) in [
      ("key hash length", h.length == 20),
      ("scriptSig is the push of the signature and the key",
        (tx.inputs.val.map (·.scriptSig.bytes.val)) == [pushScript [sig, key]]),
      ("the signature is not the key hash", sig != h && negateS sig != h),
      ("negateS gives the recorded twin", negateS sig == twin),
      ("the changed transaction has the recorded bytes",
        (DogeLib.Serialization.Codec.encode tx' : List UInt8) == twinTxBytes),
      ("transaction ID", tx.txid.val == (← hex txidHex)),
      ("twin transaction ID", tx'.txid.val == (← hex twinTxidHex)),
      ("the two IDs differ", tx.txid != tx'.txid)] do
    checks := checks + 1
    failures := failures + (← expect label ok)
  -- Both transactions pass the script loop at the three flag sets of `ConnectBlock`.
  for height in [0, bip66Height, bip65Height] do
    for (label, t) in [("spend", tx), ("twin", tx')] do
      checks := checks + 1
      failures := failures + (← expect s!"{label} accepted at height {height}"
        (match checkInputScripts coreVerifier (connectScriptFlags height) 0 t 0 [coin] with
          | .ok () => true
          | .error _ => false))
  -- With `LOW_S`, Core rejects the twin with `SIG_HIGH_S` and accepts the spend.
  for height in [bip66Height, bip65Height] do
    let flags := connectScriptFlags height ||| ScriptFlags.lowS
    checks := checks + 2
    failures := failures + (← expect s!"spend accepted with LOW_S at height {height}"
      (verifyScript (transactionChecker tx 0 coreVerifier) flags (pushScript [sig, key]) (p2pkhScriptPubKey h) ==
        .accepted))
    failures := failures + (← expect s!"twin rejected with LOW_S at height {height}"
      (verifyScript (transactionChecker tx' 0 coreVerifier) flags (pushScript [twin, key]) (p2pkhScriptPubKey h) ==
        .rejected .sigHighS))
  IO.println s!"malleability: {checks} checks of one P2PKH spend and its S twin, {failures} failures"
  return failures

/-- Named checks for the malleability known answer. -/
def checks : List (String × IO Nat) := [
  ("malleability", check)
]

end KnownAnswers.Malleability
