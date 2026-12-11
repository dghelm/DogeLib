import DogeLib.Proposals
import KnownAnswers.Common

/-!
## Proposals: the proposed revision `No64ByteTransactions`

`No64ByteTransactions` is the revision of design record 0017.
These cases run `size64`, the test `blockTxTest` of the revision and `checkTransaction` through the compiled code.
No expected value comes from DogeLib.

### The test vectors of BIP 54

`bip54Cases` holds the 13 cases of `bip-0054/test_vectors/txsize.json` in `bitcoin/bips`, at commit `fa608987ea064050535c72e8ddf16f0dcffc4dd4` (SOURCES.md, P6).
Each case is a transaction in hexadecimal digits, and whether it is valid under the size rule of BIP 54.
The comments are those of the file.
The file is part of BIP 54, whose licence is CC0-1.0.
The expected value of each case is its field `valid`: `size64` is true exactly when `valid` is false.

`Transaction.decodeAllowWitnessComplete` decodes every case, and the size is that of the base serialization of the result.
Four cases have witness data. The nine other cases are also read with `Transaction.decodeBaseComplete`.
The cases are Bitcoin transactions. They test the size of a serialization, which has the same form in Dogecoin, and they are no evidence about Dogecoin history.

### Made transactions

Design record 0017, section 3.2, counts the bytes of a base serialization from Core's code (SOURCES.md, D4 and D1).
A transaction with one input and one output has 60 bytes and the bytes of its two scripts.
The expected sizes below come from that count, by hand:

- A transaction that is not a coinbase, with each pair of script lengths of the sum 4: 64 bytes. With the sum 3 and the sum 5: 63 and 65 bytes.
  `checkTransaction` accepts each one. It has one input whose outpoint is not null and one output of 0. Core's `CheckTransaction` has no test of a script length for such a transaction (D106, lines 527 to 574).
- A coinbase with the pairs 2 and 2, 3 and 1, 4 and 0: 64 bytes, and `checkTransaction` accepts it. Core requires a coinbase `scriptSig` of 2 to 100 bytes (D106, lines 562 to 564).
- A coinbase with the pairs 2 and 1, and 2 and 3: 63 and 65 bytes. `checkTransaction` accepts each one, because the `scriptSig` has 2 bytes.
- A coinbase with the pair 1 and 3: 64 bytes, and `checkTransaction` rejects it with `bad-cb-length`.
- A transaction without inputs and with six outputs that have empty scripts: 10 bytes and six times 9 bytes, which is 64. `checkTransaction` rejects it with `bad-txns-vin-empty` (D106, lines 530 and 531).

The test of the revision rejects each transaction of 64 bytes when `active` is true, with the index that it gets.
It accepts each one when `active` is false, and it accepts the transactions of 63 and 65 bytes for both values.
-/

namespace KnownAnswers.Proposals.No64ByteTransactions

open DogeLib DogeLib.Block DogeLib.Transaction DogeLib.Serialization
open DogeLib.Proposals.Framework DogeLib.Proposals.No64ByteTransactions

/-- Check a condition and report its label on failure. Returns the number of failures. -/
def require (label : String) (ok : Bool) : IO Nat := do
  if ok then return 0
  IO.eprintln s!"FAIL No64ByteTransactions: {label}"
  return 1

/--
The cases of `txsize.json` of BIP 54 (SOURCES.md, P6): the comment, the transaction and the field `valid`.
The material from `bitcoin/bips` at commit `fa608987ea064050535c72e8ddf16f0dcffc4dd4`, licence CC0-1.0, starts here.
-/
def bip54Cases : List (String × String × Bool) := [
  ("A 63-byte legacy transaction.",
    "0200000001827da3d85a6547d6b03662d2cb86982d655a6f390547285a3bf9ec9f28e0c8831500000000ffffffff0100000000000000000300515200000000", true),
  ("A 61-byte legacy transaction with a witness.",
    "02000000000101827da3d85a6547d6b03662d2cb86982d655a6f390547285a3bf9ec9f28e0c8831500000000ffffffff01000000000000000000010000000000", true),
  ("A 64-byte legacy transaction (4 bytes in spk).",
    "0200000001827da3d85a6547d6b03662d2cb86982d655a6f390547285a3bf9ec9f28e0c8831500000000ffffffff010000000000000000040051525400000000", false),
  ("A 64-byte legacy transaction (4 bytes in scriptsig).",
    "0200000001827da3d85a6547d6b03662d2cb86982d655a6f390547285a3bf9ec9f28e0c883150000000403424242ffffffff010040075af07507000000000000", false),
  ("A 65-byte legacy transaction.",
    "0200000001827da3d85a6547d6b03662d2cb86982d655a6f390547285a3bf9ec9f28e0c8831500000000ffffffff01000000000000000005005152545800000000", true),
  ("A 64-byte Segwit transaction.",
    "02000000000101827da3d85a6547d6b03662d2cb86982d655a6f390547285a3bf9ec9f28e0c8831500000000ffffffff01000000000000000004005152540108213245576281941200000000", false),
  ("A 64-byte Segwit transaction (1 p2tr input, 1 p2a output).",
    "02000000000101827da3d85a6547d6b03662d2cb86982d655a6f390547285a3bf9ec9f28e0c8831500000000ffffffff0100000000000000000451024e7301415a78b5a14a2527feb02c08b8124e74c3b9bcc1bd3dba1fbfa87f1c930f28a46fea2bf375105dfd835e212c9127aad4976c46ef86be02edbb681e6f38f9a9e06f0100000000", false),
  ("A 64-byte Segwit transaction (1 p2tr input with annex, 1 OP_RETURN output).",
    "02000000000101827da3d85a6547d6b03662d2cb86982d655a6f390547285a3bf9ec9f28e0c8831500000000ffffffff010000000000000000046a02ab0102415a78b5a14a2527feb02c08b8124e74c3b9bcc1bd3dba1fbfa87f1c930f28a46fea2bf375105dfd835e212c9127aad4976c46ef86be02edbb681e6f38f9a9e06f01064242ffab212100000000", false),
  ("Historical 64-byte transaction 892f44a49de6f5b212cdbea514d09e692d9fed5d897f37bcef14bd0eedebf193",
    "0200000001deb98691723fa71260ffca6ea0a7bc0a63b0a8a366e1b585caad47fb269a2ce401000000030251b201000000010000000000000000016a00000000", false),
  ("Historical 64-byte transaction bbf71454857438c6dfd64c0d92a7c5360a8d8d57c9202f5806449e5b0d26b848",
    "01000000010d0afe3d74062ee60c0ec55579d691d8c8af5c04eb97b777157a21a8c5fb143d00000000035101b100000000010000000000000000016a01000000", false),
  ("Historical 64-byte transaction 6713d61a83e3d095582211ea8d6db452ac7561e863decba7c4046fb9f6d88aa0",
    "02000000011658a33df410379bb512206659910c9fbd0e50bfb732f7be9936558ff036919401000000035101b201000000010000000000000000016a00000000", false),
  ("Historical 64-byte transaction 7f2efc6546011ad3227b2da678be0d30c7f4b08e2ce57b5edadd437f9e27a612",
    "02000000011a7a4cf262fb7e53e2e6e0b2ef8b763f6ee97d8681ca968d1938418d56e6c38700000000035101b201000000010000000000000000016a00000000", false),
  ("Historical 64-byte transaction 5302e01dc4b7e34314a34c7c3347107e612b9524be684d388cd4d2ca35ff1ec9",
    "01000000019222bbb054bb9f94571dfe769af5866835f2a97e883959fa757de4064bed8bca01000000035101b100000000010000000000000000016a01000000", false)]
-- The material from `bitcoin/bips` ends here.

/-- Whether the test of the revision accepts the transaction, for a value of `active`, at height 0 and index 0. -/
def testAccepts (active : Bool) (tx : Transaction) : Bool := (blockTxTest active 0 0 tx).isOk

/-- One case of `bip54Cases`: the size test gives the field `valid`, for the decoded transaction. -/
def checkBip54Case (c : String × String × Bool) : IO Nat := do
  let (comment, hex, valid) := c
  match KnownAnswers.Sha256Cavp.parseHex hex with
  | .error e => require s!"{comment}: {e}" false
  | .ok bytes =>
    match Transaction.decodeAllowWitnessComplete bytes.toList with
    | .error _ => require s!"{comment}: the reader rejects the case" false
    | .ok w =>
      let mut failures := 0
      failures := failures + (← require s!"{comment}: size64" (size64 w.tx == !valid))
      failures := failures + (← require s!"{comment}: active test" (testAccepts true w.tx == valid))
      failures := failures + (← require s!"{comment}: inactive test" (testAccepts false w.tx))
      if !w.hasWitness then
        failures := failures + (← require s!"{comment}: base reader"
          (match Transaction.decodeBaseComplete bytes.toList with
            | .ok tx => tx == w.tx && bytes.size == (Codec.encode tx).length
            | .error _ => false))
      return failures

/-- A script of `n` bytes, each `0x51`. The scripts of this module are short. -/
def scriptOfLength (n : Nat) : Transaction.Script :=
  if h : (List.replicate n (0x51 : UInt8)).length < 2 ^ 64 then ⟨⟨List.replicate n 0x51, h⟩⟩ else ⟨⟨[], by decide⟩⟩

/-- A list as a counted list. The lists of this module are short. -/
def counted {α : Type} (l : List α) : CountedList α :=
  if h : l.length < 2 ^ 64 then ⟨l, h⟩ else ⟨[], by simp⟩

/-- An outpoint that is not null: the zero hash and the index 0. -/
def somePrevout : OutPoint := ⟨Hash256.zero, 0⟩

/-- A transaction with one input and one output of 0, with scripts of `sig` and `spk` bytes. The input spends `prevout`. -/
def oneInOneOut (prevout : OutPoint) (sig spk : Nat) : Transaction :=
  { version := 1
    inputs := counted [{ prevout, scriptSig := scriptOfLength sig, sequence := 0xffffffff }]
    outputs := counted [{ value := 0, scriptPubKey := scriptOfLength spk }]
    lockTime := 0 }

/-- A transaction without inputs, with six outputs of 0 that have empty scripts. -/
def sixOutputs : Transaction :=
  { version := 1
    inputs := counted []
    outputs := counted (List.replicate 6 { value := 0, scriptPubKey := scriptOfLength 0 })
    lockTime := 0 }

/-- The size of the base serialization. -/
def size (tx : Transaction) : Nat := (Codec.encode tx).length

/-- Whether `checkTransaction` accepts the transaction, with the test of duplicate inputs. -/
def checkAccepts (tx : Transaction) : Bool :=
  match checkTransaction tx true with
  | .ok () => true
  | .error _ => false

/-- Whether `checkTransaction` rejects the transaction with the error `e`, with the test of duplicate inputs. -/
def checkRejects (tx : Transaction) (e : CheckTransactionError) : Bool :=
  match checkTransaction tx true with
  | .ok () => false
  | .error e' => e' == e

/-- The checks of a made transaction with the expected size `expected`: the size, `size64`, and the test for both values of `active`. -/
def checkSize (label : String) (tx : Transaction) (expected : Nat) : IO Nat := do
  let mut failures := 0
  failures := failures + (← require s!"{label}: size" (size tx == expected))
  failures := failures + (← require s!"{label}: size64" (size64 tx == (expected == 64)))
  failures := failures + (← require s!"{label}: active test" (testAccepts true tx == (expected != 64)))
  failures := failures + (← require s!"{label}: inactive test" (testAccepts false tx))
  return failures

/-- The known answers of the proposed revision `No64ByteTransactions`. -/
def check : IO Nat := do
  let mut failures := 0
  failures := failures + (← require "bip54: 13 cases" (bip54Cases.length == 13))
  for c in bip54Cases do
    failures := failures + (← checkBip54Case c)
  -- A transaction that is not a coinbase: each pair of lengths with the sum 4, and the sums 3 and 5.
  for (sig, spk) in [(0, 4), (1, 3), (2, 2), (3, 1), (4, 0)] do
    let tx := oneInOneOut somePrevout sig spk
    failures := failures + (← checkSize s!"spend {sig}+{spk}" tx 64)
    failures := failures + (← require s!"spend {sig}+{spk}: checkTransaction" (checkAccepts tx))
  for (sig, spk) in [(0, 3), (3, 0), (1, 2)] do
    let tx := oneInOneOut somePrevout sig spk
    failures := failures + (← checkSize s!"spend {sig}+{spk}" tx 63)
    failures := failures + (← require s!"spend {sig}+{spk}: checkTransaction" (checkAccepts tx))
  for (sig, spk) in [(0, 5), (5, 0), (2, 3)] do
    let tx := oneInOneOut somePrevout sig spk
    failures := failures + (← checkSize s!"spend {sig}+{spk}" tx 65)
    failures := failures + (← require s!"spend {sig}+{spk}: checkTransaction" (checkAccepts tx))
  -- A coinbase: the three pairs that `checkTransaction` accepts, and the pair that it rejects.
  for (sig, spk) in [(2, 2), (3, 1), (4, 0)] do
    let tx := oneInOneOut OutPoint.null sig spk
    failures := failures + (← checkSize s!"coinbase {sig}+{spk}" tx 64)
    failures := failures + (← require s!"coinbase {sig}+{spk}: isCoinBase" tx.isCoinBase)
    failures := failures + (← require s!"coinbase {sig}+{spk}: checkTransaction" (checkAccepts tx))
  let shortCoinbase := oneInOneOut OutPoint.null 1 3
  failures := failures + (← checkSize "coinbase 1+3" shortCoinbase 64)
  failures := failures + (← require "coinbase 1+3: bad-cb-length"
    (checkRejects shortCoinbase .coinbaseLength))
  for ((sig, spk), expected) in [((2, 1), 63), ((2, 3), 65)] do
    let tx := oneInOneOut OutPoint.null sig spk
    failures := failures + (← checkSize s!"coinbase {sig}+{spk}" tx expected)
    failures := failures + (← require s!"coinbase {sig}+{spk}: isCoinBase" tx.isCoinBase)
    failures := failures + (← require s!"coinbase {sig}+{spk}: checkTransaction" (checkAccepts tx))
  -- No inputs and six outputs: 64 bytes, and `checkTransaction` rejects it.
  failures := failures + (← checkSize "six outputs" sixOutputs 64)
  failures := failures + (← require "six outputs: bad-txns-vin-empty"
    (checkRejects sixOutputs .vinEmpty))
  -- The rejection has the index that the test gets.
  failures := failures + (← require "rejection index"
    (match blockTxTest true 7 3 (oneInOneOut somePrevout 2 2) with
      | .rejected (.inr (.size64 3)) => true
      | _ => false))
  IO.println s!"Proposals No64ByteTransactions: 13 cases of BIP 54 and 18 made transactions, {failures} failures"
  return failures

end KnownAnswers.Proposals.No64ByteTransactions
