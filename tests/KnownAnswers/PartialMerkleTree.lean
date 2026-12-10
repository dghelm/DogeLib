import DogeLib.Block
import KnownAnswers.Block

/-!
## The partial Merkle tree

Known answers for `DogeLib.Block.PartialMerkleTree` through the compiled code (design record 0015, stage 7).
`tests/block/derive_partial_merkle_trees.py` writes the fixture `tests/block/partial-merkle-tree.json` with hashlib, without DogeLib code.
Its docstring states the method, the inputs and the reading of each hand-written tree.
`tests/block/README.md` records the provenance.

The checks follow Core's tests of `src/test/pmt_tests.cpp` at the pin:

- `checkPmtTest1`: the rule of `pmt_test1`, with Core's twelve counts and Core's transaction IDs.
  The masks are the fixture's own, because the fixture does not reproduce Core's random generator.
- `checkMalleability`: `pmt_malleability`. The built tree of Core's twelve IDs fails with `equalChildren`.
- `checkNodeProof`: the `gettxoutproof` result of a node at v1.14.9, from `tests/block/mainnet-txoutproof`.
- `checkHandTrees`: one tree for each failure of `extractMatches`, both forms of padding, and the adapter errors of the builder.

These checks do not run Dogecoin Core.
-/

namespace KnownAnswers.PartialMerkleTree
open DogeLib DogeLib.Block DogeLib.Serialization
open KnownAnswers.Sha256Cavp (parseHex toHex)
open KnownAnswers.Block (require jsonFile parseHash)

/-- A hash in internal byte order, without padding or truncation. -/
def parseInternal (s : String) : Except String Hash256 := do
  let some h := Hash256.ofBytes? (← parseHex s).toList | throw "expected a 32-byte hash"
  return h

/-- The bytes of a hexadecimal field. -/
def hexField (j : Lean.Json) (key : String) : Except String (List UInt8) := do
  return (← parseHex (← j.getObjValAs? String key)).toList

/-- A list of hashes in internal byte order. -/
def hashList (j : Lean.Json) (key : String) : Except String (List Hash256) := do
  (← (← j.getObjVal? key).getArr?).toList.mapM fun e => do parseInternal (← e.getStr?)

/-- A list of booleans. -/
def boolList (j : Lean.Json) (key : String) : Except String (List Bool) := do
  (← (← j.getObjVal? key).getArr?).toList.mapM (·.getBool?)

/-- Core's transaction `j` of `pmt_test1`: version 1, no inputs, no outputs and `nLockTime = j`.
The ID is the double SHA-256 of its 10 bytes. -/
def testTxid (j : Nat) : Hash256 :=
  Transaction.digestToHash256 (Cryptography.Hash.Sha256d.hash
    (([1, 0, 0, 0, 0, 0] : List UInt8) ++ Codec.encode (UInt32.ofNat j)).toByteArray)

/-- Whether two results of `extractMatches` are equal. -/
def sameExtract : Except ExtractError Extracted → Except ExtractError Extracted → Bool
  | .ok a, .ok b => decide (a = b)
  | .error a, .error b => decide (a = b)
  | _, _ => false

/-- Whether the bytes read as one tree whose `extractMatches` gives `expected`. -/
def readExtracts (bytes : List UInt8) (expected : Except ExtractError Extracted) : Bool :=
  match PartialMerkleTree.decodeComplete bytes with
  | .ok t => sameExtract t.extractMatches expected
  | .error _ => false

/-- The name of an `ExtractError`, as the fixture writes it. -/
def extractErrorName : ExtractError → String
  | .noTransactions => "noTransactions"
  | .tooManyTransactions => "tooManyTransactions"
  | .tooManyHashes => "tooManyHashes"
  | .tooFewBits => "tooFewBits"
  | .bitsExhausted => "bitsExhausted"
  | .hashesExhausted => "hashesExhausted"
  | .equalChildren => "equalChildren"
  | .unusedBits => "unusedBits"
  | .unusedHashes => "unusedHashes"

/-- The name of a `BuildError`, as the fixture writes it. -/
def buildErrorName : BuildError → String
  | .noLeaves => "noLeaves"
  | .tooManyLeaves => "tooManyLeaves"
  | .shortMask => "shortMask"

/-- The tree with bit `bit` of hash `n` flipped, as `Damage` of Core's test flips it (lines 24 to 28). -/
def damage (t : PartialMerkleTree) (n bit : Nat) : PartialMerkleTree :=
  { t with hashes := t.hashes.mapIdx fun i h =>
      if i = n then
        (Hash256.ofBytes? (h.val.mapIdx fun k b => if k = bit / 8 then b ^^^ (1 <<< (bit % 8).toUInt8) else b)).getD h
      else h }

/-- One mask of `pmt_test1`, with the expected values of Core's assertions. -/
structure Test1Case where
  count : Nat
  attempt : Nat
  mask : List Bool
  root : Hash256
  treeSize : Nat
  sizeBound : Nat
  treeSha256 : String
  tree : Option (List UInt8)
  damages : List (Nat × Nat)

/-- Parse one record of `pmt_test1`. The mask is the first `count` bits of its flag bytes. -/
def parseTest1 (j : Lean.Json) : Except String Test1Case := do
  let count ← (← j.getObjVal? "count").getNat?
  let damages ← (← (← j.getObjVal? "damage").getArr?).toList.mapM fun pair => do
    match (← pair.getArr?).toList with
    | [n, bit] => return (← n.getNat?, ← bit.getNat?)
    | _ => throw "expected a hash number and a bit number"
  return {
    count, attempt := ← (← j.getObjVal? "attempt").getNat?,
    mask := (bitsOfBytes (← hexField j "mask_hex")).take count,
    root := ← parseInternal (← j.getObjValAs? String "root"),
    treeSize := ← (← j.getObjVal? "tree_size").getNat?,
    sizeBound := ← (← j.getObjVal? "size_bound").getNat?,
    treeSha256 := ← j.getObjValAs? String "tree_sha256",
    tree := (hexField j "tree_hex").toOption,
    damages }

/--
The checks of one mask, as Core's `pmt_test1` makes them (lines 72 to 106).

1. `build` succeeds, and the encoding has the expected size and SHA-256, within Core's size bound.
   For the small counts the encoding is the recorded bytes.
2. `decodeComplete` reads the encoding. The read tree has the count and the hashes of the built tree, and its bits padded to a whole byte.
3. `extractMatches` of the read tree gives the expected root and the IDs that the mask selects, in order, each with its position.
4. After each of four bit flips of a hash, `extractMatches` does not give the root.
-/
def checkTest1Case (txids : List Hash256) (c : Test1Case) : IO Nat := do
  let label := s!"pmt_test1 count {c.count} attempt {c.attempt}"
  let built ← match PartialMerkleTree.build txids c.mask with
    | .ok t => pure t
    | .error e => return (← require s!"{label}: build gives {buildErrorName e}" false)
  let bytes := built.encode
  let mut failures ← require s!"{label}: size" (bytes.length == c.treeSize && bytes.length ≤ c.sizeBound)
  failures := failures + (← require s!"{label}: SHA-256 of the encoding"
    (toHex (Cryptography.Hash.Sha256.hash bytes.toByteArray) == c.treeSha256))
  if let some expected := c.tree then
    failures := failures + (← require s!"{label}: encoding" (bytes == expected))
  let read ← match PartialMerkleTree.decodeComplete bytes with
    | .ok t => pure t
    | .error _ => return failures + (← require s!"{label}: the encoding reads" false)
  failures := failures + (← require s!"{label}: the read tree"
    (read.count == built.count && read.hashes == built.hashes &&
      read.bits.take built.bits.length == built.bits && read.bits.length == 8 * ((built.bits.length + 7) / 8) &&
      (read.bits.drop built.bits.length).all (!·)))
  let expected := (txids.zip c.mask).zipIdx.filterMap fun ((id, selected), p) =>
    if selected then some (id, UInt32.ofNat p) else none
  failures := failures + (← require s!"{label}: root and matches"
    (sameExtract read.extractMatches (.ok ⟨c.root, expected⟩)))
  for (n, bit) in c.damages do
    failures := failures + (← require s!"{label}: a flipped bit {bit} of hash {n} does not give the root"
      (match (damage read n bit).extractMatches with
        | .ok r => r.root != c.root
        | .error _ => true))
  return failures

/-- Read the fixture, or report the failure. -/
def fixture : IO Lean.Json :=
  KnownAnswers.Block.jsonFile "tests/block/partial-merkle-tree.json"

/-- The rule of Core's `pmt_test1` on its twelve counts, with 14 masks for each count. -/
def checkPmtTest1 : IO Nat := do
  let some cases := ((← fixture).getObjVal? "pmt_test1" >>= Lean.Json.getArr?).toOption
    | return (← require "partial Merkle tree fixture: pmt_test1" false)
  let mut failures := 0
  let mut counts : List Nat := []
  for j in cases do
    match parseTest1 j with
    | .error e => failures := failures + (← require s!"pmt_test1 record: {e}" false)
    | .ok c =>
      unless counts.contains c.count do counts := counts ++ [c.count]
      failures := failures + (← checkTest1Case ((List.range c.count).map testTxid) c)
  failures := failures + (← require "pmt_test1 has Core's twelve counts"
    (counts == [1, 4, 7, 17, 56, 100, 127, 256, 312, 513, 1000, 4095] && cases.size == 168))
  IO.println s!"partial Merkle tree, rule of pmt_test1: {cases.size} masks of {counts.length} counts; {failures} failures"
  return failures

/-- Core's `pmt_malleability`: the builder gives a tree, and the extractor rejects it for two equal children. -/
def checkMalleability : IO Nat := do
  let j ← fixture
  let case : Except String (List Hash256 × List Bool) := do
    let m ← j.getObjVal? "malleability"
    return (← hashList m "txids", ← boolList m "mask")
  match case with
  | .error e => return (← require s!"malleability record: {e}" false)
  | .ok (txids, mask) =>
    let mut failures ← require "malleability: twelve IDs" (txids.length == 12 && mask.length == 12)
    match PartialMerkleTree.build txids mask with
    | .error e => failures := failures + (← require s!"malleability: build gives {buildErrorName e}" false)
    | .ok tree =>
      failures := failures + (← require "malleability: the extractor gives equalChildren"
        (sameExtract tree.extractMatches (.error .equalChildren)))
      failures := failures + (← require "malleability: the same result after a write and a read"
        (readExtracts tree.encode (.error .equalChildren)))
    IO.println s!"partial Merkle tree, pmt_malleability: {failures} failures"
    return failures

/--
The `gettxoutproof` result of `tests/block/mainnet-txoutproof/proof.json`.

`MerkleBlock.decodeComplete` in the base mode reads all its bytes, and `MerkleBlock.encode` writes them again.
`extractMatches` gives the Merkle root of the header and one match: the transaction ID of the fixture at position 2.
`build` on the five transaction IDs of the block, with the mask of that position, gives the tree of the node.
-/
def checkNodeProof : IO Nat := do
  let proofJson ← KnownAnswers.Block.jsonFile "tests/block/mainnet-txoutproof/proof.json"
  let j ← fixture
  let parsed : Except String (List UInt8 × Hash256 × List Hash256 × Nat × List UInt8) := do
    let node ← j.getObjVal? "node"
    let txid ← KnownAnswers.Block.parseHash (← proofJson.getObjValAs? String "txid")
    return (← hexField proofJson "proof_hex", txid, ← hashList node "txids",
      ← (← node.getObjVal? "position").getNat?, ← hexField node "tree_hex")
  match parsed with
  | .error e => return (← require s!"node proof record: {e}" false)
  | .ok (proof, txid, txids, position, treeBytes) =>
    let block ← match MerkleBlock.decodeComplete .base proof with
      | .ok b => pure b
      | .error _ => return (← require "node proof: the proof reads" false)
    let mut failures ← require "node proof: the encoding is the proof" (block.encode .base == proof)
    failures := failures + (← require "node proof: the header has an AuxPoW payload" block.header.auxpow.isSome)
    failures := failures + (← require "node proof: root and match"
      (sameExtract block.tree.extractMatches
        (.ok ⟨block.header.pure.hashMerkleRoot, [(txid, UInt32.ofNat position)]⟩)))
    failures := failures + (← require "node proof: the ID is the ID of the block at the position"
      (txids[position]? == some txid))
    let mask := (List.range txids.length).map (· == position)
    failures := failures + (← require "node proof: build gives the tree of the node"
      ((PartialMerkleTree.build txids mask).toOption.map (·.encode) == some treeBytes &&
        block.tree.encode == treeBytes))
    IO.println s!"partial Merkle tree, node proof of {proof.length} bytes: {failures} failures"
    return failures

/--
The hand-written trees of the fixture.

Each accepted tree gives its root and its matches, and each rejected tree gives its `ExtractError`.
The tree `long-mask` is also the tree that `build` gives for a mask with more entries than the list.
Each input of `builder_errors` gives its `BuildError`.
No test holds a list of more than 2^30 IDs, so `tooManyLeaves` has no case.
-/
def checkHandTrees : IO Nat := do
  let j ← fixture
  let arr (key : String) : Array Lean.Json := ((j.getObjVal? key >>= Lean.Json.getArr?).toOption).getD #[]
  let mut failures ← require "hand trees: 3 accepted, 9 rejected and 2 builder errors"
    ((arr "accepted").size == 3 && (arr "rejected").size == 9 && (arr "builder_errors").size == 2)
  for case in arr "accepted" do
    let parsed : Except String (String × List UInt8 × Hash256 × List (Hash256 × UInt32) ×
        Option (List Hash256 × List Bool)) := do
      let matched ← (← (← case.getObjVal? "matched").getArr?).toList.mapM fun pair => do
        match (← pair.getArr?).toList with
        | [id, p] => return (← parseInternal (← id.getStr?), UInt32.ofNat (← p.getNat?))
        | _ => throw "expected an ID and a position"
      let input := (do return (← hashList case "txids", ← boolList case "mask") :
        Except String (List Hash256 × List Bool)).toOption
      return (← case.getObjValAs? String "name", ← hexField case "tree_hex",
        ← parseInternal (← case.getObjValAs? String "root"), matched, input)
    match parsed with
    | .error e => failures := failures + (← require s!"accepted record: {e}" false)
    | .ok (name, bytes, root, matched, input) =>
      failures := failures + (← require s!"accepted {name}"
        (readExtracts bytes (.ok ⟨root, matched⟩)))
      if let some (txids, mask) := input then
        failures := failures + (← require s!"accepted {name}: build gives the tree"
          ((PartialMerkleTree.build txids mask).toOption.map (·.encode) == some bytes))
  let mut errors : List String := []
  for case in arr "rejected" do
    let parsed : Except String (String × List UInt8 × String) := do
      return (← case.getObjValAs? String "name", ← hexField case "tree_hex", ← case.getObjValAs? String "error")
    match parsed with
    | .error e => failures := failures + (← require s!"rejected record: {e}" false)
    | .ok (name, bytes, error) =>
      errors := errors ++ [error]
      failures := failures + (← require s!"rejected {name}: {error}"
        (match PartialMerkleTree.decodeComplete bytes with
          | .ok t => (match t.extractMatches with
            | .error e => extractErrorName e == error
            | .ok _ => false)
          | .error _ => false))
  failures := failures + (← require "rejected trees: one for each ExtractError"
    (errors == ["noTransactions", "tooManyTransactions", "tooManyHashes", "tooFewBits", "bitsExhausted",
      "hashesExhausted", "equalChildren", "unusedBits", "unusedHashes"]))
  for case in arr "builder_errors" do
    let parsed : Except String (String × List Hash256 × List Bool × String) := do
      return (← case.getObjValAs? String "name", ← hashList case "txids", ← boolList case "mask",
        ← case.getObjValAs? String "error")
    match parsed with
    | .error e => failures := failures + (← require s!"builder error record: {e}" false)
    | .ok (name, txids, mask, error) =>
      failures := failures + (← require s!"builder error {name}: {error}"
        (match PartialMerkleTree.build txids mask with
          | .error e => buildErrorName e == error
          | .ok _ => false))
  failures := failures + (← require "an empty tree from the reader fails at the count"
    (readExtracts [0, 0, 0, 0, 0, 0] (.error .noTransactions)))
  IO.println s!"partial Merkle tree, hand-written trees: 3 accepted, 9 rejected, 2 builder errors; {failures} failures"
  return failures

end KnownAnswers.PartialMerkleTree

/-- Named checks for the partial Merkle tree, in alphabetical order. -/
def KnownAnswers.PartialMerkleTree.checks : List (String × IO Nat) := [
  ("pmtHandTrees", KnownAnswers.PartialMerkleTree.checkHandTrees),
  ("pmtMalleability", KnownAnswers.PartialMerkleTree.checkMalleability),
  ("pmtNodeProof", KnownAnswers.PartialMerkleTree.checkNodeProof),
  ("pmtTest1", KnownAnswers.PartialMerkleTree.checkPmtTest1)
]
