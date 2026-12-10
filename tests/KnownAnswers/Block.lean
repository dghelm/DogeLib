import DogeLib.Block
import DogeLib.Block.Proofs.MerkleCoinbaseDepth
import KnownAnswers.Serialization
import KnownAnswers.Work

/-!
## Pure headers and Merkle roots

`tests/block/README.md` records fixture provenance and the limits of the independent expectations.
Header hashes use successor fields or independent Python hashlib expectations.
The Merkle vectors transcribe Core's deterministic transaction lists at the pinned revision.
-/
namespace KnownAnswers.Block
open DogeLib DogeLib.Block DogeLib.Serialization
open KnownAnswers.Sha256Cavp (parseHex toHex)

/-- Parse a display-order hash without padding or truncation. -/
def parseHash (s : String) : Except String Hash256 := do
  let some h := Hash256.ofDisplayBytes? (← parseHex s).toList | throw "expected 32-byte hash"
  return h

/-- Whether `BlockHeader.read mode bs` returns exactly `h` and `rest`. -/
def readsAs (mode : TxReadMode) (bs : List UInt8) (h : BlockHeader) (rest : List UInt8) : Bool :=
  match BlockHeader.read mode bs with
  | .ok (h', rest') => h' == h && rest' == rest
  | .error _ => false

/-- Whether `BlockHeader.read mode bs` fails with `e`. -/
def readFails (mode : TxReadMode) (bs : List UInt8) (e : Transaction.WitnessReadError) : Bool :=
  match BlockHeader.read mode bs with
  | .ok _ => false
  | .error e' => e' == e

/-- Whether `BlockHeader.read mode bs` fails. -/
def readRejects (mode : TxReadMode) (bs : List UInt8) : Bool :=
  match BlockHeader.read mode bs with
  | .ok _ => false
  | .error _ => true

/-- Check pure-header decoding, encoding, hash bytes, all truncated prefixes and an arbitrary suffix. -/
def checkHeader (label : String) (raw : List UInt8) (expected : Hash256) : IO Nat := do
  let some (h, rest) := Codec.decode (α := PureBlockHeader) raw
    | return ← require s!"{label}: decode" false
  let mut failures ← require s!"{label}: exact encoding" (rest.isEmpty && Codec.encode h == raw)
  failures := failures + (← require s!"{label}: 80 bytes" (raw.length == 80))
  failures := failures + (← require s!"{label}: hash" (h.getHash == expected))
  failures := failures + (← require s!"{label}: suffix"
    (Codec.decode (raw ++ [0x42, 0xff]) == some (h, [0x42, 0xff])))
  for n in [:80] do
    failures := failures + (← require s!"{label}: truncated at {n}"
      ((Codec.decode (α := PureBlockHeader) (raw.take n)).isNone))
  if !h.isAuxpow then
    for mode in [TxReadMode.allowWitness, .base] do
      failures := failures + (← require s!"{label}: full header without payload, {repr mode}"
        (readsAs mode (raw ++ [0x42, 0xff]) ⟨h, none⟩ [0x42, 0xff]))
  return failures

/-- Check all 312 recorded mainnet headers against recorded links and the independent final digest. -/
def checkHeaders : IO Nat := do
  let text ← IO.FS.readFile "tests/work/mainnet-headers/headers.txt"
  let records ← match KnownAnswers.Work.MainnetHeaders.parseHeaders text with
    | .ok r => pure r
    | .error e => throw (IO.userError e)
  let last ← match parseHash (← IO.FS.readFile "tests/block/last-header-hash.txt").trimAscii.toString with
    | .ok h => pure h
    | .error e => throw (IO.userError e)
  let lines := (text.splitOn "\n").filter (!·.isEmpty)
  let mut failures := 0
  for i in [:records.size] do
    let some record := records[i]? | throw (IO.userError "missing header")
    let expected := match records[i+1]? with
      | some next => next.prev
      | none => last
    let some line := lines[i]? | throw (IO.userError s!"missing raw header at index {i}")
    let some hex := (line.splitOn " ")[1]? | throw (IO.userError "bad header line")
    let raw ← match parseHex hex with
      | .ok b => pure b.toList
      | .error e => throw (IO.userError e)
    failures := failures + (← checkHeader s!"height {record.height}" raw expected)
  IO.println s!"pure headers: {records.size} records, 24960 truncated prefixes; {failures} failures"
  return failures

/-- Check real transaction lists against Merkle roots in the fetched raw headers. -/
def checkMainnet : IO Nat := do
  let rows ← match (← jsonFile "tests/block/mainnet.json").getArr? with
    | .ok rows => pure rows
    | .error e => throw (IO.userError e)
  let mut failures ← require "three mainnet block fixtures" (rows.size == 3)
  for row in rows do
    let parsed : Except String (Nat × List UInt8 × Hash256 × List Transaction.Transaction × List Hash256) := do
      let height ← (← row.getObjVal? "height").getNat?
      let raw := (← parseHex (← row.getObjValAs? String "header")).toList
      let expected ← parseHash (← row.getObjValAs? String "blockHash")
      let txs ← (← row.getObjVal? "transactions").getArr?
      let ids ← (← row.getObjVal? "txids").getArr?
      let transactions ← txs.toList.mapM fun j => do
        let bytes := (← parseHex (← j.getStr?)).toList
        match Transaction.Transaction.decodeBaseComplete bytes with
        | .ok tx => pure tx
        | .error _ => throw "transaction decode failed"
      let hashes ← ids.toList.mapM fun j => do parseHash (← j.getStr?)
      return (height, raw, expected, transactions, hashes)
    let (height, raw, expected, txs, ids) ← match parsed with
      | .ok p => pure p
      | .error e => throw (IO.userError e)
    failures := failures + (← checkHeader s!"block {height}" raw expected)
    let some (h, _) := Codec.decode (α := PureBlockHeader) raw
      | throw (IO.userError "pure header decode failed")
    failures := failures + (← require s!"block {height}: transaction IDs" (txs.map (·.txid) == ids))
    failures := failures + (← require s!"block {height}: Merkle root"
      (blockMerkleRoot txs == (⟨h.hashMerkleRoot, false⟩ : MerkleResult)))
  return failures

/-- Check independently computed roots and mutation flags for deterministic Core transaction lists. -/
def checkMerkleVectors : IO Nat := do
  let rows ← match (← jsonFile "tests/block/merkle.json").getArr? with
    | .ok rows => pure rows
    | .error e => throw (IO.userError e)
  let mut failures ← require "34 deterministic Merkle vectors" (rows.size == 34)
  for row in rows do
    let parsed : Except String (Nat × Nat × List Hash256 × MerkleResult) := do
      let count ← (← row.getObjVal? "count").getNat?
      let mutation ← (← row.getObjVal? "mutation").getNat?
      let leaves ← (← (← row.getObjVal? "leaves").getArr?).toList.mapM fun j => do
        parseHash (← j.getStr?)
      let root ← parseHash (← row.getObjValAs? String "root")
      let mutated ← row.getObjValAs? Bool "mutated"
      return (count, mutation, leaves, ⟨root, mutated⟩)
    let (count, mutation, leaves, expected) ← match parsed with
      | .ok p => pure p
      | .error e => throw (IO.userError e)
    failures := failures + (← require s!"Merkle size {count}, mutation {mutation}"
      (computeMerkleRoot leaves == expected))
    let base : List Transaction.Transaction := (List.range count).map fun j =>
      ⟨1, ⟨[], by decide⟩, ⟨[], by decide⟩, j.toUInt32⟩
    let baseHashes := base.map (·.txid)
    let baseRoot := (computeMerkleRoot baseHashes).root
    failures := failures + (← require s!"Merkle size {count}: root unchanged"
      (expected.root == baseRoot))
    failures := failures + (← require s!"Merkle size {count}: mutation flag"
      (expected.mutated == (mutation != 0)))
    let mut rebuilt := baseHashes
    for _ in [:mutation] do
      let mut n := rebuilt.length
      let mut duplicate := 1
      while n > 0 && n % 2 == 0 do
        duplicate := duplicate * 2
        n := n / 2
      if duplicate >= rebuilt.length then
        throw (IO.userError s!"Merkle size {count}: duplication would add a whole tree level")
      rebuilt := rebuilt ++ rebuilt.drop (rebuilt.length - duplicate)
    failures := failures + (← require s!"Merkle size {count}, mutation {mutation}: reconstructed leaves"
      (rebuilt == leaves))
  return failures

/-- One record of `tests/block/merkle-branch.json`: the leaves, the root, the depth and the branch of each position. -/
structure BranchRecord where
  leaves : List Hash256
  root : Hash256
  depth : Nat
  branches : List (List Hash256)

/-- Parse one record of `tests/block/merkle-branch.json`. -/
def parseBranchRecord (j : Lean.Json) : Except String BranchRecord := do
  let hashes (v : Lean.Json) : Except String (List Hash256) := do
    (← v.getArr?).toList.mapM fun e => do parseHash (← e.getStr?)
  let leaves ← hashes (← j.getObjVal? "leaves")
  let count ← (← j.getObjVal? "count").getNat?
  if count != leaves.length then throw "count differs from the number of leaves"
  return {
    leaves, root := ← parseHash (← j.getObjValAs? String "root"),
    depth := ← (← j.getObjVal? "depth").getNat?,
    branches := ← (← (← j.getObjVal? "branches").getArr?).toList.mapM hashes }

/--
Check one record: for each position, `merkleBranch` gives the recorded branch, and the fold gives the recorded root.
The recorded branch has the recorded depth.
An index with a set bit above the branch gives the same root, because the fold ignores it.
-/
def checkBranchRecord (label : String) (r : BranchRecord) : IO Nat := do
  let mut failures ← require s!"{label}: one branch for each leaf" (r.branches.length == r.leaves.length)
  failures := failures + (← require s!"{label}: depth is the least d with count ≤ 2^d"
    (r.leaves.length ≤ 2 ^ r.depth && (r.depth == 0 || 2 ^ (r.depth - 1) < r.leaves.length)))
  for (expected, p) in r.branches.zipIdx do
    let some leaf := r.leaves[p]? | throw (IO.userError s!"{label}: missing leaf {p}")
    let position := p.toUInt32
    failures := failures + (← require s!"{label}, position {p}: branch"
      (merkleBranch r.leaves position == expected))
    failures := failures + (← require s!"{label}, position {p}: length" (expected.length == r.depth))
    failures := failures + (← require s!"{label}, position {p}: fold"
      (merkleRootFromBranch leaf expected position == r.root))
    failures := failures + (← require s!"{label}, position {p}: fold with a higher index bit"
      (merkleRootFromBranch leaf expected (position + (1 : UInt32) <<< r.depth.toUInt32) == r.root))
  failures := failures + (← require s!"{label}: a position outside the list gives the empty branch"
    (merkleBranch r.leaves r.leaves.length.toUInt32 == []))
  return failures

/--
Check the branches that `tests/block/derive_merkle_branches.py` computed with hashlib by the full-tree method.
The records are the unmutated lists of `merkle.json` of sizes 1 to 16, and the mainnet block at height 145,000.
-/
def checkMerkleBranches : IO Nat := do
  let json ← jsonFile "tests/block/merkle-branch.json"
  let parsed : Except String (List BranchRecord × BranchRecord) := do
    let rows ← (← (← json.getObjVal? "deterministic").getArr?).toList.mapM parseBranchRecord
    return (rows, ← parseBranchRecord (← json.getObjVal? "mainnet"))
  let (rows, mainnet) ← match parsed with
    | .ok p => pure p
    | .error e => throw (IO.userError e)
  let mut failures ← require "Merkle branches: sizes 1 to 16"
    (rows.map (·.leaves.length) == (List.range 16).map (· + 1))
  for r in rows do
    failures := failures + (← checkBranchRecord s!"Merkle branch, size {r.leaves.length}" r)
  -- The copy position of section 5.3 of design record 0015: the last of three leaves at index 3.
  for r in rows do
    if let [_, _, c] := r.leaves then
      if let some branch := r.branches[2]? then
        failures := failures + (← require "Merkle branch, size 3: index 3 also gives the root"
          (merkleRootFromBranch c branch 3 == r.root))
  failures := failures + (← require "Merkle branches: mainnet block 145000 has 85 transactions"
    (mainnet.leaves.length == 85))
  failures := failures + (← checkBranchRecord "Merkle branch, mainnet 145000" mainnet)
  let positions := rows.foldl (· + ·.leaves.length) mainnet.leaves.length
  IO.println s!"Merkle branches: {rows.length + 1} lists, {positions} positions; {failures} failures"
  return failures

/-- One recorded AuxPoW payload: the fields that the independent importer parsed and checked against Blockchair's decoded JSON. -/
structure PayloadRecord where
  txHex : List UInt8
  txid : Hash256
  hashBlock : List UInt8
  merkleBranch : List (List UInt8)
  index : Int
  chainMerkleBranch : List (List UInt8)
  chainIndex : Int
  parentBlock : List UInt8

/-- Parse the `payload` object of an AuxPoW header record. -/
def parsePayload (j : Lean.Json) : Except String PayloadRecord := do
  let hexField (k : String) : Except String (List UInt8) := do
    return (← parseHex (← j.getObjValAs? String k)).toList
  let hexList (k : String) : Except String (List (List UInt8)) := do
    (← (← j.getObjVal? k).getArr?).toList.mapM fun e => do return (← parseHex (← e.getStr?)).toList
  return {
    txHex := ← hexField "txHex", txid := ← parseHash (← j.getObjValAs? String "txid"),
    hashBlock := ← hexField "hashBlock", merkleBranch := ← hexList "merkleBranch",
    index := ← (← j.getObjVal? "index").getInt?, chainMerkleBranch := ← hexList "chainMerkleBranch",
    chainIndex := ← (← j.getObjVal? "chainIndex").getInt?, parentBlock := ← hexField "parentBlock" }

/--
Check the full mainnet headers of `tests/block/auxpow-headers.json` in both read modes.
Each record is a whole raw block. The test checks the consumed length, the remainder and the payload fields.
It also checks the re-encoding, the checkpoint hash, every proper prefix and the transaction list in the remainder.
-/
def checkAuxPowHeaders : IO Nat := do
  let rows ← match (← jsonFile "tests/block/auxpow-headers.json").getArr? with
    | .ok rows => pure rows
    | .error e => throw (IO.userError e)
  let mut failures ← require "six AuxPoW header fixtures" (rows.size == 6)
  let mut prefixes := 0
  for row in rows do
    let parsed : Except String (Nat × Hash256 × Bool × Nat × Nat × List UInt8 × PayloadRecord) := do
      let height ← (← row.getObjVal? "height").getNat?
      let hash ← parseHash (← row.getObjValAs? String "blockHash")
      let flag ← row.getObjValAs? Bool "auxpowFlag"
      let len ← (← row.getObjVal? "headerLength").getNat?
      let txCount ← (← row.getObjVal? "txCount").getNat?
      let block := (← parseHex (← row.getObjValAs? String "block")).toList
      let payload ← parsePayload (← row.getObjVal? "payload")
      return (height, hash, flag, len, txCount, block, payload)
    let (height, hash, flag, len, txCount, block, p) ← match parsed with
      | .ok r => pure r
      | .error e => throw (IO.userError e)
    let label := s!"AuxPoW header {height}"
    let header := block.take len
    let remainder := block.drop len
    for mode in [TxReadMode.allowWitness, .base] do
      let ml := s!"{label}, {repr mode}"
      match BlockHeader.read mode block with
      | .error _ => failures := failures + (← require s!"{ml}: read" false)
      | .ok (h, rest) =>
        failures := failures + (← require s!"{ml}: remainder" (rest == remainder))
        failures := failures + (← require s!"{ml}: checkpoint hash" (h.pure.getHash == hash))
        failures := failures + (← require s!"{ml}: flag" (h.pure.isAuxpow == flag))
        failures := failures + (← require s!"{ml}: re-encoding" (BlockHeader.encode mode h == header))
        failures := failures + (← require s!"{ml}: complete read"
          (match BlockHeader.decodeComplete mode header with
           | .ok h' => h' == h
           | .error _ => false))
        match h.auxpow with
        | none => failures := failures + (← require s!"{ml}: payload" false)
        | some a =>
          failures := failures + (← require s!"{ml}: transaction bytes"
            (encodeTx .allowWitness a.tx == p.txHex))
          failures := failures + (← require s!"{ml}: no witness data" (!a.tx.hasWitness))
          failures := failures + (← require s!"{ml}: transaction ID" (a.tx.tx.txid == p.txid))
          failures := failures + (← require s!"{ml}: hashBlock" (a.hashBlock.val == p.hashBlock))
          failures := failures + (← require s!"{ml}: coinbase branch"
            (a.merkleBranch.val.map (·.val) == p.merkleBranch))
          failures := failures + (← require s!"{ml}: nIndex" (a.signedIndex.toInt == p.index))
          failures := failures + (← require s!"{ml}: chain branch"
            (a.chainMerkleBranch.val.map (·.val) == p.chainMerkleBranch))
          failures := failures + (← require s!"{ml}: nChainIndex" (a.signedChainIndex.toInt == p.chainIndex))
          failures := failures + (← require s!"{ml}: parent header" (Codec.encode a.parentBlock == p.parentBlock))
        match CountedList.decodeBounded Transaction.Transaction.readBase rest with
        | .ok (txs, []) =>
          failures := failures + (← require s!"{ml}: transaction count" (txs.val.length == txCount))
          failures := failures + (← require s!"{ml}: Merkle root"
            (blockMerkleRoot txs.val == (⟨h.pure.hashMerkleRoot, false⟩ : MerkleResult)))
        | _ => failures := failures + (← require s!"{ml}: transaction list" false)
      for k in [:len] do
        failures := failures + (← require s!"{ml}: truncated at {k}" (readRejects mode (header.take k)))
      prefixes := prefixes + len
  IO.println s!"AuxPoW headers: {rows.size} records, {prefixes} truncated prefixes across both modes"
  return failures

/-- A pure header with only the AuxPoW flag set: version `0x00000100`, every other field zero. -/
def flaggedPure : List UInt8 := [0x00, 0x01, 0x00, 0x00] ++ List.replicate 76 0

/-- A coinbase-shaped transaction in base form: one input with a zero outpoint, an empty script, sequence `0xffffffff`, no outputs. -/
def oneInputTx : List UInt8 :=
  [0x01, 0, 0, 0] ++ [0x01] ++ List.replicate 36 0 ++ [0x00, 0xff, 0xff, 0xff, 0xff] ++ [0x00] ++ [0, 0, 0, 0]

/-- The same transaction in the extended form, flags `01`, with one empty witness stack. -/
def oneInputTxExtended : List UInt8 :=
  [0x01, 0, 0, 0] ++ [0x00, 0x01] ++ [0x01] ++ List.replicate 36 0 ++ [0x00, 0xff, 0xff, 0xff, 0xff] ++
    [0x00] ++ [0x00] ++ [0, 0, 0, 0]

/-- The payload fields after the transaction, all zero, with empty branches. -/
def zeroTail : List UInt8 :=
  List.replicate 32 0 ++ [0x00] ++ [0, 0, 0, 0] ++ [0x00] ++ [0, 0, 0, 0] ++ List.replicate 80 0

/--
Hand-written full headers, from Core's format (D41, D54, D4): the read mode of the embedded transaction, errors and truncation.
The bytes are written here from the format, not produced by the encoder under test.
-/
def checkAuxPowCases : IO Nat := do
  let base := flaggedPure ++ oneInputTx ++ zeroTail
  let ext := flaggedPure ++ oneInputTxExtended ++ zeroTail
  let mut failures := 0
  -- Both encodings read as one header in the witness-allowed mode, with nothing left over.
  match BlockHeader.read .allowWitness base, BlockHeader.read .allowWitness ext with
  | .ok (h1, []), .ok (h2, []) =>
    failures := failures + (← require "empty stacks: same header" (h1 == h2))
    failures := failures + (← require "empty stacks: writer emits base form"
      (BlockHeader.encode .allowWitness h2 == base))
  | _, _ => failures := failures + (← require "empty stacks: both encodings read" false)
  -- Base mode reads the extended form as a different transaction and leaves 35 bytes.
  failures := failures + (← require "empty stacks: base mode"
    (match BlockHeader.read .base ext with
     | .ok (h, rest) => rest.length == 35 &&
        h.auxpow.map (fun (a : AuxPow) => (a.tx.tx.inputs.val.length, a.tx.tx.outputs.val.length)) == some (0, 1)
     | .error _ => false))
  failures := failures + (← require "base form: base mode" (readsAs .base base
    (match BlockHeader.read .allowWitness base with | .ok (h, _) => h | .error _ => ⟨⟨0, Hash256.zero, Hash256.zero, 0, 0, 0⟩, none⟩) []))
  -- A flag set with only the pure header: the payload read is truncated.
  for mode in [TxReadMode.allowWitness, .base] do
    failures := failures + (← require s!"flag set, no payload, {repr mode}"
      (readFails mode flaggedPure (.read .truncated)))
  -- Flags 02 in the embedded transaction.
  let flags2 := flaggedPure ++ ([0x01, 0, 0, 0, 0x00, 0x02] ++ [0x01] ++ List.replicate 36 0 ++
    [0x00, 0xff, 0xff, 0xff, 0xff] ++ [0x00] ++ [0, 0, 0, 0]) ++ zeroTail
  failures := failures + (← require "flags 02" (readFails .allowWitness flags2 .unknownOptionalData))
  -- A coinbase branch count of MAX_SIZE + 1 (0x02000001), before any hash.
  let tooLarge := flaggedPure ++ oneInputTx ++ List.replicate 32 0 ++ [0xfe, 0x01, 0x00, 0x00, 0x02]
  for mode in [TxReadMode.allowWitness, .base] do
    failures := failures + (← require s!"branch count above MAX_SIZE, {repr mode}"
      (readFails mode tooLarge (.read .tooLarge)))
  -- Every proper prefix of the hand-written headers.
  for (label, bytes, mode) in [("base form", base, TxReadMode.allowWitness), ("base form", base, .base),
      ("extended form", ext, .allowWitness)] do
    for k in [:bytes.length] do
      failures := failures + (← require s!"{label}, {repr mode}: truncated at {k}"
        (readRejects mode (bytes.take k)))
  IO.println s!"AuxPoW hand-written cases: {failures} failures"
  return failures

/-- Check genesis commitments, the AuxPoW bit predicate, and all block fixtures. -/
def check : IO Nat := do
  let mut failures ← checkHeaders
  failures := failures + (← checkMainnet)
  failures := failures + (← checkMerkleVectors)
  failures := failures + (← checkMerkleBranches)
  failures := failures + (← checkAuxPowHeaders)
  failures := failures + (← checkAuxPowCases)
  let parsed : Except String (PureBlockHeader × Transaction.Transaction × Hash256) := do
    let raw := (← parseHex KnownAnswers.Codec.headerHex).toList
    let some (h, []) := Codec.decode (α := PureBlockHeader) raw | throw "genesis header"
    let tx ← match Transaction.Transaction.decodeBaseComplete (← KnownAnswers.Genesis.coinbase).toList with
      | .ok tx => pure tx
      | .error _ => throw "genesis transaction"
    return (h, tx, ← parseHash "1a91e3dace36e2be3bf030a65679fe821aa1d6ef92e7c9902eb318182c355691")
  let (h, tx, expected) ← match parsed with
    | .ok p => pure p
    | .error e => throw (IO.userError e)
  failures := failures + (← require "genesis header hash" (h.getHash == expected))
  failures := failures + (← require "genesis block Merkle root"
    (blockMerkleRoot [tx] == (⟨h.hashMerkleRoot, false⟩ : MerkleResult)))
  for version in ([0, 1, 255, 256, 257, 511, 512, 0x80000100, 0xffffffff] : List UInt32) do
    failures := failures + (← require s!"AuxPoW flag {version}"
      (({h with nVersion := version}).isAuxpow == (version.toNat / 256 % 2 == 1)))
  failures := failures + (← require "signed version high bit"
    (({h with nVersion := 0x80000100}).signedVersion.toInt == -2147483392))
  failures := failures + (← require "signed version minus one"
    (({h with nVersion := 0xffffffff}).signedVersion.toInt == -1))
  IO.println s!"block known answers: {failures} failures"
  return failures
/--
A transaction of 64 bytes at an inner node of a Merkle tree (CVE-2017-12842), on made transactions.

`a` is a coinbase and `b` is a transaction with one input and one output. Neither is from a chain.
A search chose them so that the 64 bytes `txid(a) ++ txid(b)` are the base serialization of a transaction `t`.
The search ran over the 4 bytes of the `scriptSig` of `a` and over the lock time of `b`.
`t` has one input with an empty `scriptSig`, and one output with a script of 4 bytes.

The expected values are independent of DogeLib: `txid(a)`, `txid(b)` and the root come from Python's `hashlib`, as `sha256(sha256(bytes))` of the bytes below.
The root is the digest of the 64 bytes of `t`, in the order that SHA-256 writes it.

The check shows that `[a, b]` and `[t]` have one Merkle root with both mutation flags clear, and that `checkTransaction` accepts all three transactions.
`a` is a coinbase and `t` is not, which is the hypothesis of `transactions_eq_of_merkleRoot_eq` that this pair does not have.

The two trees have six different inputs.
They are the serializations of `a` and `b`, and the 64 bytes of each two of the IDs of `a` and `b`.
The serialization of `t` is one of the six.
The check shows that their six digests differ, so the pair has no `MerkleCollision`.
`hashlib` gives the same result.
So the conclusion of `transactions_eq_of_merkleRoot_eq` fails for this pair, and the theorem needs its coinbase hypothesis.
-/
def checkMerkleInnerTransaction : IO Nat := do
  let parsed : Except String (List UInt8 × List UInt8 × List UInt8 × List UInt8 × List UInt8) := do
    let a ← parseHex "01000000010000000000000000000000000000000000000000000000000000000000000000ffffffff043b000000ffffffff010000000000000000015100000000"
    let b ← parseHex "010000000111111111111111111111111111111111111111111111111111111111111111110000000000ffffffff01000000000000000001511c454508"
    let ida ← parseHex "9b8e849701bffec5d09b50502cf0bebda5647719b835f6708c26dd53a0a57c24"
    let idb ← parseHex "50b0f5b04a9c4a149100ac8860ae01adafc095bed4640804c05cb887add36899"
    let root ← parseHex "936897d9c3d11b40a608ec4132fbe238034e1334ee4efa3a2005d4d79588e40b"
    return (a.toList, b.toList, ida.toList, idb.toList, root.toList)
  let (rawA, rawB, idA, idB, root) ← match parsed with
    | .ok p => pure p
    | .error e => throw (IO.userError e)
  let decode (label : String) (raw : List UInt8) : IO Transaction.Transaction :=
    match Transaction.Transaction.decodeBaseComplete raw with
    | .ok tx => pure tx
    | .error _ => throw (IO.userError s!"inner transaction: {label} does not decode")
  let a ← decode "a" rawA
  let b ← decode "b" rawB
  let t ← decode "t" (idA ++ idB)
  let mut failures ← require "inner transaction: ID of a" (a.txid.val == idA)
  failures := failures + (← require "inner transaction: ID of b" (b.txid.val == idB))
  failures := failures + (← require "inner transaction: t has 64 bytes"
    (Codec.encode t == idA ++ idB && (Codec.encode t).length == 64))
  failures := failures + (← require "inner transaction: ID of t is the root" (t.txid.val == root))
  failures := failures + (← require "inner transaction: root of [a, b]"
    ((blockMerkleRoot [a, b]).root.val == root && !(blockMerkleRoot [a, b]).mutated))
  failures := failures + (← require "inner transaction: root of [t]"
    ((blockMerkleRoot [t]).root.val == root && !(blockMerkleRoot [t]).mutated))
  failures := failures + (← require "inner transaction: a is a coinbase, t is not"
    (a.isCoinBase && !t.isCoinBase && !b.isCoinBase))
  let inputs := [rawA, rawB, idA ++ idA, idA ++ idB, idB ++ idA, idB ++ idB]
  let digests := inputs.map (fun p => (Cryptography.Hash.Sha256d.hash p.toByteArray).toList)
  failures := failures + (← require "inner transaction: six inputs, six digests"
    (inputs.eraseDups.length == 6 && digests.eraseDups.length == 6))
  for (label, tx) in [("a", a), ("b", b), ("t", t)] do
    failures := failures + (← require s!"inner transaction: checkTransaction accepts {label}"
      (match Transaction.checkTransaction tx true with | .ok () => true | .error _ => false))
  IO.println s!"Merkle inner transaction: {failures} failures"
  return failures
/--
The two alternatives of `branch_sound` for a branch of another depth (design record 0015, section 5.4), on made transactions.
No transaction is from a chain.

*Statement 3, a branch that is shorter than the depth.*
The transactions `a`, `b` and `t` are those of `checkMerkleInnerTransaction`: the 64 bytes of `t` are `txid(a) ++ txid(b)`.
The fold of `txid(t)` along the empty branch gives the root of `[a, b]`, a list of depth 1 that does not hold `t`.

*Statement 4, a branch that is longer than the depth.*
`tests/block/make_branch_step_transactions.py` made `t4`, the hash `b4` and `u`, and its docstring states the method and the inputs.
The 64 bytes of `u` are `txid(t4) ++ b4`, the two hashes of one step of a fold.
The fold of `txid(t4)` along the branch `[b4]` with index 0 gives the root of `[u]`.
That list has depth 0, and it does not hold `t4`.

The expected IDs and roots are independent of DogeLib: Python's `hashlib` gives each as `sha256(sha256(bytes))` of the bytes below.
The check also shows that `checkTransaction` accepts `t4` and `u`.
The tree over `[u]` and the fold have two different inputs, the bytes of `t4` and of `u`, and their two digests differ.
-/
def checkMerkleBranchAlternatives : IO Nat := do
  let parsed : Except String (List (List UInt8)) :=
    [ "01000000010000000000000000000000000000000000000000000000000000000000000000ffffffff043b000000ffffffff010000000000000000015100000000",
      "010000000111111111111111111111111111111111111111111111111111111111111111110000000000ffffffff01000000000000000001511c454508",
      "9b8e849701bffec5d09b50502cf0bebda5647719b835f6708c26dd53a0a57c24",
      "50b0f5b04a9c4a149100ac8860ae01adafc095bed4640804c05cb887add36899",
      "936897d9c3d11b40a608ec4132fbe238034e1334ee4efa3a2005d4d79588e40b",
      "01000000012222222222222222222222222222222222222222222222222222222222222222000000000151ffffffff01000000000000000001512a000000",
      "730d6d4e010f4cdb2cc6d388c55f4229aa8e76858d875f2686c26f934b65e8db",
      "33333333330000000000ffffffff010000000000000000045151515100000000",
      "f46e08cf03e327ed43b75baa461e55fa00a8af8b9f2d3b9d27d250ccbc5c2286"
    ].mapM fun h => do return (← parseHex h).toList
  let values ← match parsed with
    | .ok p => pure p
    | .error e => throw (IO.userError e)
  let [rawA, rawB, idA, idB, root3, rawT4, idT4, rawB4, root4] := values
    | throw (IO.userError "branch alternatives: nine values")
  let decode (label : String) (raw : List UInt8) : IO Transaction.Transaction :=
    match Transaction.Transaction.decodeBaseComplete raw with
    | .ok tx => pure tx
    | .error _ => throw (IO.userError s!"branch alternatives: {label} does not decode")
  let a ← decode "a" rawA
  let b ← decode "b" rawB
  let t ← decode "t" (idA ++ idB)
  let t4 ← decode "t4" rawT4
  let u ← decode "u" (idT4 ++ rawB4)
  let some b4 := Hash256.ofDisplayBytes? rawB4.reverse
    | throw (IO.userError "branch alternatives: b4 is not 32 bytes")
  -- Statement 3.
  let mut failures ← require "branch alternatives: root of [a, b]"
    ((blockMerkleRoot [a, b]).root.val == root3)
  failures := failures + (← require "branch alternatives: the empty branch of t gives the root of [a, b]"
    ((merkleRootFromBranch t.txid [] 0).val == root3))
  failures := failures + (← require "branch alternatives: t has 64 bytes and is not in [a, b]"
    ((Codec.encode t).length == 64 && t != a && t != b))
  -- Statement 4.
  failures := failures + (← require "branch alternatives: ID of t4" (t4.txid.val == idT4))
  failures := failures + (← require "branch alternatives: b4 keeps its bytes" (b4.val == rawB4))
  failures := failures + (← require "branch alternatives: u has the 64 bytes of the step"
    (Codec.encode u == t4.txid.val ++ b4.val && (Codec.encode u).length == 64))
  failures := failures + (← require "branch alternatives: ID of u is the root of [u]"
    (u.txid.val == root4 && (blockMerkleRoot [u]).root.val == root4 &&
      !(blockMerkleRoot [u]).mutated))
  failures := failures + (← require "branch alternatives: the branch [b4] of t4 gives the root of [u]"
    ((merkleRootFromBranch t4.txid [b4] 0).val == root4))
  failures := failures + (← require "branch alternatives: t4 is not u, and neither is a coinbase"
    (t4 != u && !t4.isCoinBase && !u.isCoinBase))
  let inputs := [rawT4, idT4 ++ rawB4]
  let digests := inputs.map (fun p => (Cryptography.Hash.Sha256d.hash p.toByteArray).toList)
  failures := failures + (← require "branch alternatives: two inputs, two digests"
    (inputs.eraseDups.length == 2 && digests.eraseDups.length == 2))
  for (label, tx) in [("t4", t4), ("u", u)] do
    failures := failures + (← require s!"branch alternatives: checkTransaction accepts {label}"
      (match Transaction.checkTransaction tx true with | .ok () => true | .error _ => false))
  IO.println s!"Merkle branch alternatives: {failures} failures"
  return failures
/-- The bytes of the block at `height` in a `dogelib-blocks/1` file: records of a 4-byte height, a 4-byte length and the block. -/
partial def blockRecord (bs : List UInt8) (height : Nat) : Option (List UInt8) :=
  match bs with
  | h0 :: h1 :: h2 :: h3 :: l0 :: l1 :: l2 :: l3 :: rest =>
    let le (a b c d : UInt8) : Nat := a.toNat + 256 * (b.toNat + 256 * (c.toNat + 256 * d.toNat))
    let length := le l0 l1 l2 l3
    if le h0 h1 h2 h3 == height then some (rest.take length) else blockRecord (rest.drop length) height
  | _ => none

/--
`MerkleCoinbasePattern` is false on real blocks (design record 0015, stage 6).

The check reads committed mainnet blocks of `tests/block/mainnet-blocks/rule-changes`, whose README records the provenance.
`merkleCoinbasePatternCheck` computes the digest of each input of the tree over the transactions of a block.
It is `true` exactly when `MerkleCoinbasePattern` holds (`merkleCoinbasePatternCheck_iff`).
So the result `false` shows, through the compiled code (B1), that the alternative is false on that nonempty list.

The expected numbers of transactions are those of the manifest.
The expected numbers of digests come from the level sizes by hand.
Five transactions have the levels 5, 3 and 2 below the root, so 5 + 25 + 9 + 4 = 43 digests.
85 transactions have the levels 85, 43, 22, 11, 6, 3 and 2, so 85 + 7225 + 1849 + 484 + 121 + 36 + 9 + 4 = 9813 digests.
-/
def checkMerkleCoinbasePattern : IO Nat := do
  let data ← IO.FS.readBinFile "tests/block/mainnet-blocks/rule-changes/blocks.bin"
  let bytes := data.toList
  let mut failures := 0
  for (height, count, digests) in [(1034383, 5, 43), (145000, 85, 9813)] do
    let some raw := blockRecord bytes height
      | throw (IO.userError s!"coinbase pattern: no block at height {height}")
    let block ← match Block.read .allowWitness raw with
      | .ok (b, []) => pure b
      | _ => throw (IO.userError s!"coinbase pattern: block {height} does not decode")
    let txs := block.transactions
    failures := failures + (← require s!"coinbase pattern, block {height}: {count} transactions"
      (txs.length == count))
    failures := failures + (← require s!"coinbase pattern, block {height}: the root is the root of the header"
      ((blockMerkleRoot txs).root == block.header.pure.hashMerkleRoot))
    failures := failures + (← require s!"coinbase pattern, block {height}: the first transaction is a coinbase"
      ((txs.head?.map (·.isCoinBase)) == some true))
    failures := failures + (← require s!"coinbase pattern, block {height}: {digests} input digests"
      ((merkleInputDigests txs).length == digests))
    failures := failures + (← require s!"coinbase pattern, block {height}: MerkleCoinbasePattern is false"
      (!merkleCoinbasePatternCheck txs))
  IO.println s!"Merkle coinbase pattern: 2 blocks, {failures} failures"
  return failures
end KnownAnswers.Block

/-- Named checks for Block known answers, in alphabetical order. -/
def KnownAnswers.Block.checks : List (String × IO Nat) := [
  ("blocks", KnownAnswers.Block.check),
  ("merkleBranchAlternatives", KnownAnswers.Block.checkMerkleBranchAlternatives),
  ("merkleCoinbasePattern", KnownAnswers.Block.checkMerkleCoinbasePattern),
  ("merkleInnerTransaction", KnownAnswers.Block.checkMerkleInnerTransaction)
]
