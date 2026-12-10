module

public import LightClient

/-!
# The light-client example through the compiled code

The program evaluates the hypotheses of the three theorems of `LightClient` on the data of the example.
The kernel does not evaluate them, because a header check runs scrypt and the fold runs double SHA-256.

The expected hashes and work sums are in `LightClient.Data`.
`scripts/txoutproof_branch.py` computes them from committed fixtures with `hashlib` and Python integers, without DogeLib code.

The program checks, in this order:

1. The data decode: 11 supplied headers, 27 headers of the path, three branch hashes and one transaction.
2. The anchor has the hash `Data.anchorHash`, the trusted fact of the example.
3. The conditions of `LinearSetting` that a client can test.
   The index is well formed, it lacks each hash of the path, and the hashes differ.
   The path links in order from the tip, the tip has no failure flag, and the failed list is empty.
4. `processNewBlockHeaders` accepts the path, with the hash of its last header.
5. Each header of the path has its expected hash, and its entry has its height.
   The chain work of the entry is `tipChainWork` plus the expected work, and the last sum is below 2^256.
6. The transaction has its expected ID, and its base serialization is not 64 bytes.
7. The index of the branch is below `2 ^ branch.length`.
8. The fold of the ID along the branch is the Merkle root of the header at position `Data.blockPosition`.

The checks are compiled checks of one input.
They are not a proof, and they do not run Dogecoin Core.
No check tests that the anchor is a block of the chain that a client trusts.
-/

namespace LightClientKnownAnswers

open LightClient DogeLib DogeLib.Block DogeLib.Transaction DogeLib.Serialization

/-- The two lowercase hexadecimal digits of a byte. -/
def hexByte (b : UInt8) : String :=
  let digit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)
  String.ofList [digit (b.toNat / 16), digit (b.toNat % 16)]

/-- The display-order hexadecimal digits of a hash. -/
def displayHex (h : Hash256) : String := String.join (h.displayBytes.map hexByte)

/-- Whether the headers link in order from `prev`, as `LinksFrom` states. -/
def linksFrom : Hash256 → List BlockHeader → Bool
  | _, [] => true
  | prev, header :: rest => header.pure.hashPrevBlock == prev && linksFrom header.pure.getHash rest

/-- The description of each failed check. -/
def failures : List String := Id.run do
  let mut out : List String := []
  let check (label : String) (ok : Bool) (out : List String) : List String :=
    if ok then out else out ++ [label]
  out := check "11 supplied headers decode" (suppliedHeaders.length == 11 && Data.suppliedHeaders.length == 11) out
  out := check "27 headers of the path decode" (examplePath.length == 27 && Data.pathHeaders.length == 27) out
  out := check "the path has AuxPoW payloads" (examplePath.all (·.auxpow.isSome)) out
  out := check "three branch hashes decode" (exampleBranch.length == 3 && Data.branch.length == 3) out
  out := check "the anchor has its hash"
    (suppliedHeaders.head?.map (displayHex ·.pure.getHash) == some Data.anchorHash) out
  let some tipHeader := suppliedHeaders.getLast? | return out ++ ["the index has a tip"]
  let tipHash := tipHeader.pure.getHash
  let some tip := exampleIndex.lookup tipHash | return out ++ ["the index holds the tip"]
  let hashes := examplePath.map (·.pure.getHash)
  out := check "the tip is ten above the anchor" (tip.height == Data.anchorHeight + 10) out
  out := check "the index is well formed" (checkWellFormed exampleCtx.network exampleIndex) out
  out := check "the index lacks each hash of the path" (hashes.all fun hash => (exampleIndex.lookup hash).isNone) out
  out := check "the hashes of the path differ" (hashes.eraseDups.length == hashes.length) out
  out := check "the path links from the tip" (linksFrom tipHash examplePath) out
  out := check "the tip has no failure flag" (!tip.isFailed) out
  out := check "the failed list is empty" exampleIndex.failedBlocks.isEmpty out
  out := check "the heights are in the budget" (tip.height + examplePath.length < 2147483647) out
  out := check "the path has its expected hashes" (hashes.map displayHex == Data.pathHashes) out
  let (after, result) := processNewBlockHeaders exampleCtx exampleIndex examplePath
  out := check s!"the path is accepted: {repr result}"
    (match result with
      | .ok (some last) => some (displayHex last) == Data.pathHashes.getLast?
      | _ => false) out
  out := check "27 expected work sums" (Data.pathWork.length == 27) out
  for (hash, i, work) in hashes.zip ((List.range 27).zip Data.pathWork) do
    out := check s!"the entry at position {i} has its height and chain work"
      ((after.lookup hash).any fun entry =>
        entry.height == tip.height + i + 1 && entry.chainWork.val == tipChainWork + work) out
  out := check "the work has no overflow" (Data.pathWork.getLast?.any fun work => tipChainWork + work < 2 ^ 256) out
  let some t := exampleTransaction? | return out ++ ["the transaction decodes"]
  out := check "the transaction has its ID" (displayHex t.txid == Data.txid) out
  out := check "the transaction is not 64 bytes" ((Codec.encode t : List UInt8).length != 64) out
  out := check "the index is below 2 ^ branch.length" (Data.branchIndex < 2 ^ exampleBranch.length) out
  let some header := examplePath[Data.blockPosition]? | return out ++ ["the path holds the header of the block"]
  out := check "the fold gives the Merkle root of the header"
    (merkleRootFromBranch t.txid exampleBranch exampleBranchIndex == header.pure.hashMerkleRoot) out
  return out

end LightClientKnownAnswers

open LightClientKnownAnswers in
/-- Run the checks, and return 0 only if each one passes. -/
public def main : IO UInt32 := do
  let failed := failures
  for f in failed do IO.eprintln s!"FAIL {f}"
  IO.println s!"light-client known answers: a path of 27 headers and one Merkle branch, {failed.length} failures"
  return if failed.isEmpty then 0 else 1
