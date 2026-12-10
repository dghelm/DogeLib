module

public import DogeLib.Block.AuxPow
public import DogeLib.Block.HeaderSequence
public import DogeLib.Block.MerkleBranch
public import DogeLib.Block.Proofs.HeaderPath
public import DogeLib.Block.Proofs.MerkleBranchSound
public import LightClient.Data

/-!
# A light client of mainnet headers

The example of design record 0015, stage 5.
A *light client* holds block headers and no blocks.
This file states what such a client can conclude from DogeLib about one mainnet transaction, and what stays an assumption.
It imports the specification and the `Proofs` library only, as `Consumer` does.

## The data

`LightClient.Data` holds the data, and `scripts/txoutproof_branch.py` writes that module from committed fixtures.

- The transaction `7e484c7941232fd4c15b2fa39a681e72762c0f7f5679b44513f3d07ad62f596c`, at position 2 of the mainnet block at height 1034383.
- Its Merkle branch of three hashes, with the index 2.
  The script derives the branch from the result of `gettxoutproof` of a Dogecoin Core node (`tests/block/mainnet-txoutproof`).
- The *anchor*: the header at height 1034352, with the hash `Data.anchorHash`.
  The index holds the anchor and the ten headers above it, and the entry at height 1034362 is the tip.
- The path: the 27 full headers at heights 1034363 to 1034389, each with its AuxPoW payload.
  The header of the block is at position 20 of the path.

## Three conclusions

Each theorem cites one theorem of DogeLib, with the hypotheses of that theorem.

- `examplePath_checked` cites `process_path_checked`: each header of the path passed the header checks.
- `exampleTransaction_member` cites `branch_sound_of_length_ne_64`: the transaction is in every transaction list with the Merkle root of the header, apart from two named alternatives.
- `examplePath_work` cites `process_chainWork_exact`: the chain work of a path entry is the chain work of the tip plus the work of the path.

The kernel does not evaluate the hashes of the example.
A header check runs scrypt, and the fold of the branch runs double SHA-256.
So the facts that need a hash stay hypotheses of the three theorems.
They are the setting `LinearSetting`, the success of `processNewBlockHeaders`, the fold of the branch and the no-overflow condition.
The executable `light-client-known-answers` evaluates each of them on the data through the compiled code.
A compiled check is evidence about one input, not a Lean proof.

## What stays an assumption

No theorem of this file says that the path is the chain that the client trusts.
DogeLib models no chain selection, so it cannot state that conclusion.
These facts stay assumptions of the client:

- The anchor is a block of the chain that the client trusts, at height 1034352.
  The anchor is the *trusted fact* of the example.
  Its source is the line of that height in `tests/block/mainnet-blocks/ranges/D/hashes.txt`.
  A replay of mainnet in Dogecoin Core's code gave the hashes of that file. It read every block from the genesis block, and it required each checkpoint of Core.
  No Core checkpoint has this height, and no theorem or check of the example establishes the fact.
- The chain work of the tip is right. The example supplies a made number, `tipChainWork`, because no header commits to the chain work.
- The path is part of the chain that nodes follow. Every path that passes the header checks satisfies the theorems, on any branch of the block tree.
- A block with the Merkle root of the header exists, and nodes accept it. `exampleTransaction_member` is conditional on a list with that root.

The theorems also say nothing about the scripts of the transaction, its amounts, or a later spend of its outputs.
-/

@[expose] public section

namespace LightClient

open DogeLib DogeLib.Block DogeLib.Transaction DogeLib.Work DogeLib.Serialization

/-! ## The data as values of DogeLib -/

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

/-- The full header of a hexadecimal string, read with `BlockHeader.decodeComplete` in the base mode, or `none`. -/
def headerOf (hex : String) : Option BlockHeader :=
  (parseHex hex).bind fun bytes => (BlockHeader.decodeComplete .base bytes).toOption

/-- The headers of the supplied entries, from the anchor at height `Data.anchorHeight` up to the tip. -/
def suppliedHeaders : List BlockHeader := Data.suppliedHeaders.filterMap headerOf

/-- The path: the full headers above the tip, in order. -/
def examplePath : List BlockHeader := Data.pathHeaders.filterMap headerOf

/--
The chain work that the example supplies for each entry of its index.
It is a made number, not the chain work of the mainnet block.
No header commits to the chain work, so a client gets it from the source of its anchor.
-/
def tipChainWork : Nat := 2 ^ 80 + 1034362

/--
The index of the client: one entry for each supplied header, under the hash of the header.
The first entry is the anchor, which has no predecessor.
Each other entry links to the header before it, one height above.
No entry has a failure flag, and the failed list is empty.
-/
def exampleIndex : HeaderIndex :=
  ⟨(suppliedHeaders.mapIdx fun i header =>
      (header.pure.getHash,
        (⟨header.pure, Data.anchorHeight + i, if i = 0 then none else some header.pure.hashPrevBlock,
          false, false, false, ArithUint256.ofNat tipChainWork⟩ : IndexEntry))).reverse, []⟩

/--
The context of the call.
The adjusted time is the latest time of a header of the path, in place of the clock of the client.
The checkpoint option is on, and the index holds no checkpoint entry.
-/
def exampleCtx : HeaderContext :=
  ⟨.mainnet, Int64.ofNat (examplePath.foldl (fun latest header => max latest header.pure.nTime.toNat) 0), true⟩

/-- The transaction, read with `Transaction.decodeBaseComplete`, or `none`. -/
def exampleTransaction? : Option Transaction :=
  (parseHex Data.transaction).bind fun bytes => (Transaction.decodeBaseComplete bytes).toOption

/-- The Merkle branch of the transaction, from the leaf up. -/
def exampleBranch : List Hash256 :=
  Data.branch.filterMap fun hex => (parseHex hex).bind Hash256.ofDisplayBytes?

/-- The index of the branch. -/
def exampleBranchIndex : UInt32 := Data.branchIndex.toUInt32

/-! ## Conclusion 1: the header checks passed -/

/--
The header checks of the path, from `process_path_checked`.

Let `tip` be the entry of `exampleIndex` under `tipHash`, in the setting `LinearSetting`.
The setting says that the index is well formed and that the path links in order from `tip`.
It says that the index lacks each hash of the path, that the hashes differ and that none is the genesis hash.
It also says that `tip` and its ancestors have no failure.
Let `processNewBlockHeaders` succeed on the path.

Then each header of the path passed `checkBlockHeader`, which includes the proof of work with the AuxPoW payload.
It passed `contextualCheckBlockHeader` on the earlier headers of the path, followed by the view of `tip`.
The result index holds its entry at the height `tip.height + i + 1`.

The theorem does not show that the anchor is a block of any chain.
The program evaluates both hypotheses on the data.
-/
theorem examplePath_checked (tipHash : Hash256) (tip : IndexEntry)
    (setting : LinearSetting exampleCtx exampleIndex tipHash tip examplePath)
    (last : Option Hash256)
    (ok : (processNewBlockHeaders exampleCtx exampleIndex examplePath).2 = .ok last) :
    ∀ i (lt : i < examplePath.length),
      checkBlockHeader exampleCtx.network examplePath[i] = .ok () ∧
      contextualCheckBlockHeader exampleCtx.network examplePath[i].pure
          (linearView tip.height (examplePath.take i) ++ ancestorView exampleCtx.network exampleIndex tip)
          exampleCtx.adjustedTime
          (lastCheckpointInIndex exampleCtx.network exampleCtx.checkpointsEnabled
            (addHeaders exampleIndex (examplePath.take i))) = .ok () ∧
      ∃ entry,
        (processNewBlockHeaders exampleCtx exampleIndex examplePath).1.lookup examplePath[i].pure.getHash =
          some entry ∧
        entry.header = examplePath[i].pure ∧ entry.height = tip.height + i + 1 := by
  intro i lt
  obtain ⟨pow, contextual, entry, found, header, height, -, -⟩ := process_path_checked setting last ok i lt
  exact ⟨pow, contextual, entry, found, header, height⟩

/-! ## Conclusion 2: the branch commits to the transaction -/

/--
Membership of the transaction, from `branch_sound_of_length_ne_64`.

Let `t` be the transaction of the example, and let `header` be the header at position `Data.blockPosition` of the path.
Let the fold of the ID of `t` along `exampleBranch` with `exampleBranchIndex` be the Merkle root of `header`.
Let the base serialization of `t` not have 64 bytes.
Take any non-empty transaction list `ts` whose Merkle root is the Merkle root of `header`.

Then one of three statements holds:

1. The branch has the depth of `ts`, and `t` is the transaction of `ts` at the position `realPosition`.
   That position comes from the low bits of the index after each odd duplication, and it can differ from the index.
2. `BranchCollision ts t exampleBranch exampleBranchIndex`: two different inputs of the two folds have one double SHA-256 digest.
3. The branch is longer than the depth of `ts`, and `LeafEncodesBranchStep` holds.
   The serialization of a transaction of `ts` is then the 64 bytes of one step of the fold.

The membership is conditional on the list `ts`.
The theorem does not show that a block with this Merkle root exists, or that a node accepts it.
The program evaluates the fold and the length on the data.
-/
theorem exampleTransaction_member (t : Transaction) (_decoded : exampleTransaction? = some t)
    (header : BlockHeader) (_atBlock : examplePath[Data.blockPosition]? = some header)
    (fold : merkleRootFromBranch t.txid exampleBranch exampleBranchIndex = header.pure.hashMerkleRoot)
    (length : (Codec.encode t).length ≠ 64)
    (ts : List Transaction) (nonEmpty : ts ≠ [])
    (listRoot : (blockMerkleRoot ts).root = header.pure.hashMerkleRoot) :
    (exampleBranch.length = merkleDepth ts.length ∧
        ts[realPosition ts.length exampleBranch.length exampleBranchIndex.toNat]? = some t) ∨
      BranchCollision ts t exampleBranch exampleBranchIndex ∨
      (merkleDepth ts.length < exampleBranch.length ∧
        LeafEncodesBranchStep ts t exampleBranch exampleBranchIndex) :=
  branch_sound_of_length_ne_64 ts t exampleBranch exampleBranchIndex nonEmpty (fold.trans listRoot.symm) length

/-! ## The work of the path -/

/--
The exact work of the path, from `process_chainWork_exact`.

Take the setting and the successful call of `examplePath_checked`, and a position `i` of the path.
Let the chain work of `tip` plus `pathWork` of the first `i + 1` headers be below 2^256, the no-overflow condition.
Then the chain work of the entry at position `i` is that sum.

The chain work of `tip` is the made number `tipChainWork`, so the sum is the work of the path plus a supplied number.
The theorem compares no two paths.
It is not the conclusion that the path is the chain that the client trusts.
-/
theorem examplePath_work (tipHash : Hash256) (tip : IndexEntry)
    (setting : LinearSetting exampleCtx exampleIndex tipHash tip examplePath)
    (last : Option Hash256)
    (ok : (processNewBlockHeaders exampleCtx exampleIndex examplePath).2 = .ok last) :
    ∀ i (lt : i < examplePath.length),
      tip.chainWork.val + pathWork (examplePath.take (i + 1)) < 2 ^ 256 →
      ∃ entry,
        (processNewBlockHeaders exampleCtx exampleIndex examplePath).1.lookup examplePath[i].pure.getHash =
          some entry ∧
        entry.chainWork.val = tip.chainWork.val + pathWork (examplePath.take (i + 1)) :=
  fun i lt noOverflow => process_chainWork_exact setting last ok i lt noOverflow

end LightClient
