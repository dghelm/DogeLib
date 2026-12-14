import DogeLib.Proposals
import KnownAnswers.Common
import KnownAnswers.HeaderSequence
import KnownAnswers.Proposals.AuxPowCoinbaseBranchBound

/-!
## Proposals: `AuxPowCoinbaseBranchBound` on the mined blocks and on a made header sequence

These cases are the fourth and the fifth row of the table of design record 0018, section 10.1.
They run through the compiled code, with the proof-of-work check on.

### The blocks

`tests/proposals/auxpow-coinbase-branch-bound/mined-blocks/blocks.json` holds two made blocks at height 371,337.
`scripts/mined_auxpow_block.py` builds and checks them without DogeLib code.
Neither is a block of mainnet.

- The two blocks have the same 80 bytes. Their header has the AuxPoW flag and the chain ID `0x62`.
- The AuxPoW of the first block has a coinbase branch of 31 hashes, and the AuxPoW of the second has 30 hashes.
- The scrypt digest of each parent header meets the target of the block. The script searched each nonce once, and its `--check` mode tests the digest.
- The file also holds eleven made anchor headers, at heights 371,326 to 371,336. The last one is the predecessor of the blocks. They have no proof of work, and no check judges them: they are the supplied context.

### The expected values

No expected value comes from DogeLib.

- **The header check.** `checkBlockHeader` accepts the full header of each block. This is the premise of the rule for one header: the baseline accepts a coinbase branch of 31 hashes with a proof of work. The gate *Mined AuxPoW blocks in Core* compares the same blocks in Core's own code.
- **The block path, with both flags true.** `validateBlock` accepts each block. With the revision inactive, the revision accepts each block. With the revision active, it rejects the block with 31 hashes with `coinbaseBranchTooLong 31`, and it accepts the block with 30 hashes. These verdicts come from the sentence of the rule.
- **The index path.** The index holds the eleven anchor headers. `processNewBlockHeaders` adds the header with 31 hashes. The revised sequence, active from height 0, stops at that header with the rule at position 0, and its index is the input index. A second revised call on that index, with the same 80 bytes and the AuxPoW of 30 hashes, adds the entry at height 371,337. With no activation height the revised sequence adds the header with 31 hashes.

The second call runs on the index of the rejected call, where the hash is unknown.
On the index of the baseline call the hash is known, and a known hash gets no test.

The view of the block path has the eleven anchor headers, and the context gives the two version-bits states as inactive.
-/

namespace KnownAnswers.Proposals.AuxPowCoinbaseBranchBoundMined

open DogeLib DogeLib.Block DogeLib.Work DogeLib.Serialization
open DogeLib.Proposals.Framework DogeLib.Proposals.AuxPowCoinbaseBranchBound
open KnownAnswers.Proposals.AuxPowCoinbaseBranchBound (require)
open KnownAnswers.HeaderSequence (displayHex)

/-- The file of the mined blocks. -/
def path : System.FilePath := "tests/proposals/auxpow-coinbase-branch-bound/mined-blocks/blocks.json"

/-- The height of the two blocks. -/
def height : Nat := 371337

/-- The adjusted time of each call: the time of the blocks, 1,410,464,061. -/
def adjustedTime : Int64 := 1410464061

/-- The bytes of a hexadecimal field of the file. -/
def hexField (j : Lean.Json) (key : String) : Except String (List UInt8) := do
  let text ← (← j.getObjVal? key).getStr?
  return (← KnownAnswers.Sha256Cavp.parseHex text).toList

/-- The anchor headers, oldest first, the block hash in display order, and the two blocks with the lengths of their coinbase branches. -/
def load (j : Lean.Json) : Except String (List PureBlockHeader × String × List (Nat × Block)) := do
  let anchors ← (← (← j.getObjVal? "anchor_headers").getArr?).toList.mapM fun item => do
    let bytes := (← KnownAnswers.Sha256Cavp.parseHex (← item.getStr?)).toList
    match Codec.decode (α := PureBlockHeader) bytes with
    | some (header, []) => pure header
    | _ => throw "an anchor header does not decode"
  let hash ← (← j.getObjVal? "block_hash").getStr?
  let blocks ← (← (← j.getObjVal? "blocks").getArr?).toList.mapM fun item => do
    let length ← (← item.getObjVal? "coinbase_branch_length").getNat?
    match Block.decodeComplete .base (← hexField item "block_hex") with
    | .ok block => pure (length, block)
    | .error e => throw s!"a block does not decode: {repr e}"
  return (anchors, hash, blocks)

/-- The index of the anchor headers: the first one is an anchor without a predecessor, and each other entry names the one below it. -/
def indexOf (anchors : List PureBlockHeader) : HeaderIndex :=
  (anchors.zipIdx).foldl
    (fun index (header, i) =>
      index.insert header.getHash
        ⟨header, height - anchors.length + i, if i = 0 then none else some header.hashPrevBlock, false, false, false, 0⟩)
    ⟨[], []⟩

/-- The view of the block path: the anchor headers, newest first. -/
def viewOf (anchors : List PureBlockHeader) : List BlockIndex :=
  ((anchors.zipIdx).map fun (header, i) => (⟨height - anchors.length + i, header.nTime, header.nBits⟩ : BlockIndex)).reverse

/-- An activation with the height `h` on mainnet, or with no height. -/
def activation (h : Option Nat) : Activation :=
  ⟨fun network => match network with | .mainnet => h | _ => none⟩

/-- Run the known answers of the mined blocks. Returns the number of failures. -/
def check : IO Nat := do
  let (anchors, hash, blocks) ← match load (← KnownAnswers.Block.jsonFile path) with
    | .ok value => pure value
    | .error e => return (← require s!"the file of the mined blocks does not parse: {e}" false)
  let mut failures ← require "eleven anchor headers and two blocks, with 31 and then 30 hashes"
    (anchors.length == 11 && blocks.map (·.1) == [31, 30])
  let [(_, long), (_, short)] := blocks | return failures + 1
  let ctx : ValidateContext :=
    { view := viewOf anchors, adjustedTime := adjustedTime, lastCheckpointHeight := none, csvActive := false,
      segwitActive := false, prevMedianTimePast := 1410464000, bip34Ancestor := none }
  for (length, block) in blocks do
    let label := s!"mined block, {length} hashes"
    failures := failures + (← require s!"{label}: the hash of the file" (displayHex block.header.pure.getHash == hash))
    failures := failures + (← require s!"{label}: the length of the coinbase branch"
      (coinbaseBranchLength block.header == some length))
    -- The premise: the baseline header check accepts the header, with its proof of work.
    failures := failures + (← require s!"{label}: checkBlockHeader accepts"
      (checkBlockHeader .mainnet block.header matches .ok ()))
    let args : BlockArgs :=
      { verify := Script.coreVerifier, fCheckPOW := true, fCheckMerkleRoot := true, ctx, coins := CoinSet.empty, block }
    failures := failures + (← require s!"{label}: validateBlock accepts with both flags true"
      (baselineValidate args matches .ok _))
    failures := failures + (← require s!"{label}: the inactive revision accepts"
      (revisedValidate false args matches .ok _))
    -- The rule: 31 hashes are rejected with the length, and 30 hashes are accepted.
    let active := revisedValidate true args
    failures := failures + (← require s!"{label}: the active revision"
      (if length > 30 then
        match active with
        | .rejected (.inr (.coinbaseBranchTooLong n)) => n == length
        | _ => false
      else active matches .ok _))
  -- The index path.
  let index := indexOf anchors
  let headerCtx : HeaderContext := ⟨.mainnet, adjustedTime, false⟩
  failures := failures + (← require "the index of the anchor headers is well formed" (checkWellFormed .mainnet index))
  let (baseIndex, baseResult) := processNewBlockHeaders headerCtx index [long.header]
  failures := failures + (← require "index path: the baseline sequence adds the header with 31 hashes"
    ((baseResult matches .ok (some _)) &&
      (baseIndex.lookup long.header.pure.getHash).map (·.height) == some height))
  let (rejectedIndex, rejected) := revisedSequence (activation (some 0)) headerCtx index [long.header]
  failures := failures + (← require "index path: the revised sequence stops at the header with 31 hashes, with the rule"
    (match rejected with
      | .rejected ⟨0, .inr (.coinbaseBranchTooLong 31)⟩ => true
      | _ => false))
  failures := failures + (← require "index path: the rejection returns the input index" (decide (rejectedIndex = index)))
  let (retryIndex, retry) := revisedSequence (activation (some 0)) headerCtx rejectedIndex [short.header]
  failures := failures + (← require "index path: the same 80 bytes with 30 hashes add the entry"
    ((retry matches .ok (some _)) &&
      (retryIndex.lookup short.header.pure.getHash).map (·.height) == some height &&
      decide (short.header.pure = long.header.pure)))
  let (inactiveIndex, inactive) := revisedSequence (activation none) headerCtx index [long.header]
  failures := failures + (← require "index path: with no activation height the revised sequence adds the header with 31 hashes"
    ((inactive matches .ok (some _)) && decide (inactiveIndex = baseIndex)))
  IO.println s!"Proposals AuxPowCoinbaseBranchBound, mined blocks: 2 blocks and one header sequence, {failures} failures"
  return failures

end KnownAnswers.Proposals.AuxPowCoinbaseBranchBoundMined
