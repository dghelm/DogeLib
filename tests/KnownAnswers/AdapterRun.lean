import DogeLib.Block.Exports.Proofs.ChainAdapter
import KnownAnswers.Connect

/-!
## `adapterRun` and the two loops of `block.validate`

`adapterRun` (in `DogeLib.Block.Exports.Proofs.ChainAdapter`) is the function that the theorems about the adapter of `block.validate` describe.
`blockValidateWith_run_eq_adapterRun` proves that the loop over `blocks_hex` runs it.
The loop over `blocks_file` is IO code, so no theorem covers it.
This check runs both loops and `adapterRun` on the same two blocks and requires one response.

The blocks are the mainnet genesis block and the hand-built block at height 1 of `KnownAnswers.Connect`, which has no proof of work.
With `check_pow` true the adapter accepts the first and rejects the second, so the run has both kinds of step.
The expected response comes from `adapterRun`, which is code of this repository.
So the check shows that the three paths agree. It is no evidence that any of them agrees with Core.
-/

namespace KnownAnswers.AdapterRun

open Lean (Json)
open DogeLib DogeLib.Block DogeLib.Exports DogeLib.Block.Exports
open KnownAnswers.Block (require)

/-- The arguments of a `block.validate` request from the empty chain, with the argument of the blocks. -/
def request (blocks : String × Json) : Args :=
  Std.TreeMap.Raw.ofList [("mode", .str "allow_witness"), ("check_pow", .bool true),
    ("check_merkle_root", .bool false), ("adjusted_time", .num 2000000000), ("chain", .arr #[]),
    ("bip34_ancestor_hex", .null), ("coins", .arr #[]), blocks]

/-- One record of a `blocks.bin` file: the height and the length as little-endian numbers of four bytes, then the block. -/
def fileRecord (height : Nat) (block : List UInt8) : ByteArray :=
  KnownAnswers.Genesis.le32 height.toUInt32 ++ KnownAnswers.Genesis.le32 block.length.toUInt32 ++ ⟨block.toArray⟩

/-- Both loops of `block.validate` and `adapterRun` on the genesis block and a block that the checks reject. -/
def check : IO Nat := do
  let mut failures := 0
  match KnownAnswers.Genesis.coinbase, KnownAnswers.Genesis.header 1386325540 99943 0x1e0ffff0 with
  | .ok coinbase, .ok header =>
    let genesisRaw := header.toList ++ [0x01] ++ coinbase.toList
    match Block.decodeComplete .allowWitness genesisRaw with
    | .error _ => failures := failures + (← require "adapter run: the genesis block decodes" false)
    | .ok genesis =>
      let madeRaw := KnownAnswers.Connect.blockBytes genesis.header.pure.getHash.val [(8800000000000, [0x51])]
      let bss := [genesisRaw, madeRaw]
      let hex := Json.arr (bss.map fun bs => Json.str (hexOf bs)).toArray
      match validateStart (request ("blocks_hex", hex)) with
      | .error _ => failures := failures + (← require "adapter run: the request has a first run" false)
      | .ok (options, start) =>
        match adapterRun options none start bss with
        | .error _ => failures := failures + (← require "adapter run: adapterRun answers" false)
        | .ok (final, accepted) =>
          let expected := (validateResult final).compress
          failures := failures + (← require "adapter run: one block accepted and one rejected"
            (accepted.length == 1 && final.records.size == 2 && final.view.length == 1))
          failures := failures + (← require "adapter run: the loop over blocks_hex gives the response of adapterRun"
            (match blockValidate.run (request ("blocks_hex", hex)) with
              | .ok json => json.compress == expected
              | .error _ => false))
          let dir ← IO.FS.createTempDir
          let path := dir / "blocks.bin"
          IO.FS.writeBinFile path (fileRecord 0 genesisRaw ++ fileRecord 1 madeRaw)
          let fromFile ← blockValidateFile (request ("blocks_file", .str path.toString))
          IO.FS.removeDirAll dir
          failures := failures + (← require "adapter run: the loop over blocks_file gives the response of adapterRun"
            (match fromFile with
              | .ok json => json.compress == expected
              | .error _ => false))
  | _, _ => failures := failures + (← require "adapter run: fixture" false)
  if failures == 0 then
    IO.println "adapter run: blocks_hex, blocks_file and adapterRun give one response on 2 blocks"
  return failures

/-- The named checks of this topic. -/
def checks : List (String × IO Nat) := [("adapterRun and the loops of block.validate", check)]

end KnownAnswers.AdapterRun
