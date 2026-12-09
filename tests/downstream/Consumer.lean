module

public import DogeLib.Block.Validate
public import DogeLib.Block.Proofs.ConnectProperties
public import DogeLib.Block.Proofs.Validate
public import DogeLib.Script.CoreVerifier
public import DogeLib.Script.MultisigRecovery
public import DogeLib.Script.Proofs.CoreVerifier
public import DogeLib.Script.Proofs.MultisigRecovery

/-!
# A downstream consumer of DogeLib

A project that depends on DogeLib imports these modules by their public names and relies on what this file states.
The file imports the specification and the `Proofs` library only.
It imports no module of `Exports`, of the proposals or of the refinement package.

The file checks four parts of the public surface of Script and of block validation:

- `multisigRecoveryScript`, a public builder, gives the redeem script of a committed Core fixture.
  The kernel checks the equality, so the builder's body must stay exposed.
- `accepted_lowLockTime_ordinary` cites `multisigRecovery_sound_coreVerifier`, with its statement and its premises.
- `accepted_block_recovery_spend` cites `validateBlock_inputs_checked`. It lifts the soundness of the template to an input of a block that `validateBlock` accepts, other than a block with the genesis hash.
- The executable `consumer-known-answers` in `KnownAnswers.lean` runs two Core-signed spends through `verifyLegacySpend`.

A failure of this package can reveal an incompatible change to that public surface.
A changed fixture, the package's own code or the build environment can also make it fail, so find the cause first.
For an intended interface change, keep the old declaration, statement or exposed body, or update this package and mark the change breaking.
-/

@[expose] public section

namespace Consumer

open DogeLib.Script
open DogeLib.Block

/-!
## The redeem script of a Core fixture

The four keys and the redeem script are the fields `keys` and `redeem_script_hex` of the record `multisig-12` in `tests/script/signed-spends/recovery.jsonl`.
Dogecoin Core's signer at `e0a1c157791544e818c901bd9341896965afbf9d` wrote them, as that directory's README records.
The keys are the compressed public keys of the private scalars 1, 2, 3 and 4.
-/

/-- The multisig key of private scalar 1, from the record `multisig-12`. -/
def key1 : List UInt8 :=
  [0x02, 0x79, 0xbe, 0x66, 0x7e, 0xf9, 0xdc, 0xbb, 0xac, 0x55, 0xa0,
   0x62, 0x95, 0xce, 0x87, 0x0b, 0x07, 0x02, 0x9b, 0xfc, 0xdb, 0x2d,
   0xce, 0x28, 0xd9, 0x59, 0xf2, 0x81, 0x5b, 0x16, 0xf8, 0x17, 0x98]

/-- The multisig key of private scalar 2, from the record `multisig-12`. -/
def key2 : List UInt8 :=
  [0x02, 0xc6, 0x04, 0x7f, 0x94, 0x41, 0xed, 0x7d, 0x6d, 0x30, 0x45,
   0x40, 0x6e, 0x95, 0xc0, 0x7c, 0xd8, 0x5c, 0x77, 0x8e, 0x4b, 0x8c,
   0xef, 0x3c, 0xa7, 0xab, 0xac, 0x09, 0xb9, 0x5c, 0x70, 0x9e, 0xe5]

/-- The multisig key of private scalar 3, from the record `multisig-12`. -/
def key3 : List UInt8 :=
  [0x02, 0xf9, 0x30, 0x8a, 0x01, 0x92, 0x58, 0xc3, 0x10, 0x49, 0x34,
   0x4f, 0x85, 0xf8, 0x9d, 0x52, 0x29, 0xb5, 0x31, 0xc8, 0x45, 0x83,
   0x6f, 0x99, 0xb0, 0x86, 0x01, 0xf1, 0x13, 0xbc, 0xe0, 0x36, 0xf9]

/-- The recovery key of private scalar 4, from the record `multisig-12`. -/
def recoveryKey : List UInt8 :=
  [0x02, 0xe4, 0x93, 0xdb, 0xf1, 0xc1, 0x0d, 0x80, 0xf3, 0x58, 0x1e,
   0x49, 0x04, 0x93, 0x0b, 0x14, 0x04, 0xcc, 0x6c, 0x13, 0x90, 0x0e,
   0xe0, 0x75, 0x84, 0x74, 0xfa, 0x94, 0xab, 0xe8, 0xc4, 0xcd, 0x13]

/-- The 2-of-3 redeem script with the recovery key, the field `redeem_script_hex` of the record `multisig-12`. -/
def coreRedeemScript : List UInt8 :=
  [0x63, 0x52, 0x21, 0x02, 0x79, 0xbe, 0x66, 0x7e, 0xf9, 0xdc, 0xbb,
   0xac, 0x55, 0xa0, 0x62, 0x95, 0xce, 0x87, 0x0b, 0x07, 0x02, 0x9b,
   0xfc, 0xdb, 0x2d, 0xce, 0x28, 0xd9, 0x59, 0xf2, 0x81, 0x5b, 0x16,
   0xf8, 0x17, 0x98, 0x21, 0x02, 0xc6, 0x04, 0x7f, 0x94, 0x41, 0xed,
   0x7d, 0x6d, 0x30, 0x45, 0x40, 0x6e, 0x95, 0xc0, 0x7c, 0xd8, 0x5c,
   0x77, 0x8e, 0x4b, 0x8c, 0xef, 0x3c, 0xa7, 0xab, 0xac, 0x09, 0xb9,
   0x5c, 0x70, 0x9e, 0xe5, 0x21, 0x02, 0xf9, 0x30, 0x8a, 0x01, 0x92,
   0x58, 0xc3, 0x10, 0x49, 0x34, 0x4f, 0x85, 0xf8, 0x9d, 0x52, 0x29,
   0xb5, 0x31, 0xc8, 0x45, 0x83, 0x6f, 0x99, 0xb0, 0x86, 0x01, 0xf1,
   0x13, 0xbc, 0xe0, 0x36, 0xf9, 0x53, 0xae, 0x67, 0x03, 0x40, 0x42,
   0x0f, 0xb1, 0x75, 0x21, 0x02, 0xe4, 0x93, 0xdb, 0xf1, 0xc1, 0x0d,
   0x80, 0xf3, 0x58, 0x1e, 0x49, 0x04, 0x93, 0x0b, 0x14, 0x04, 0xcc,
   0x6c, 0x13, 0x90, 0x0e, 0xe0, 0x75, 0x84, 0x74, 0xfa, 0x94, 0xab,
   0xe8, 0xc4, 0xcd, 0x13, 0xac, 0x68]

/-- `multisigRecoveryScript` with `k = 2`, the three multisig keys and the recovery key gives Core's redeem script. -/
theorem multisigRecoveryScript_eq_core :
    multisigRecoveryScript 2 [key1, key2, key3] recoveryKey = coreRedeemScript := by
  decide

/-!
## A corollary of the soundness of the template

`multisigRecovery_sound_coreVerifier` says that an accepted spend of the template satisfies the ordinary branch or the recovery branch.
The recovery branch needs a transaction lock time of at least 1,000,000.
So below that lock time, only the ordinary branch remains.
-/

/--
Take a legacy input that meets the premises `MultisigRecoverySpend` with `coreVerifier`, and a transaction lock time below 1,000,000.
If `verifyLegacySpend` with `coreVerifier` accepts the input, the ordinary branch holds.
That branch has `k` signatures, a true selector, and an ordered match of the signatures with the keys.
-/
theorem accepted_lowLockTime_ordinary {ctx : InputContext} {prevScriptPubKey : DogeLib.Transaction.Script}
    {flags : UInt32} {k : Nat} {keys : List (List UInt8)} {recovery : List UInt8} {S : List (List UInt8)}
    (h : MultisigRecoverySpend ctx prevScriptPubKey flags coreVerifier k keys recovery S)
    (hacc : verifyLegacySpend ctx prevScriptPubKey flags coreVerifier = .accepted)
    (hlock : ctx.tx.lockTime.toNat < recoveryLockTime) :
    OrdinaryBranch ctx coreVerifier flags k keys recovery S := by
  refine (multisigRecovery_sound_coreVerifier h hacc).resolve_right ?_
  rintro ⟨_, _, _, _, _, hle, _⟩
  omega

/-!
## A spend of the template inside an accepted block

Take a block that `validateBlock` accepts, whose hash is not the hash of the mainnet genesis block.
`validateBlock_inputs_checked` says that `verifyLegacySpend` accepted each input of each of its transactions that is not a coinbase.
So the soundness of the template holds for such an input, with no separate hypothesis that the script check passed.
-/

/--
Suppose that `validateBlock` with `coreVerifier` accepts the block `b` on the coin set `s`.
Suppose also that the hash of `b` is not the hash of the mainnet genesis block.
Take input `i` of a transaction of `b` that is not a coinbase, and the context `ictx` of the input.
Let `coin` be the coin that the input spends in the set just before the transaction (`coinsBefore`).
Suppose that the input meets the premises `MultisigRecoverySpend` for the redeem script of the Core fixture.
The flags of the premises are the script flags of the height of the block.

Then the ordinary branch or the recovery branch holds.

The premises include the flag `CHECKLOCKTIMEVERIFY`, which `connectScriptFlags` has from height 3,464,751.
The caller supplies the premises. The theorem does not derive them from the block.
-/
theorem accepted_block_recovery_spend {fCheckPOW fCheckMerkleRoot : Bool} {vctx : ValidateContext}
    {s : CoinSet} {b : Block} {r : ConnectResult}
    (h : validateBlock coreVerifier fCheckPOW fCheckMerkleRoot vctx s b = .ok r)
    (hg : some b.header.pure.getHash ≠ genesisHash? .mainnet)
    {index : Nat} {tx : DogeLib.Transaction.Transaction} (htx : b.transactions[index]? = some tx)
    (hcb : tx.isCoinBase = false)
    {i : Nat} {input : DogeLib.Transaction.TxIn} (hin : tx.inputs.val[i]? = some input)
    {coin : Coin} (hcoin : (coinsBefore s vctx.height b.transactions index).coin input.prevout = some coin)
    {ictx : InputContext} (hictx : inputContext? tx i = some ictx)
    {S : List (List UInt8)}
    (hspend : MultisigRecoverySpend ictx coin.out.scriptPubKey (connectScriptFlags vctx.height) coreVerifier
      2 [key1, key2, key3] recoveryKey S) :
    OrdinaryBranch ictx coreVerifier (connectScriptFlags vctx.height) 2 [key1, key2, key3] recoveryKey S ∨
      RecoveryBranch ictx coreVerifier (connectScriptFlags vctx.height) 2 [key1, key2, key3] recoveryKey S := by
  obtain ⟨_, hall⟩ :=
    validateBlock_inputs_checked coreVerifier fCheckPOW fCheckMerkleRoot vctx s b r h hg index tx htx hcb
  obtain ⟨coin', hcoin', _, ictx', hictx', hacc⟩ := hall i input hin
  rw [hcoin] at hcoin'
  cases hcoin'
  rw [hictx] at hictx'
  cases hictx'
  exact multisigRecovery_sound_coreVerifier hspend hacc

end Consumer

end
