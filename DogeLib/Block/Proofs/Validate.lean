module

public import DogeLib.Block.Proofs.ConnectProperties
public import DogeLib.Block.Proofs.Malleability
public import DogeLib.Block.Proofs.Restrict
public import DogeLib.Proofs.TheoremTag
meta import DogeLib.Proofs.TheoremTag

/-!
# What an accepted block establishes

`validateBlock_ok_iff` states an accepted `validateBlock` as its five steps.
`connect_inputs_checked` states what an accepted `connectBlock` checked for each input of a transaction that is not a coinbase.
`validateBlock_inputs_checked` is the second statement for an accepted `validateBlock`.

## How to prove a property of `validateBlock`

Use `validateBlock_ok_iff`, and do not unfold `validateBlock`.
A proof that unfolds the whole definition and then splits its first test fails in the kernel: `deep recursion detected`, after minutes.
The first test compares the hash of the header with the concrete hash of the mainnet genesis block.

The hexadecimal string of that hash is not the cost: `decide` evaluates `genesisHash? .mainnet` in about one second.
With a variable in the place of the concrete hash, each step takes under a second.
`validateBlockAt` of `DogeLib.Block.Proofs.Restrict` has that variable, and `validateBlockAt_ok_iff` is proved on it.
`validateBlock_ok_iff` is its instance at the hash of mainnet (`validateBlock_eq_at`).
-/

@[expose] public section
namespace DogeLib.Block
open DogeLib.Transaction
open DogeLib.Script
open DogeLib.Work

/-! ## The five steps -/

/--
`validateBlockAt` accepts with the result `r` exactly when its five steps passed and `connectBlock` gave `r`.
`g` is the parameter that takes the place of the genesis hash.
A header whose hash is `g` skips steps 1 and 2, and `fCheckPOW = false` skips step 1.
-/
theorem validateBlockAt_ok_iff {g : Option Hash256} {verify : SignatureVerifier}
    {fCheckPOW fCheckMerkleRoot : Bool} {ctx : ValidateContext} {s : CoinSet} {b : Block} {r : ConnectResult} :
    validateBlockAt g verify fCheckPOW fCheckMerkleRoot ctx s b = .ok r ↔
      (some b.header.pure.getHash = g ∨ fCheckPOW = false ∨ checkBlockHeader .mainnet b.header = .ok ()) ∧
      (some b.header.pure.getHash = g ∨
        contextualCheckBlockHeader .mainnet b.header.pure ctx.view ctx.adjustedTime ctx.lastCheckpointHeight
          = .ok ()) ∧
      checkBlock .mainnet fCheckPOW fCheckMerkleRoot b = .ok () ∧
      contextualCheckBlockBody ctx.height ctx.prevMedianTimePast ctx.csvActive ctx.segwitActive b = .ok () ∧
      connectBlock verify true ⟨ctx.height, b.header.pure.hashPrevBlock, ctx.bip34Ancestor, ctx.csvActive⟩ s b
        = .ok r := by
  unfold validateBlockAt
  simp only
  generalize hg : (some b.header.pure.getHash == g) = t
  have ht : (some b.header.pure.getHash = g) ↔ t = true := by rw [← hg]; simp
  rw [ht]
  generalize checkBlockHeader WorkNetwork.mainnet b.header = x1
  generalize contextualCheckBlockHeader WorkNetwork.mainnet b.header.pure ctx.view ctx.adjustedTime
      ctx.lastCheckpointHeight = x2
  generalize checkBlock WorkNetwork.mainnet fCheckPOW fCheckMerkleRoot b = x3
  generalize contextualCheckBlockBody ctx.height ctx.prevMedianTimePast ctx.csvActive ctx.segwitActive b = x4
  generalize connectBlock verify true
    ⟨ctx.height, b.header.pure.hashPrevBlock, ctx.bip34Ancestor, ctx.csvActive⟩ s b = x5
  cases t <;> cases fCheckPOW <;> rcases x1 with _ | ⟨⟩ <;> rcases x2 with _ | ⟨⟩ <;> rcases x3 with _ | ⟨⟩ <;>
    rcases x4 with _ | ⟨⟩ <;> rcases x5 with _ | _ <;> simp

/--
`validateBlock` accepts a block with the result `r` exactly when its five steps passed, in the sense of these five conditions.

1. `checkBlockHeader` accepted the header, or `fCheckPOW` is false, or the header has the hash of the mainnet genesis block.
2. `contextualCheckBlockHeader` accepted the pure header with the fields of the context, or the header has the genesis hash. The fields are the view, the adjusted time and the checkpoint height.
3. `checkBlock` accepted the block with the two flags of the call.
4. `contextualCheckBlockBody` accepted the block at the height of the context. It read the median time past and the CSV and SegWit states of the context.
5. `connectBlock` accepted the block on the coin set `s` with `fJustCheck` true, and `r` is its result. Its context has the height of the context, `hashPrevBlock` of the header, and `bip34Ancestor` and `csvActive` of the context.

The statement holds for every verifier, both values of each flag, every context, every coin set and every block.
It says what the Lean definition computed.
It does not relate the context to a chain: the caller supplies the view, the height that follows from it, and the other fields.
`validateBlock` is not `AcceptBlock`, and the module documentation of `DogeLib.Block.Validate` lists what it leaves out.
-/
@[theorem_tag characterization]
theorem validateBlock_ok_iff {verify : SignatureVerifier} {fCheckPOW fCheckMerkleRoot : Bool}
    {ctx : ValidateContext} {s : CoinSet} {b : Block} {r : ConnectResult} :
    validateBlock verify fCheckPOW fCheckMerkleRoot ctx s b = .ok r ↔
      (some b.header.pure.getHash = genesisHash? .mainnet ∨ fCheckPOW = false ∨
        checkBlockHeader .mainnet b.header = .ok ()) ∧
      (some b.header.pure.getHash = genesisHash? .mainnet ∨
        contextualCheckBlockHeader .mainnet b.header.pure ctx.view ctx.adjustedTime ctx.lastCheckpointHeight
          = .ok ()) ∧
      checkBlock .mainnet fCheckPOW fCheckMerkleRoot b = .ok () ∧
      contextualCheckBlockBody ctx.height ctx.prevMedianTimePast ctx.csvActive ctx.segwitActive b = .ok () ∧
      connectBlock verify true ⟨ctx.height, b.header.pure.hashPrevBlock, ctx.bip34Ancestor, ctx.csvActive⟩ s b
        = .ok r := by
  rw [validateBlock_eq_at]
  exact validateBlockAt_ok_iff

/-! ## The inputs of an accepted block -/

/-- When the loop of `checkTxInputs` accepts, each coinbase coin has its maturity at the spend height. -/
theorem checkInputValues_ok_mature {spendHeight : Nat} : ∀ {coins : List Coin} {acc total : Int},
    checkInputValues spendHeight acc coins = .ok total →
      ∀ c ∈ coins, c.coinbase = true → c.height + coinbaseMaturity c.height ≤ spendHeight
  | [], _, _, _ => by simp
  | c :: rest, acc, total, h => by
    unfold checkInputValues at h
    split at h
    · cases h
    · rename_i hm
      split at h
      · cases h
      · split at h
        · cases h
        · intro c' hc' hcb
          rcases List.mem_cons.mp hc' with rfl | hrest
          · simp only [hcb, Bool.true_and, decide_eq_true_eq] at hm
            omega
          · exact checkInputValues_ok_mature h c' hrest hcb

/--
When `checkInputs` accepts a transaction on the coins `coins`:

1. The coins are worth at least the outputs.
2. Each coinbase coin has its maturity at the height `height`.
3. The script loop passed on every coin.
-/
theorem checkInputs_ok {verify : SignatureVerifier} {height : Nat} {flags : UInt32} {txIndex : Nat}
    {tx : Transaction} {coins : List Coin} (h : checkInputs verify height flags txIndex tx coins = .ok ()) :
    tx.valueOut ≤ (coins.map Coin.value).sum ∧
      (∀ c ∈ coins, c.coinbase = true → c.height + coinbaseMaturity c.height ≤ height) ∧
      checkInputScripts verify flags txIndex tx 0 coins = .ok () := by
  refine ⟨checkInputs_ok_value h, ?_⟩
  unfold checkInputs at h
  split at h
  · cases h
  · cases h
  · rename_i hok
    refine ⟨?_, h⟩
    unfold checkTxInputs at hok
    split at hok
    · cases hok
    · rename_i total htotal
      exact checkInputValues_ok_mature htotal

/--
One pass of the transaction loop that accepts a transaction that is not a coinbase.
`lookupInputs` found the coins in the old set, and `checkInputs` accepted the transaction on them.
-/
theorem connectTransaction_ok_checkInputs {verify : SignatureVerifier} {ctx : ConnectContext} {flags : UInt32}
    {index : Nat} {st st' : ConnectState} {tx : Transaction}
    (h : connectTransaction verify ctx flags index st tx = .ok st') (hcb : tx.isCoinBase = false) :
    ∃ coins, lookupInputs st.coins tx.inputs.val = some coins ∧
      checkInputs verify ctx.height flags index tx coins = .ok () := by
  simp only [connectTransaction, hcb, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and] at h
  cases hl : lookupInputs st.coins tx.inputs.val with
  | none => simp [hl] at h
  | some coins =>
    simp only [hl] at h
    split at h
    · cases h
    · cases hf : addFee st.fees coins tx.valueOut with
      | none => simp [hf] at h
      | some fees =>
        simp only [hf] at h
        split at h
        · cases h
        · rename_i hci
          exact ⟨coins, rfl, hci⟩

/--
The transaction loop when it accepts.
Take a transaction that is not a coinbase.
`lookupInputs` finds the coins of its inputs in `coinsBefore` at its index, and `checkInputs` accepted the transaction on those coins.
-/
theorem connectTransactions_checkInputs {verify : SignatureVerifier} {ctx : ConnectContext} {flags : UInt32} :
    ∀ {txs : List Transaction} {index : Nat} {st st' : ConnectState},
      connectTransactions verify ctx flags index st txs = .ok st' →
        ∀ (i : Nat) (tx : Transaction), txs[i]? = some tx → tx.isCoinBase = false →
          ∃ coins, lookupInputs (coinsBefore st.coins ctx.height txs i) tx.inputs.val = some coins ∧
            checkInputs verify ctx.height flags (index + i) tx coins = .ok ()
  | [], _, _, _, _ => by simp
  | t :: rest, index, st, st', h => by
    unfold connectTransactions at h
    split at h
    · cases h
    · rename_i st1 h1
      have hcoins := (connectTransaction_ok h1).1
      have hrest := connectTransactions_checkInputs (txs := rest) h
      rw [hcoins] at hrest
      intro i tx hi hcb
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        obtain ⟨coins, hl, hci⟩ := connectTransaction_ok_checkInputs h1 hcb
        exact ⟨coins, by simpa [coinsBefore] using hl, by simpa using hci⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at hi
        obtain ⟨coins, hl, hci⟩ := hrest j tx hi hcb
        exact ⟨coins, by simpa [coinsBefore] using hl, by
          rw [show index + (j + 1) = index + 1 + j by omega]; exact hci⟩

/-- When `lookupInputs` succeeds, the coin at each position is the coin of the input at that position. -/
theorem lookupInputs_getElem? {s : CoinSet} : ∀ {inputs : List TxIn} {coins : List Coin},
    lookupInputs s inputs = some coins → ∀ (i : Nat) (input : TxIn), inputs[i]? = some input →
      ∃ coin, coins[i]? = some coin ∧ s.coin input.prevout = some coin
  | [], _, _ => by simp
  | first :: rest, coins, h => by
    unfold lookupInputs at h
    split at h
    · cases h
    · rename_i c hc
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨tail, htail, rfl⟩ := h
      intro i input hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact ⟨c, rfl, hc⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at hi ⊢
        exact lookupInputs_getElem? htail j input hi

/--
What an accepted block checked for each input of a transaction that is not a coinbase.

Suppose that `connectBlock` accepts the block `b` on the coin set `s`.
Suppose also that the hash of `b` is not the hash of the mainnet genesis block.
Let `tx` be the transaction at `index`, and suppose that it is not a coinbase.
Let `before` be `coinsBefore` at `index`: the set just before `tx`, which has the coins that earlier transactions of the block created.
Then:

1. The output total of `tx` is at most `inputValue before`. That value is the sum of the amounts of the coins that the inputs name. `connect_spends_available` shows that the inputs name pairwise different outpoints, so each coin counts once.
2. Every input of `tx` has a coin in `before`.
3. A coin from a coinbase is mature: its height plus its `coinbaseMaturity` is at most the height of the block.
4. `inputContext?` gives a context for the input, and `verifyLegacySpend` accepted it against the script of the coin. The flags are `connectScriptFlags` of the height of the block, and the verifier is `verify`. `inputContext?_eq_some` shows that the context has the transaction `tx` and the index of the input.

The maturity of conclusion 3 is that of the height of the coin, not of the block.
Core selects `nCoinbaseMaturity` with `GetConsensus(coins->nHeight)` (D114, `src/validation.cpp`, lines 1431 to 1438).
So a coinbase coin from below height 145,000 needs a depth of 30 at every later height.

The flags of conclusion 4 are `P2SH`, with `DERSIG` from `bip66Height` and `CHECKLOCKTIMEVERIFY` from `bip65Height`.
No other flag occurs, because `connectBlock` returns `csvActive` on an active CSV state.

Conclusion 4 follows the model, which runs the script of every input.
Core runs the scripts only when `fScriptChecks` is true (D114, lines 1481 and 1978).
`fScriptChecks` starts true (line 1827).
Core can clear it for a block that is an ancestor of the block of `hashAssumeValid` and of the best header (lines 1828 to 1850).

The option `-assumevalid` sets that hash, and its mainnet default is not null (`src/init.cpp`, line 953, and `src/chainparams.cpp`, line 117).
So a node with the default options can accept such a block without a script check, and conclusion 4 does not describe that run.
The theorem is about `connectBlock`, which is the case of a null `hashAssumeValid`.

The theorem holds for every verifier, both values of `fJustCheck` and every context.
It has no hypothesis on the amounts of the set.
It says nothing about the coinbase, and nothing about a block with the genesis hash, for which `connectBlock` runs no transaction (`connectBlock_genesis`).
A statement about a signature needs a hypothesis on `verify`, or the verifier `coreVerifier`.
-/
@[theorem_tag property]
theorem connect_inputs_checked (verify : SignatureVerifier) (fJustCheck : Bool) (ctx : ConnectContext)
    (s : CoinSet) (b : Block) (r : ConnectResult) (h : connectBlock verify fJustCheck ctx s b = .ok r)
    (hg : some b.header.pure.getHash ≠ genesisHash? .mainnet)
    (index : Nat) (tx : Transaction) (htx : b.transactions[index]? = some tx) (hcb : tx.isCoinBase = false) :
    tx.valueOut ≤ inputValue (coinsBefore s ctx.height b.transactions index) tx.inputs.val ∧
      ∀ (i : Nat) (input : TxIn), tx.inputs.val[i]? = some input →
        ∃ coin, (coinsBefore s ctx.height b.transactions index).coin input.prevout = some coin ∧
          (coin.coinbase = true → coin.height + coinbaseMaturity coin.height ≤ ctx.height) ∧
          ∃ ictx, inputContext? tx i = some ictx ∧
            verifyLegacySpend ictx coin.out.scriptPubKey (connectScriptFlags ctx.height) verify = .accepted := by
  rcases (connectBlock_ok h).2 with ⟨heq, _⟩ | ⟨_, st, subsidy, hst, _⟩
  · exact absurd heq hg
  · obtain ⟨coins, hl, hci⟩ := connectTransactions_checkInputs hst index tx htx hcb
    obtain ⟨hvalue, hmature, hscripts⟩ := checkInputs_ok hci
    refine ⟨(lookupInputs_some hl).2 ▸ hvalue, ?_⟩
    intro i input hin
    obtain ⟨coin, hcoin, hset⟩ := lookupInputs_getElem? hl i input hin
    exact ⟨coin, hset, hmature coin (List.mem_of_getElem? hcoin),
      verifyLegacySpend_of_checkInputScripts hscripts hcoin⟩

/--
`connect_inputs_checked` for an accepted `validateBlock`.

Suppose that `validateBlock` accepts the block `b` on the coin set `s`.
Suppose also that the hash of `b` is not the hash of the mainnet genesis block.
Then the four conclusions of `connect_inputs_checked` hold for each transaction of `b` that is not a coinbase, at the height of the context (`ValidateContext.height`).
The height is the height of the first entry of the supplied view plus one, or 0 for an empty view.
The theorem does not show that the view is the chain of the block.
-/
@[theorem_tag property]
theorem validateBlock_inputs_checked (verify : SignatureVerifier) (fCheckPOW fCheckMerkleRoot : Bool)
    (ctx : ValidateContext) (s : CoinSet) (b : Block) (r : ConnectResult)
    (h : validateBlock verify fCheckPOW fCheckMerkleRoot ctx s b = .ok r)
    (hg : some b.header.pure.getHash ≠ genesisHash? .mainnet)
    (index : Nat) (tx : Transaction) (htx : b.transactions[index]? = some tx) (hcb : tx.isCoinBase = false) :
    tx.valueOut ≤ inputValue (coinsBefore s ctx.height b.transactions index) tx.inputs.val ∧
      ∀ (i : Nat) (input : TxIn), tx.inputs.val[i]? = some input →
        ∃ coin, (coinsBefore s ctx.height b.transactions index).coin input.prevout = some coin ∧
          (coin.coinbase = true → coin.height + coinbaseMaturity coin.height ≤ ctx.height) ∧
          ∃ ictx, inputContext? tx i = some ictx ∧
            verifyLegacySpend ictx coin.out.scriptPubKey (connectScriptFlags ctx.height) verify = .accepted :=
  connect_inputs_checked verify true _ s b r (validateBlock_ok_iff.mp h).2.2.2.2 hg index tx htx hcb

end DogeLib.Block
