module

public import DogeLib.Block.ValidateChain
public import DogeLib.Block.Proofs.HeaderSequence
public import DogeLib.Block.Proofs.Validate
public import DogeLib.Block.Proofs.VersionBits
public import DogeLib.Block.Proofs.VersionBitsBounded
public import DogeLib.Proofs.TheoremTag
meta import DogeLib.Proofs.TheoremTag

/-!
# A chain of blocks: what an accepted chain establishes

The theorems are about `validateChain` and `validateChainStep` of `DogeLib.Block.ValidateChain`.

- `validateChainStep_ok_iff` states an accepted step as its four parts. It is the instance of `validateChainStepWith_ok_iff` at the hash of mainnet and at `validateBlock`.
- `validateChain_ok_steps` gives, for each block of an accepted chain, the state before it and its accepted step.
- `validateChainStep_inputs_checked` gives the conclusions of `connect_inputs_checked` for a block of a chain. The height is that of the index entry of the predecessor plus one, and the predecessor is the tip.
- `validateChain_genesis_inactive` and `validateChain_ok_inactive`: on a chain from `ChainState.empty` whose first block has version 1, neither CSV nor SegWit is active in any derived context.

## How to prove a property of a chain

Use `validateChainStep_ok_iff`, and do not unfold `validateChainStep` on a concrete state.
The step tests the hash of the block against the concrete genesis hash when the state has no tip.
A proof that makes the kernel evaluate that test fails with `deep recursion detected`, after minutes.
`validateChain_inactive_of_empty` shows the way: it takes a start state as a variable, with its two properties as hypotheses.

The theorems establish the behaviour of the definitions.
They do not show that a supplied start state is a state of any chain, and they say nothing about which chain a node selects.
-/

@[expose] public section
namespace DogeLib.Block
open DogeLib.Transaction
open DogeLib.Script
open DogeLib.Work

/-! ## One step -/

/--
The link test of a step, as a proposition.
With a tip, the block names the tip as its predecessor. Without a tip, the block has the hash `g`.
-/
def Linked (g : Option Hash256) (st : ChainState) (b : Block) : Prop :=
  match st.tip with
  | none => some b.header.pure.getHash = g
  | some tip => b.header.pure.hashPrevBlock = tip

/--
The parametrized step accepts with the state `st'` exactly when its four parts passed.
`validateChainStep_ok_iff` is the instance for `validateChainStep`, and its doc comment lists the parts.
The statement holds for every `g` and every block check `validate`.
-/
theorem validateChainStepWith_ok_iff {g : Option Hash256}
    {validate : ValidateContext → CoinSet → Block → Except ValidateError ConnectResult}
    {adjustedTime : Int64} {checkpointsEnabled : Bool} {st st' : ChainState} {b : Block} :
    validateChainStepWith g validate adjustedTime checkpointsEnabled st b = .ok st' ↔
      Linked g st b ∧
      ∃ (ctx : ValidateContext) (r : ConnectResult),
        acceptBlockHeader ⟨.mainnet, adjustedTime, checkpointsEnabled⟩ st.index b.header =
          (st'.index, .ok b.header.pure.getHash) ∧
        chainContext adjustedTime checkpointsEnabled st.index st.versionBits b.header.pure = .ok ctx ∧
        validate ctx st.coins b = .ok r ∧
        st'.coins = r.coins ∧ st'.tip = some b.header.pure.getHash ∧ st'.versionBits = st.versionBits := by
  have hhash : ∀ i hash, acceptBlockHeader ⟨.mainnet, adjustedTime, checkpointsEnabled⟩ st.index b.header
      = (i, .ok hash) → hash = b.header.pure.getHash :=
    fun i hash h => accept_ok_hash _ _ _ hash (by rw [h])
  unfold validateChainStepWith Linked
  generalize acceptBlockHeader ⟨.mainnet, adjustedTime, checkpointsEnabled⟩ st.index b.header = acc at hhash ⊢
  generalize chainContext adjustedTime checkpointsEnabled st.index st.versionBits b.header.pure = cc
  generalize b.header.pure.getHash = h0 at hhash ⊢
  generalize b.header.pure.hashPrevBlock = p0
  rcases st with ⟨index0, coins0, tip0, vb0⟩
  rcases st' with ⟨i', c', t', vb'⟩
  rcases acc with ⟨index, r⟩
  cases tip0 <;> simp only [beq_iff_eq]
  all_goals
    constructor
    · intro h
      split at h
      · rename_i hl
        refine ⟨hl, ?_⟩
        cases r with
        | error e => cases h
        | ok hash =>
          have := hhash index hash rfl
          subst this
          cases cc with
          | error e => cases h
          | ok ctx =>
            simp only at h
            cases hv : validate ctx coins0 b with
            | error e => rw [hv] at h; cases h
            | ok res =>
              rw [hv] at h
              cases h
              exact ⟨ctx, res, rfl, rfl, hv, rfl, rfl, rfl⟩
      · cases h
    · rintro ⟨hl, ctx, res, hacc, hcc, hv, hc, ht, hvb⟩
      cases hacc
      cases hcc
      subst hc ht hvb
      rw [ite_eq_left_of_eq_true _ _ (eq_true hl)]
      simp only [hv]

/--
`validateChainStep` accepts a block `b` on the state `st` with the new state `st'` exactly when these hold.

1. The block is linked (`Linked`). Its `hashPrevBlock` is the tip of `st`. A state without a tip takes only a block with the hash of the mainnet genesis block.
2. `acceptBlockHeader` accepted the header on the index of `st`, and the index of `st'` is its result.
3. `chainContext` gave a context `ctx` from the index and the supplied version-bits states of `st`.
4. `validateBlock` accepted the block with `ctx` on the coin set of `st`. The coin set of `st'` is its result.
5. The tip of `st'` is the hash of the block, and `st'` has the supplied version-bits states of `st`.

`validateBlock_ok_iff` then gives the five checks of condition 4.
The statement holds for every verifier, both values of each flag, every adjusted time and every state.
It is the instance of `validateChainStepWith_ok_iff`, so its proof unfolds no test of a concrete hash.
-/
@[theorem_tag characterization]
theorem validateChainStep_ok_iff {verify : SignatureVerifier}
    {fCheckPOW fCheckMerkleRoot : Bool} {adjustedTime : Int64} {checkpointsEnabled : Bool}
    {st st' : ChainState} {b : Block} :
    validateChainStep verify fCheckPOW fCheckMerkleRoot adjustedTime checkpointsEnabled st b = .ok st' ↔
      Linked (genesisHash? .mainnet) st b ∧
      ∃ (ctx : ValidateContext) (r : ConnectResult),
        acceptBlockHeader ⟨.mainnet, adjustedTime, checkpointsEnabled⟩ st.index b.header =
          (st'.index, .ok b.header.pure.getHash) ∧
        chainContext adjustedTime checkpointsEnabled st.index st.versionBits b.header.pure = .ok ctx ∧
        validateBlock verify fCheckPOW fCheckMerkleRoot ctx st.coins b = .ok r ∧
        st'.coins = r.coins ∧ st'.tip = some b.header.pure.getHash ∧ st'.versionBits = st.versionBits :=
  validateChainStepWith_ok_iff

/-! ## The chain, block by block -/

/--
An accepted chain, block by block.
Suppose that `validateChain` accepts the list `blocks` from the state `st`, and let `b` be the block at position `i`.
Then the chain accepts the first `i` blocks with a state `before`, and `validateChainStep` accepts `b` on `before` with a state `after`.
The chain accepts the first `i + 1` blocks with `after`.
So each theorem about an accepted step applies to each block of an accepted chain.
-/
@[theorem_tag characterization]
theorem validateChain_ok_steps {verify : SignatureVerifier} {fCheckPOW fCheckMerkleRoot : Bool}
    {adjustedTime : Int64} {checkpointsEnabled : Bool} :
    ∀ {blocks : List Block} {position : Nat} {st st' : ChainState},
      validateChain verify fCheckPOW fCheckMerkleRoot adjustedTime checkpointsEnabled position st blocks
        = .ok st' →
      ∀ (i : Nat) (b : Block), blocks[i]? = some b →
        ∃ before after : ChainState,
          validateChain verify fCheckPOW fCheckMerkleRoot adjustedTime checkpointsEnabled position st
            (blocks.take i) = .ok before ∧
          validateChainStep verify fCheckPOW fCheckMerkleRoot adjustedTime checkpointsEnabled before b
            = .ok after ∧
          validateChain verify fCheckPOW fCheckMerkleRoot adjustedTime checkpointsEnabled position st
            (blocks.take (i + 1)) = .ok after
  | [], _, _, _, _, i, b, hb => by simp at hb
  | b0 :: rest, position, st, st', h, i, b, hb => by
    unfold validateChain at h
    split at h
    · cases h
    · rename_i st1 hstep
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
        subst hb
        exact ⟨st, st1, by simp [validateChain], hstep, by simp [validateChain, hstep]⟩
      | succ j =>
        simp only [List.getElem?_cons_succ] at hb
        obtain ⟨before, after, h1, h2, h3⟩ := validateChain_ok_steps (blocks := rest) h j b hb
        exact ⟨before, after, by simpa [validateChain, hstep] using h1, h2,
          by simpa [validateChain, hstep] using h3⟩

/-! ## The inputs of an accepted step -/

/--
What an accepted step checked for each input, with a height that the chain derives.

Suppose that `validateChainStep` accepts the block `b` on the state `st`.
Suppose also that the hash of `b` is not the hash of the mainnet genesis block.
Then:

1. The index of `st` has an entry `prev` under `hashPrevBlock` of `b`, and that hash is the tip of `st`.
2. `chainContext` gave a context `ctx`, and its height is the height of `prev` plus one.
3. The four conclusions of `connect_inputs_checked` hold for each transaction of `b` that is not a coinbase. The coin set is that of `st`, at that height.

In `validateBlock_inputs_checked` the height comes from a supplied view.
Here it comes from the index entry of the block that the state names as its tip.
The theorem does not show that the entry of the tip has the height of a block in any chain: the first state is supplied.
For a chain from `ChainState.empty`, each entry comes from a step of the chain.

`validateChain_ok_steps` gives the step of each block of an accepted chain, with the coin set after the blocks before it.
The remarks of `connect_inputs_checked` on maturity, on the flags and on Core's `fScriptChecks` apply unchanged.
The theorem holds for every verifier, both values of each flag and every state.
-/
@[theorem_tag property]
theorem validateChainStep_inputs_checked (verify : SignatureVerifier) (fCheckPOW fCheckMerkleRoot : Bool)
    (adjustedTime : Int64) (checkpointsEnabled : Bool) (st st' : ChainState) (b : Block)
    (h : validateChainStep verify fCheckPOW fCheckMerkleRoot adjustedTime checkpointsEnabled st b = .ok st')
    (hg : some b.header.pure.getHash ≠ genesisHash? .mainnet) :
    ∃ (prev : IndexEntry) (ctx : ValidateContext),
      st.index.lookup b.header.pure.hashPrevBlock = some prev ∧
      st.tip = some b.header.pure.hashPrevBlock ∧
      chainContext adjustedTime checkpointsEnabled st.index st.versionBits b.header.pure = .ok ctx ∧
      ctx.height = prev.height + 1 ∧
      ∀ (index : Nat) (tx : Transaction), b.transactions[index]? = some tx → tx.isCoinBase = false →
        tx.valueOut ≤ inputValue (coinsBefore st.coins ctx.height b.transactions index) tx.inputs.val ∧
          ∀ (i : Nat) (input : TxIn), tx.inputs.val[i]? = some input →
            ∃ coin, (coinsBefore st.coins ctx.height b.transactions index).coin input.prevout = some coin ∧
              (coin.coinbase = true → coin.height + coinbaseMaturity coin.height ≤ ctx.height) ∧
              ∃ ictx, inputContext? tx i = some ictx ∧
                verifyLegacySpend ictx coin.out.scriptPubKey (connectScriptFlags ctx.height) verify
                  = .accepted := by
  obtain ⟨hl, ctx, r, _, hcc, hv, _, _⟩ := validateChainStep_ok_iff.mp h
  have htip : st.tip = some b.header.pure.hashPrevBlock := by
    unfold Linked at hl
    cases ht : st.tip with
    | none => rw [ht] at hl; exact absurd hl hg
    | some tip => rw [ht] at hl; simp only at hl; rw [hl]
  have hheader := (validateBlock_ok_iff.mp hv).2.1.resolve_left hg
  cases hlook : st.index.lookup b.header.pure.hashPrevBlock with
  | none =>
    simp only [chainContext, hlook] at hcc
    cases hcc
    simp [contextualCheckBlockHeader] at hheader
  | some prev =>
    refine ⟨prev, ctx, rfl, htip, hcc, ?_, fun index tx htx hcb =>
      validateBlock_inputs_checked verify fCheckPOW fCheckMerkleRoot ctx st.coins b r hv hg index tx htx hcb⟩
    obtain ⟨n, hn⟩ : ∃ n, contextualViewDepth .mainnet prev.toBlockIndex = n + 1 :=
      ⟨contextualViewDepth .mainnet prev.toBlockIndex - 1, by
        simp only [contextualViewDepth, nMedianTimeSpan]; omega⟩
    have hview : ∃ tail, ancestorView .mainnet st.index prev = prev.toBlockIndex :: tail := by
      unfold ancestorView
      rw [hn]
      exact ⟨_, rfl⟩
    obtain ⟨tail, hview⟩ := hview
    simp only [chainContext, hlook] at hcc
    split at hcc
    · split at hcc
      · cases hcc
      · cases hcc
        simp only [ValidateContext.height, hview]
        rfl
    · cases hcc

/-! ## The index of a chain from the genesis block -/

/--
Two conditions on an index that a chain from the empty state keeps.
An entry without a predecessor has height 0, so the index has no anchor.
No entry has a version that signals a deployment.
-/
structure QuietIndex (index : HeaderIndex) : Prop where
  /-- An entry without a predecessor is at height 0. -/
  rooted : ∀ hash entry, index.lookup hash = some entry → entry.prev = none → entry.height = 0
  /-- The version of each entry signals no deployment. -/
  quiet : ∀ hash entry, index.lookup hash = some entry →
    ∀ dep, versionBitsCondition dep entry.header.nVersion = false

/-- The empty index is well formed. -/
theorem wellFormed_emptyIndex (network : WorkNetwork) : WellFormed network ⟨[], []⟩ := by
  constructor <;> simp [HeaderIndex.lookup]

/-- The empty index is quiet. -/
theorem quietIndex_empty : QuietIndex ⟨[], []⟩ := by
  constructor <;> simp [HeaderIndex.lookup]

/-- `addToBlockIndex` keeps each entry that the index has. -/
theorem addToBlockIndex_lookup_of_some {index : HeaderIndex} {header : PureBlockHeader} {key : Hash256}
    {entry : IndexEntry} (h : index.lookup key = some entry) :
    (addToBlockIndex index header).lookup key = some entry := by
  unfold addToBlockIndex
  simp only
  split
  · exact h
  · rename_i hnone
    have hne : key ≠ header.getHash := fun heq => by rw [heq, hnone] at h; cases h
    split <;> simp [HeaderIndex.lookup_insert, hne, h]

/-- `addToBlockIndex` of a header whose version signals no deployment keeps a quiet index quiet. -/
theorem quietIndex_addToBlockIndex {index : HeaderIndex} (hq : QuietIndex index) (header : PureBlockHeader)
    (hv : ∀ dep, versionBitsCondition dep header.nVersion = false) :
    QuietIndex (addToBlockIndex index header) := by
  unfold addToBlockIndex
  simp only
  split
  · exact hq
  · split
    · constructor
      · intro hash entry hl hp
        rw [HeaderIndex.lookup_insert] at hl
        split at hl
        · cases hl; cases hp
        · exact hq.rooted hash entry hl hp
      · intro hash entry hl
        rw [HeaderIndex.lookup_insert] at hl
        split at hl
        · cases hl; exact hv
        · exact hq.quiet hash entry hl
    · constructor
      · intro hash entry hl hp
        rw [HeaderIndex.lookup_insert] at hl
        split at hl
        · cases hl; rfl
        · exact hq.rooted hash entry hl hp
      · intro hash entry hl
        rw [HeaderIndex.lookup_insert] at hl
        split at hl
        · cases hl; exact hv
        · exact hq.quiet hash entry hl

/-- In a well-formed quiet index, the version walk of an entry reaches height 0, and no version of it signals. -/
theorem versionWalk_quiet {index : HeaderIndex} (wf : WellFormed .mainnet index) (hq : QuietIndex index) :
    ∀ (n : Nat) (hash : Hash256) (entry : IndexEntry), index.lookup hash = some entry → entry.height = n →
      (versionWalk index (n + 1) entry).length = n + 1 ∧
        ∀ e ∈ versionWalk index (n + 1) entry, ∀ dep, versionBitsCondition dep e.nVersion = false
  | 0, hash, entry, hl, _ => by
    have hv := hq.quiet hash entry hl
    simp only [versionWalk]
    split <;> simp [hv]
  | n + 1, hash, entry, hl, hh => by
    have hv := hq.quiet hash entry hl
    cases hp : entry.prev with
    | none => have := hq.rooted hash entry hl hp; omega
    | some p =>
      obtain ⟨_, parent, hpl, hheight⟩ := wf.prevLink hash entry p hl hp
      obtain ⟨hlen, hmem⟩ := versionWalk_quiet wf hq n p parent hpl (by omega)
      rw [versionWalk]
      simp only [hp, Option.bind_some, hpl]
      refine ⟨by simp [hlen], ?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact hv
      · exact hmem e he

/-- Every boundary of a chain of entries that never signal has a zero signal count. -/
theorem chainBoundaries_conditionCount_zero_of_quiet (chain : List VbEntry) (dep : Deployment)
    (hquiet : ∀ e ∈ chain, versionBitsCondition dep e.nVersion = false) :
    ∀ b ∈ chainBoundaries dep minerConfirmationWindow chain, b.conditionCount = 0 := by
  intro b hb
  simp only [chainBoundaries, List.mem_map, List.mem_range] at hb
  obtain ⟨i, _, rfl⟩ := hb
  simp only [signalCount, List.countP_eq_zero]
  intro e he
  have hsub : e ∈ chain := by
    have h1 := List.take_subset minerConfirmationWindow _ he
    exact List.drop_subset (i * minerConfirmationWindow) _ h1
  rw [hquiet e hsub]
  exact Bool.false_ne_true

/-- In a well-formed quiet index, the version-bits state of a deployment has a value for each entry, and the value is not `ACTIVE`. -/
theorem versionBitsStateInIndex_not_active {index : HeaderIndex} (wf : WellFormed .mainnet index)
    (hq : QuietIndex index) (dep : Deployment) {hash : Hash256} {prev : IndexEntry}
    (hl : index.lookup hash = some prev) :
    ∃ s, versionBitsStateInIndex dep index prev = some s ∧ s ≠ .active := by
  obtain ⟨hlen, hmem⟩ := versionWalk_quiet wf hq prev.height hash prev hl rfl
  unfold versionBitsStateInIndex
  simp only [hlen, ↓reduceIte]
  refine ⟨_, rfl, (walk_notLockedIn dep _ (by decide) _ ?_).ne_active⟩
  refine chainBoundaries_conditionCount_zero_of_quiet _ dep fun e he => hmem e ?_ dep
  exact List.mem_reverse.mp (List.mem_of_mem_take he)

/-- On a well-formed quiet index, the bounded walk with the empty cache has a value for each entry, and the value is not `ACTIVE`. -/
theorem versionBitsStateBounded_not_active {index : HeaderIndex} (wf : WellFormed .mainnet index)
    (hq : QuietIndex index) (dep : Deployment) {hash : Hash256} {prev : IndexEntry}
    (hl : index.lookup hash = some prev) :
    ∃ s, versionBitsStateBounded dep index [] hash prev = some s ∧ s ≠ .active := by
  rw [versionBitsStateBounded_eq_full_of_rooted wf hq.rooted dep hl]
  exact versionBitsStateInIndex_not_active wf hq dep hl

/-- In a well-formed quiet index, `ancestorHashAt` has a value at each height up to the height of the entry. -/
theorem ancestorHashAt_isSome {index : HeaderIndex} (wf : WellFormed .mainnet index) (hq : QuietIndex index)
    (height : Nat) : ∀ (fuel : Nat) (hash : Hash256) (entry : IndexEntry), index.lookup hash = some entry →
      entry.height < fuel → height ≤ entry.height → ancestorHashAt index fuel hash entry height ≠ none
  | 0, _, _, _, hf, _ => by omega
  | fuel + 1, hash, entry, hl, hf, hh => by
    rw [ancestorHashAt]
    split
    · simp
    · rename_i hne
      split
      · omega
      · cases hp : entry.prev with
        | none => have := hq.rooted hash entry hl hp; omega
        | some p =>
          obtain ⟨_, parent, hpl, hheight⟩ := wf.prevLink hash entry p hl hp
          simp only [hpl]
          exact ancestorHashAt_isSome wf hq height fuel p parent hpl (by omega) (by omega)

/--
On a well-formed quiet index, with no supplied version-bits state, `chainContext` has a value for every header, and neither CSV nor SegWit is active in it.
-/
theorem chainContext_inactive {index : HeaderIndex} (wf : WellFormed .mainnet index) (hq : QuietIndex index)
    (adjustedTime : Int64) (checkpointsEnabled : Bool) (header : PureBlockHeader) :
    ∃ ctx, chainContext adjustedTime checkpointsEnabled index .empty header = .ok ctx ∧
      ctx.csvActive = false ∧ ctx.segwitActive = false := by
  unfold chainContext
  cases hl : index.lookup header.hashPrevBlock with
  | none => exact ⟨_, rfl, rfl, rfl⟩
  | some prev =>
    obtain ⟨csv, hcsv, hcsvne⟩ := versionBitsStateBounded_not_active wf hq csvDeployment hl
    obtain ⟨seg, hseg, hsegne⟩ := versionBitsStateBounded_not_active wf hq segwitDeployment hl
    have hanc := ancestorHashAt_isSome wf hq bip34Height (prev.height + 1) _ prev hl (by omega)
    simp only [VersionBitsCache.empty, hcsv, hseg]
    split
    · rename_i hc
      exact absurd hc.2 (hanc hc.1)
    · exact ⟨_, rfl, by cases csv <;> first | rfl | exact absurd rfl hcsvne,
        by cases seg <;> first | rfl | exact absurd rfl hsegne⟩

/--
The conditions that the index of a chain from the genesis block keeps.
The index is well formed and quiet, and it has an entry under the hash of the mainnet genesis block.
-/
structure GenesisRooted (index : HeaderIndex) : Prop where
  /-- The index is well formed. -/
  wf : WellFormed .mainnet index
  /-- The index is quiet. -/
  quiet : QuietIndex index
  /-- The index has the genesis entry. -/
  genesis : ∀ hash, some hash = genesisHash? .mainnet → ∃ entry, index.lookup hash = some entry

/-- The index of an accepted step is `addToBlockIndex` of the index before, and it is well formed when that index is. -/
theorem validateChainStep_ok_index {verify : SignatureVerifier} {fCheckPOW fCheckMerkleRoot : Bool}
    {adjustedTime : Int64} {checkpointsEnabled : Bool} {st st' : ChainState} {b : Block}
    (h : validateChainStep verify fCheckPOW fCheckMerkleRoot adjustedTime checkpointsEnabled st b = .ok st') :
    st'.index = addToBlockIndex st.index b.header.pure ∧
      (WellFormed .mainnet st.index → WellFormed .mainnet st'.index) := by
  obtain ⟨_, _, _, hacc, _⟩ := validateChainStep_ok_iff.mp h
  have h1 := accept_ok_index ⟨.mainnet, adjustedTime, checkpointsEnabled⟩ st.index b.header
    b.header.pure.getHash (by rw [hacc])
  have h2 := wellFormed_preserved ⟨.mainnet, adjustedTime, checkpointsEnabled⟩ st.index b.header
  rw [hacc] at h1 h2
  exact ⟨h1, h2⟩

/--
The first step of a chain, for a block of version 1, gives a genesis-rooted index.
The state before the step has an empty index and no tip, as `ChainState.empty` has.
-/
theorem validateChainStep_empty_genesisRooted {verify : SignatureVerifier} {fCheckPOW fCheckMerkleRoot : Bool}
    {adjustedTime : Int64} {checkpointsEnabled : Bool} {st st' : ChainState} {b : Block}
    (hindex0 : st.index = ⟨[], []⟩) (htip : st.tip = none)
    (h : validateChainStep verify fCheckPOW fCheckMerkleRoot adjustedTime checkpointsEnabled st b = .ok st')
    (hversion : b.header.pure.nVersion = 1) : GenesisRooted st'.index := by
  obtain ⟨hindex, hwf⟩ := validateChainStep_ok_index h
  have hl : some b.header.pure.getHash = genesisHash? .mainnet := by
    have := (validateChainStep_ok_iff.mp h).1
    unfold Linked at this
    rw [htip] at this
    exact this
  rw [hindex0] at hindex hwf
  refine ⟨hwf (wellFormed_emptyIndex .mainnet), ?_, ?_⟩
  · rw [hindex]
    exact quietIndex_addToBlockIndex quietIndex_empty _ fun dep =>
      versionBitsCondition_false_of_oneOrTwo _ dep (Or.inl hversion)
  · intro hash hg
    have : hash = b.header.pure.getHash := Option.some.inj (hg.trans hl.symm)
    subst this
    rw [hindex]
    simp [addToBlockIndex, HeaderIndex.lookup, HeaderIndex.insert]

/--
A step keeps a genesis-rooted index genesis-rooted.
A block with a new hash other than the genesis hash passed `checkBlockHeader` in `acceptBlockHeader`, whatever `fCheckPOW` is, so its version signals no deployment.
-/
theorem validateChainStep_genesisRooted {verify : SignatureVerifier} {fCheckPOW fCheckMerkleRoot : Bool}
    {adjustedTime : Int64} {checkpointsEnabled : Bool} {st st' : ChainState} {b : Block}
    (hr : GenesisRooted st.index)
    (h : validateChainStep verify fCheckPOW fCheckMerkleRoot adjustedTime checkpointsEnabled st b = .ok st') :
    GenesisRooted st'.index := by
  obtain ⟨hindex, hwf⟩ := validateChainStep_ok_index h
  refine ⟨hwf hr.wf, ?_, ?_⟩
  · rw [hindex]
    by_cases hg : some b.header.pure.getHash = genesisHash? .mainnet
    · obtain ⟨entry, hentry⟩ := hr.genesis _ hg
      have : addToBlockIndex st.index b.header.pure = st.index := by simp [addToBlockIndex, hentry]
      rw [this]
      exact hr.quiet
    · cases hk : st.index.lookup b.header.pure.getHash with
      | some entry =>
        have : addToBlockIndex st.index b.header.pure = st.index := by simp [addToBlockIndex, hk]
        rw [this]
        exact hr.quiet
      | none =>
        obtain ⟨_, _, _, hacc, _⟩ := validateChainStep_ok_iff.mp h
        have hheader := ((accept_eq_ok_iff ⟨.mainnet, adjustedTime, checkpointsEnabled⟩ st.index b.header
          hr.wf (fun heq => hg heq.symm) hk).mp (by rw [hacc])).1
        exact quietIndex_addToBlockIndex hr.quiet _ fun dep =>
          versionBitsCondition_false_of_checkBlockHeader b.header dep hheader
  · intro hash hg
    obtain ⟨entry, hentry⟩ := hr.genesis hash hg
    rw [hindex]
    exact ⟨entry, addToBlockIndex_lookup_of_some hentry⟩

/-- A chain keeps a genesis-rooted index genesis-rooted. -/
theorem validateChain_genesisRooted {verify : SignatureVerifier} {fCheckPOW fCheckMerkleRoot : Bool}
    {adjustedTime : Int64} {checkpointsEnabled : Bool} :
    ∀ {blocks : List Block} {position : Nat} {st st' : ChainState}, GenesisRooted st.index →
      validateChain verify fCheckPOW fCheckMerkleRoot adjustedTime checkpointsEnabled position st blocks
        = .ok st' → GenesisRooted st'.index
  | [], _, _, _, hr, h => by
    simp only [validateChain, Except.ok.injEq] at h
    subst h
    exact hr
  | b :: rest, _, _, _, hr, h => by
    unfold validateChain at h
    split at h
    · cases h
    · rename_i st1 hstep
      exact validateChain_genesisRooted (validateChainStep_genesisRooted hr hstep) h

/-- A step keeps the supplied version-bits states. -/
theorem validateChainStep_ok_versionBits {verify : SignatureVerifier} {fCheckPOW fCheckMerkleRoot : Bool}
    {adjustedTime : Int64} {checkpointsEnabled : Bool} {st st' : ChainState} {b : Block}
    (h : validateChainStep verify fCheckPOW fCheckMerkleRoot adjustedTime checkpointsEnabled st b = .ok st') :
    st'.versionBits = st.versionBits := by
  obtain ⟨_, _, _, _, _, _, _, _, hvb⟩ := validateChainStep_ok_iff.mp h
  exact hvb

/-- A chain keeps the supplied version-bits states. -/
theorem validateChain_ok_versionBits {verify : SignatureVerifier} {fCheckPOW fCheckMerkleRoot : Bool}
    {adjustedTime : Int64} {checkpointsEnabled : Bool} :
    ∀ {blocks : List Block} {position : Nat} {st st' : ChainState},
      validateChain verify fCheckPOW fCheckMerkleRoot adjustedTime checkpointsEnabled position st blocks
        = .ok st' → st'.versionBits = st.versionBits
  | [], _, _, _, h => by
    simp only [validateChain, Except.ok.injEq] at h
    subst h
    rfl
  | b :: rest, _, _, _, h => by
    unfold validateChain at h
    split at h
    · cases h
    · rename_i st1 hstep
      rw [validateChain_ok_versionBits h, validateChainStep_ok_versionBits hstep]

/-- `validateChain_genesis_inactive` for a start state with an empty index, no tip and no supplied version-bits state. -/
theorem validateChain_inactive_of_empty (verify : SignatureVerifier) (fCheckPOW fCheckMerkleRoot : Bool)
    (adjustedTime : Int64) (checkpointsEnabled : Bool) (genesis : Block) (blocks : List Block)
    (st0 st : ChainState) (hindex0 : st0.index = ⟨[], []⟩) (htip : st0.tip = none)
    (hcache : st0.versionBits = .empty)
    (hversion : genesis.header.pure.nVersion = 1)
    (h : validateChain verify fCheckPOW fCheckMerkleRoot adjustedTime checkpointsEnabled 0 st0
      (genesis :: blocks) = .ok st)
    (header : PureBlockHeader) :
    ∃ ctx, chainContext adjustedTime checkpointsEnabled st.index st.versionBits header = .ok ctx ∧
      ctx.csvActive = false ∧ ctx.segwitActive = false := by
  rw [validateChain_ok_versionBits h, hcache]
  unfold validateChain at h
  split at h
  · cases h
  · rename_i st1 hstep
    have hr := validateChain_genesisRooted
      (validateChainStep_empty_genesisRooted hindex0 htip hstep hversion) h
    exact chainContext_inactive hr.wf hr.quiet adjustedTime checkpointsEnabled header

/--
On a chain from the genesis block, neither CSV nor SegWit is active.

Suppose that `validateChain` accepts `genesis :: blocks` from `ChainState.empty` with the state `st`, and that the header of `genesis` has version 1.
Then `chainContext` has a value on the index and the supplied version-bits states of `st` for every header, and that context has `csvActive = false` and `segwitActive = false`.
The state `st` has no supplied version-bits state, as `ChainState.empty` has none and no step adds one.
So no next block gets an active state, whatever its header is.

The first block of a chain from `ChainState.empty` has the hash of the mainnet genesis block, or the step returns `notLinked`.
The version is a hypothesis, because the step tests the hash alone.
A hash does not give the fields of its header without an assumption about SHA-256.
The header of the real genesis block has version 1.

The proof follows `csv_never_lockedIn`, with its lemmas `walk_notLockedIn` and `versionBitsCondition_false_of_checkBlockHeader`.
It does not cite that theorem, which takes full headers that all passed `checkBlockHeader`.
The index keeps pure headers, and no step runs `checkBlockHeader` on a block with the genesis hash.
Each other entry of the index comes from a block that passed `checkBlockHeader` in `acceptBlockHeader`, so the theorem holds for both values of `fCheckPOW`.

The states of the context are those of `versionBitsStateBounded`, which is the full walk `versionBitsStateInIndex` on such an index (`versionBitsStateBounded_eq_full_of_rooted`).
The theorem holds whatever the times of the blocks are.
It says nothing about a chain above an anchor, whose index is supplied.
-/
@[theorem_tag property]
theorem validateChain_genesis_inactive (verify : SignatureVerifier) (fCheckPOW fCheckMerkleRoot : Bool)
    (adjustedTime : Int64) (checkpointsEnabled : Bool) (genesis : Block) (blocks : List Block)
    (st : ChainState) (hversion : genesis.header.pure.nVersion = 1)
    (h : validateChain verify fCheckPOW fCheckMerkleRoot adjustedTime checkpointsEnabled 0 .empty
      (genesis :: blocks) = .ok st)
    (header : PureBlockHeader) :
    ∃ ctx, chainContext adjustedTime checkpointsEnabled st.index st.versionBits header = .ok ctx ∧
      ctx.csvActive = false ∧ ctx.segwitActive = false := by
  exact validateChain_inactive_of_empty verify fCheckPOW fCheckMerkleRoot adjustedTime checkpointsEnabled genesis blocks
    .empty st rfl rfl rfl hversion h header

/--
`validateChain_genesis_inactive` for the blocks of the chain itself.
Suppose that `validateChain` accepts `genesis :: blocks` from `ChainState.empty`, and that the header of `genesis` has version 1.
Let `b` be the block at position `i`.
Then the step of `b` ran on a state `before` whose derived context has `csvActive = false` and `segwitActive = false`.
That context is the one that `validateBlock` took for `b`, by `validateChainStep_ok_iff`.
-/
@[theorem_tag property]
theorem validateChain_ok_inactive (verify : SignatureVerifier) (fCheckPOW fCheckMerkleRoot : Bool)
    (adjustedTime : Int64) (checkpointsEnabled : Bool) (genesis : Block) (blocks : List Block)
    (st : ChainState) (hversion : genesis.header.pure.nVersion = 1)
    (h : validateChain verify fCheckPOW fCheckMerkleRoot adjustedTime checkpointsEnabled 0 .empty
      (genesis :: blocks) = .ok st)
    (i : Nat) (b : Block) (hb : (genesis :: blocks)[i]? = some b) :
    ∃ (before after : ChainState) (ctx : ValidateContext),
      validateChain verify fCheckPOW fCheckMerkleRoot adjustedTime checkpointsEnabled 0 .empty
        ((genesis :: blocks).take i) = .ok before ∧
      validateChainStep verify fCheckPOW fCheckMerkleRoot adjustedTime checkpointsEnabled before b = .ok after ∧
      chainContext adjustedTime checkpointsEnabled before.index before.versionBits b.header.pure = .ok ctx ∧
      ctx.csvActive = false ∧ ctx.segwitActive = false := by
  obtain ⟨before, after, hbefore, hstep, _⟩ := validateChain_ok_steps h i b hb
  cases i with
  | zero =>
    have hempty : before = .empty := by
      simp only [List.take_zero, validateChain, Except.ok.injEq] at hbefore
      exact hbefore.symm
    obtain ⟨ctx, hctx, h1, h2⟩ := chainContext_inactive (wellFormed_emptyIndex .mainnet) quietIndex_empty
      adjustedTime checkpointsEnabled b.header.pure
    exact ⟨before, after, ctx, hbefore, hstep, by rw [hempty]; exact hctx, h1, h2⟩
  | succ j =>
    obtain ⟨ctx, hctx, h1, h2⟩ := validateChain_genesis_inactive verify fCheckPOW fCheckMerkleRoot adjustedTime
      checkpointsEnabled genesis (blocks.take j) before hversion (by simpa using hbefore) b.header.pure
    exact ⟨before, after, ctx, hbefore, hstep, hctx, h1, h2⟩

end DogeLib.Block
