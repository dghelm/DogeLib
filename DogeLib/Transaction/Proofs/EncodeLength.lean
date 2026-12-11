module

public import DogeLib.Serialization.Proofs.Bytes
public import DogeLib.Serialization.Proofs.CompactSize
public import DogeLib.Serialization.Proofs.CountedList
public import DogeLib.Transaction.Serialization

/-!
# Proofs: the length of the base serialization of a transaction

Design record 0017, section 3.2, counts the bytes of a base serialization from Core's code (SOURCES.md, D4 and D1).
This module states that count for `Codec.encode` of a `Transaction`.

- `compactSizeLength`: the number of bytes of the canonical CompactSize encoding of a number, as Core's `GetSizeOfCompactSize` gives it (D1, lines 209 to 215).
- `CompactSize.encode_length`: `CompactSize.encode n` has `compactSizeLength n.toNat` bytes.
- `Script.encodedLength`, `TxIn.encodedLength` and `TxOut.encodedLength`: the number of bytes of a script with its length prefix, of an input and of an output.
- `Transaction.encode_length`: the target `encode_length` of the record. The base serialization has 8 bytes for the version and the lock time, and the CompactSize of each count. It also has the bytes of each input and each output.
- `Transaction.encode_length_eq_64_iff`: the target `encode_length_eq_64_iff` of the record. Take a transaction with at least one input and at least one output. Its base serialization has 64 bytes exactly when it has one input, one output, and scripts whose lengths have the sum 4.

The second hypothesis of the last theorem is needed.
A transaction without inputs and with six outputs that have empty scripts has 64 bytes too.
Core's `CheckTransaction` rejects a transaction without inputs or without outputs (D106, lines 530 to 533), and `checkTransaction` does the same.

The theorems are about the codec `instCodecTransaction`.
They do not say that Core's serializer writes the same bytes.
-/

@[expose] public section

namespace DogeLib.Serialization.CompactSize

/--
The number of bytes of the canonical CompactSize encoding of `n`: 1 below 253, 3 below 2^16, 5 below 2^32, and 9 otherwise.
Core's `GetSizeOfCompactSize` gives the same four cases (SOURCES.md, D1, lines 209 to 215).
-/
def compactSizeLength (n : Nat) : Nat :=
  if n < 253 then 1 else if n < 2 ^ 16 then 3 else if n < 2 ^ 32 then 5 else 9

/-- For every `n`, `compactSizeLength n` is at least 1. -/
theorem one_le_compactSizeLength (n : Nat) : 1 ≤ compactSizeLength n := by
  unfold compactSizeLength
  repeat' split
  all_goals omega

/-- For every `n` below 253, `compactSizeLength n` is 1. -/
theorem compactSizeLength_of_lt {n : Nat} (h : n < 253) : compactSizeLength n = 1 := by
  simp [compactSizeLength, h]

/-- For every `n` of at least 253, `compactSizeLength n` is at least 3. -/
theorem three_le_compactSizeLength {n : Nat} (h : 253 ≤ n) : 3 ≤ compactSizeLength n := by
  unfold compactSizeLength
  repeat' split
  all_goals omega

/-- For every `n : UInt64`, the canonical encoding `encode n` has `compactSizeLength n.toNat` bytes. -/
theorem encode_length (n : UInt64) : (encode n).length = compactSizeLength n.toNat := by
  have e253 : (253 : UInt64).toNat = 253 := rfl
  have e16 : ((2 : UInt64) ^ 16).toNat = 2 ^ 16 := rfl
  have e32 : ((2 : UInt64) ^ 32).toNat = 2 ^ 32 := rfl
  unfold encode compactSizeLength
  by_cases h1 : n < 253
  · have : n.toNat < 253 := e253 ▸ UInt64.lt_iff_toNat_lt.mp h1
    simp [h1, this]
  · have n1 : ¬ n.toNat < 253 := fun h => h1 (UInt64.lt_iff_toNat_lt.mpr (e253 ▸ h))
    by_cases h2 : n < 2 ^ 16
    · have : n.toNat < 2 ^ 16 := e16 ▸ UInt64.lt_iff_toNat_lt.mp h2
      simp [h1, h2, n1, this, encodeFixedWidth_length]
    · have n2 : ¬ n.toNat < 2 ^ 16 := fun h => h2 (UInt64.lt_iff_toNat_lt.mpr (e16 ▸ h))
      by_cases h3 : n < 2 ^ 32
      · have : n.toNat < 2 ^ 32 := e32 ▸ UInt64.lt_iff_toNat_lt.mp h3
        simp [h1, h2, h3, n1, n2, this, encodeFixedWidth_length]
      · have n3 : ¬ n.toNat < 2 ^ 32 := fun h => h3 (UInt64.lt_iff_toNat_lt.mpr (e32 ▸ h))
        simp [h1, h2, h3, n1, n2, n3, encodeFixedWidth_length]

end DogeLib.Serialization.CompactSize

namespace DogeLib.Transaction

open DogeLib.Serialization
open DogeLib.Serialization.CompactSize (compactSizeLength)

/-- The number of bytes of a script in a serialization: the CompactSize of its length, then its bytes. -/
def Script.encodedLength (s : Script) : Nat := compactSizeLength s.bytes.val.length + s.bytes.val.length

/-- The number of bytes of an input: 36 for the outpoint, the script with its length, and 4 for the sequence. -/
def TxIn.encodedLength (i : TxIn) : Nat := 40 + i.scriptSig.encodedLength

/-- The number of bytes of an output: 8 for the value, and the script with its length. -/
def TxOut.encodedLength (o : TxOut) : Nat := 8 + o.scriptPubKey.encodedLength

/-- A `UInt32` has an encoding of 4 bytes. -/
theorem encode_uint32_length (x : UInt32) : (Codec.encode x).length = 4 :=
  encodeBitVecLE_length 4 _

/-- A `UInt64` has an encoding of 8 bytes. -/
theorem encode_uint64_length (x : UInt64) : (Codec.encode x).length = 8 :=
  encodeBitVecLE_length 8 _

/-- For every script, `Codec.encode` has `Script.encodedLength` bytes. -/
theorem Script.encode_length (s : Script) : (Codec.encode s).length = s.encodedLength := by
  show (CompactSize.encode (UInt64.ofNat s.bytes.val.length) ++ CountedList.encodeElems s.bytes.val).length = _
  rw [List.length_append, CompactSize.encode_length, CountedList.encodeElems_uint8, Script.encodedLength]
  have : (UInt64.ofNat s.bytes.val.length).toNat = s.bytes.val.length := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt s.bytes.property
  rw [this]

/-- For every outpoint, `Codec.encode` has 36 bytes. -/
theorem OutPoint.encode_length (o : OutPoint) : (Codec.encode o).length = 36 := by
  show (Codec.encode o.hash ++ Codec.encode o.n).length = 36
  rw [List.length_append, Bytes.encode_length, encode_uint32_length]

/-- For every input, `Codec.encode` has `TxIn.encodedLength` bytes. -/
theorem TxIn.encode_length (i : TxIn) : (Codec.encode i).length = i.encodedLength := by
  show (Codec.encode i.prevout ++ (Codec.encode i.scriptSig ++ Codec.encode i.sequence)).length = _
  rw [List.length_append, List.length_append, OutPoint.encode_length, Script.encode_length, encode_uint32_length,
    TxIn.encodedLength]
  omega

/-- For every output, `Codec.encode` has `TxOut.encodedLength` bytes. -/
theorem TxOut.encode_length (o : TxOut) : (Codec.encode o).length = o.encodedLength := by
  show (Codec.encode o.value ++ Codec.encode o.scriptPubKey).length = _
  rw [List.length_append, encode_uint64_length, Script.encode_length, TxOut.encodedLength]

/-- The encodings of a list of inputs, one after the other, have the sum of the lengths of the inputs. -/
theorem encodeElems_txIn_length : ∀ l : List TxIn,
    (CountedList.encodeElems l).length = (l.map TxIn.encodedLength).sum
  | [] => rfl
  | i :: l => by
    simp only [CountedList.encodeElems, List.length_append, TxIn.encode_length, encodeElems_txIn_length l,
      List.map_cons, List.sum_cons]

/-- The encodings of a list of outputs, one after the other, have the sum of the lengths of the outputs. -/
theorem encodeElems_txOut_length : ∀ l : List TxOut,
    (CountedList.encodeElems l).length = (l.map TxOut.encodedLength).sum
  | [] => rfl
  | o :: l => by
    simp only [CountedList.encodeElems, List.length_append, TxOut.encode_length, encodeElems_txOut_length l,
      List.map_cons, List.sum_cons]

/--
The target `encode_length` of design record 0017, section 9.2.
For every transaction, the base serialization has the sum of these numbers of bytes:

- 8 for the version and the lock time.
- The CompactSize of the number of inputs, and the bytes of each input.
- The CompactSize of the number of outputs, and the bytes of each output.
-/
theorem Transaction.encode_length (tx : Transaction) :
    (Codec.encode tx).length =
      8 + compactSizeLength tx.inputs.val.length + (tx.inputs.val.map TxIn.encodedLength).sum +
        compactSizeLength tx.outputs.val.length + (tx.outputs.val.map TxOut.encodedLength).sum := by
  show (Codec.encode tx.version ++
    ((CompactSize.encode (UInt64.ofNat tx.inputs.val.length) ++ CountedList.encodeElems tx.inputs.val) ++
      ((CompactSize.encode (UInt64.ofNat tx.outputs.val.length) ++ CountedList.encodeElems tx.outputs.val) ++
        Codec.encode tx.lockTime))).length = _
  have hi : (UInt64.ofNat tx.inputs.val.length).toNat = tx.inputs.val.length := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt tx.inputs.property
  have ho : (UInt64.ofNat tx.outputs.val.length).toNat = tx.outputs.val.length := by
    rw [UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt tx.outputs.property
  simp only [List.length_append, encode_uint32_length, CompactSize.encode_length, hi, ho,
    encodeElems_txIn_length, encodeElems_txOut_length]
  omega

/-- For every input, `TxIn.encodedLength` is at least 41. -/
theorem TxIn.le_encodedLength (i : TxIn) : 41 ≤ i.encodedLength := by
  have := CompactSize.one_le_compactSizeLength i.scriptSig.bytes.val.length
  simp only [TxIn.encodedLength, Script.encodedLength]
  omega

/-- For every output, `TxOut.encodedLength` is at least 9. -/
theorem TxOut.le_encodedLength (o : TxOut) : 9 ≤ o.encodedLength := by
  have := CompactSize.one_le_compactSizeLength o.scriptPubKey.bytes.val.length
  simp only [TxOut.encodedLength, Script.encodedLength]
  omega

/--
The target `encode_length_eq_64_iff` of design record 0017, section 9.2.
Let the transaction `tx` have at least one input and at least one output.
Its base serialization has 64 bytes exactly when three conditions hold.
It has one input.
It has one output.
The lengths of the `scriptSig` of the input and of the `scriptPubKey` of the output have the sum 4.

The fixed parts of such a transaction take 60 bytes.
A second input adds at least 41 bytes, and a second output adds at least 9.
-/
theorem Transaction.encode_length_eq_64_iff (tx : Transaction) (hin : tx.inputs.val ≠ [])
    (hout : tx.outputs.val ≠ []) :
    (Codec.encode tx).length = 64 ↔
      ∃ i o, tx.inputs.val = [i] ∧ tx.outputs.val = [o] ∧
        i.scriptSig.bytes.val.length + o.scriptPubKey.bytes.val.length = 4 := by
  rw [Transaction.encode_length]
  constructor
  · intro h
    obtain ⟨i, is, hi⟩ := List.exists_cons_of_ne_nil hin
    obtain ⟨o, os, ho⟩ := List.exists_cons_of_ne_nil hout
    rw [hi, ho] at h
    simp only [List.map_cons, List.sum_cons, List.length_cons] at h
    have c1 := CompactSize.one_le_compactSizeLength (is.length + 1)
    have c2 := CompactSize.one_le_compactSizeLength (os.length + 1)
    have hi41 := i.le_encodedLength
    have ho9 := o.le_encodedLength
    have his : is = [] := by
      cases is with
      | nil => rfl
      | cons i2 is2 =>
        simp only [List.map_cons, List.sum_cons] at h
        have := i2.le_encodedLength
        omega
    have hos : os = [] := by
      cases os with
      | nil => rfl
      | cons o2 os2 =>
        simp only [List.map_cons, List.sum_cons] at h
        have := o2.le_encodedLength
        omega
    subst his hos
    refine ⟨i, o, hi, ho, ?_⟩
    simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.zero_add,
      CompactSize.compactSizeLength_of_lt (show 1 < 253 by omega), TxIn.encodedLength, TxOut.encodedLength,
      Script.encodedLength] at h
    have a1 := CompactSize.one_le_compactSizeLength i.scriptSig.bytes.val.length
    have b1 := CompactSize.one_le_compactSizeLength o.scriptPubKey.bytes.val.length
    have ha : i.scriptSig.bytes.val.length < 253 := by omega
    have hb : o.scriptPubKey.bytes.val.length < 253 := by omega
    rw [CompactSize.compactSizeLength_of_lt ha, CompactSize.compactSizeLength_of_lt hb] at h
    omega
  · rintro ⟨i, o, hi, ho, hsum⟩
    rw [hi, ho]
    have ha : i.scriptSig.bytes.val.length < 253 := by omega
    have hb : o.scriptPubKey.bytes.val.length < 253 := by omega
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil,
      Nat.zero_add, CompactSize.compactSizeLength_of_lt (show 1 < 253 by omega), TxIn.encodedLength,
      TxOut.encodedLength, Script.encodedLength, CompactSize.compactSizeLength_of_lt ha,
      CompactSize.compactSizeLength_of_lt hb]
    omega

end DogeLib.Transaction
