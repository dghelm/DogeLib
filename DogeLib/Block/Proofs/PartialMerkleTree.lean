module

public import DogeLib.Block.PartialMerkleTree
public import DogeLib.Block.Proofs.AuxPow

/-!
# Properties of the partial Merkle tree: the codec

The theorems are the laws of the reader and the writer of `PartialMerkleTree` (design record 0015, stage 7).
They hold for every tree and every input, with the stated bounds.

- `bytesOfBits_bitsOfBytes`: the flag bytes of the bits of a list of bytes are that list.
- `bitsOfBytes_bytesOfBits`: the bits of the flag bytes of a list of bits are the bits, with clear bits up to a whole byte.
- `PartialMerkleTree.read_eq`: the reader is `readTreeFields`, the reader of the three fields, with the flag bytes as bits.
- `PartialMerkleTree.encode_read`: a successful read consumed exactly the encoding of the tree that it returns.
- `PartialMerkleTree.read_encode`: the reader returns the tree of an encoding, with its bits padded to a whole byte.
  The tree has at most `MAX_SIZE` hashes and flag bytes.
- `PartialMerkleTree.build_count`: a built tree has the number of transaction IDs as its count.

The module has no theorem about `extractMatches`.
The four targets of section 10 of the record for the partial Merkle tree are not proved here.
-/

@[expose] public section
namespace DogeLib.Block
open DogeLib.Serialization
open DogeLib.Transaction
open CompactSize (ReadError)

/-! ## Flag bits and flag bytes -/

/-- A byte has eight bits. -/
theorem bitsOfByte_length (b : UInt8) : (bitsOfByte b).length = 8 := by
  simp [bitsOfByte]

/-- A list of bytes has eight bits for each byte. -/
theorem bitsOfBytes_length (bytes : List UInt8) : (bitsOfBytes bytes).length = 8 * bytes.length := by
  induction bytes with
  | nil => rfl
  | cons b rest ih =>
    simp only [bitsOfBytes, List.flatMap_cons, List.length_append, bitsOfByte_length] at ih ⊢
    rw [ih, List.length_cons]
    omega

/-- A list of bits has `(bits.length + 7) / 8` flag bytes. -/
theorem bytesOfBits_length (bits : List Bool) : (bytesOfBits bits).length = (bits.length + 7) / 8 := by
  simp [bytesOfBits]

/-- The byte of the bits of each of the 256 bytes is that byte. -/
private theorem byteOfBits_bitsOfByte_fin :
    ∀ n : Fin 256, byteOfBits (bitsOfByte (UInt8.ofNat n.val)) = UInt8.ofNat n.val := by
  decide +kernel

/-- For every byte, the byte of its eight bits is that byte. -/
theorem byteOfBits_bitsOfByte (b : UInt8) : byteOfBits (bitsOfByte b) = b := by
  have h := byteOfBits_bitsOfByte_fin ⟨b.toNat, b.toNat_lt⟩
  simpa using h

/-- `byteOfBits` reads the first eight bits only. -/
theorem byteOfBits_append (xs rest : List Bool) (eight : xs.length = 8) :
    byteOfBits (xs ++ rest) = byteOfBits xs := by
  have range : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  match xs, eight with
  | [_, _, _, _, _, _, _, _], _ => simp [byteOfBits, range]

/-- The flag bytes of the bits of a byte, followed by other bits, start with that byte. -/
theorem bytesOfBits_bitsOfByte_append (b : UInt8) (rest : List Bool) :
    bytesOfBits (bitsOfByte b ++ rest) = b :: bytesOfBits rest := by
  have len := bitsOfByte_length b
  unfold bytesOfBits
  rw [List.length_append, len, show (8 + rest.length + 7) / 8 = (rest.length + 7) / 8 + 1 by omega,
    List.range_succ_eq_map, List.map_cons, List.map_map]
  have head : byteOfBits (List.drop (8 * 0) (bitsOfByte b ++ rest)) = b := by
    simp [byteOfBits_append _ _ len, byteOfBits_bitsOfByte]
  rw [head, List.cons.injEq]
  refine ⟨rfl, List.map_congr_left fun k _ => ?_⟩
  simp only [Function.comp_apply]
  rw [show 8 * (k + 1) = (bitsOfByte b).length + 8 * k by omega, List.drop_length_add_append]

/-- For every list of bytes, the flag bytes of its bits are the list. So Core's writer undoes Core's reader on the flag bytes. -/
theorem bytesOfBits_bitsOfBytes (bytes : List UInt8) : bytesOfBits (bitsOfBytes bytes) = bytes := by
  induction bytes with
  | nil => rfl
  | cons b rest ih =>
    have step : bitsOfBytes (b :: rest) = bitsOfByte b ++ bitsOfBytes rest := by simp [bitsOfBytes]
    rw [step, bytesOfBits_bitsOfByte_append, ih]

/-- For each list of eight bits, the bits of its byte are the list. -/
private theorem bitsOfByte_byteOfBits_eight :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      bitsOfByte (byteOfBits [b0, b1, b2, b3, b4, b5, b6, b7]) = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  decide +kernel

/-- For every list of bits, the bits of its first byte are its first eight bits, and a missing bit is clear. -/
theorem bitsOfByte_byteOfBits (bits : List Bool) :
    bitsOfByte (byteOfBits bits) = (List.range 8).map fun i => bits.getD i false := by
  have range : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  have same : byteOfBits bits = byteOfBits ((List.range 8).map fun i => bits.getD i false) := by
    simp [byteOfBits, range]
  rw [same, range]
  exact bitsOfByte_byteOfBits_eight _ _ _ _ _ _ _ _

/--
For every list of bits, the bits of its flag bytes are the list, followed by clear bits up to a whole byte.
The result has `8 * ((bits.length + 7) / 8)` bits, and bit `i` is bit `i` of the list, or clear at and above its length.
So Core's reader gives a tree with padded bits for the encoding of a tree whose number of bits is not a multiple of 8.
-/
theorem bitsOfBytes_bytesOfBits (bits : List Bool) :
    bitsOfBytes (bytesOfBits bits) =
      (List.range (8 * ((bits.length + 7) / 8))).map fun i => bits.getD i false := by
  unfold bytesOfBits
  generalize (bits.length + 7) / 8 = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton]
    have step : ∀ xs ys : List UInt8, bitsOfBytes (xs ++ ys) = bitsOfBytes xs ++ bitsOfBytes ys := by
      intro xs ys; simp [bitsOfBytes]
    rw [step, ih, show 8 * (n + 1) = 8 * n + 8 by omega, List.range_add, List.map_append, List.map_map]
    congr 1
    simp only [bitsOfBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, bitsOfByte_byteOfBits]
    apply List.map_congr_left
    intro i _
    simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-! ## The reader and the writer -/

/-- Core's read of the three serialized fields: the count, the vector of hashes and the vector of flag bytes. -/
def readTreeFields :
    List UInt8 → Except ReadError ((UInt32 × CountedList Hash256 × CountedList UInt8) × List UInt8) :=
  readPair readFixed (readPair readHashes CountedList.decodeBoundedBytes)

/-- The reader of the three fields agrees with their codec, for vectors within `MAX_SIZE`. -/
theorem readTreeFields_agrees :
    ReaderAgrees (inferInstance : Codec (UInt32 × CountedList Hash256 × CountedList UInt8)) readTreeFields
      (fun fields => fields.2.1.val.length ≤ 0x02000000 ∧ fields.2.2.val.length ≤ 0x02000000) :=
  (readPair_agrees (readFixed_agrees (α := UInt32))
    (readPair_agrees readHashes_agrees CountedList.decodeBoundedBytes_agrees)).congr (fun _ => by simp)

/-- The tree of the three serialized fields: the flag bytes become eight bits each. -/
def PartialMerkleTree.ofFields (fields : UInt32 × CountedList Hash256 × CountedList UInt8) :
    PartialMerkleTree :=
  ⟨fields.1, fields.2.1.val, bitsOfBytes fields.2.2.val⟩

/-- For every input, `PartialMerkleTree.read` is `readTreeFields` with the result as a tree. -/
theorem PartialMerkleTree.read_eq (bs : List UInt8) :
    PartialMerkleTree.read bs =
      match readTreeFields bs with
      | .error e => .error e
      | .ok (fields, rest) => .ok (PartialMerkleTree.ofFields fields, rest) := by
  unfold PartialMerkleTree.read readTreeFields readPair
  cases readFixed (α := UInt32) bs with
  | error e => rfl
  | ok p =>
    obtain ⟨count, rest⟩ := p
    simp only
    cases readHashes rest with
    | error e => rfl
    | ok q =>
      obtain ⟨hashes, rest'⟩ := q
      simp only
      cases CountedList.decodeBoundedBytes rest' with
      | error e => rfl
      | ok r => rfl

/-- The encoding of the tree of three fields is the encoding of the fields. -/
theorem PartialMerkleTree.encode_ofFields (fields : UInt32 × CountedList Hash256 × CountedList UInt8) :
    (PartialMerkleTree.ofFields fields).encode = Codec.encode fields := by
  obtain ⟨count, hashes, bytes⟩ := fields
  simp only [PartialMerkleTree.encode, PartialMerkleTree.ofFields, bytesOfBits_bitsOfBytes]
  show _ = Codec.encode count ++ (CountedList.encode hashes ++ CountedList.encode bytes)
  simp [CountedList.encode, CountedList.encodeElems_uint8]

/--
For all bytes `bs`, if `PartialMerkleTree.read bs` returns the tree `t` and the remainder `rest`, then `bs` is `t.encode ++ rest`.
So the reader accepts one encoding of each tree that it returns, and the read consumed exactly that encoding.
-/
theorem PartialMerkleTree.encode_read (bs : List UInt8) (t : PartialMerkleTree) (rest : List UInt8)
    (read : PartialMerkleTree.read bs = .ok (t, rest)) : bs = t.encode ++ rest := by
  rw [PartialMerkleTree.read_eq] at read
  cases fieldsRead : readTreeFields bs with
  | error e => rw [fieldsRead] at read; cases read
  | ok p =>
    obtain ⟨fields, rest'⟩ := p
    rw [fieldsRead] at read
    simp only [Except.ok.injEq, Prod.mk.injEq] at read
    obtain ⟨rfl, rfl⟩ := read
    rw [PartialMerkleTree.encode_ofFields]
    exact LawfulCodec.decode_canonical bs fields rest' ((readTreeFields_agrees bs fields rest').mp fieldsRead).1

/--
The round trip of the reader after the writer.
Let the tree `t` have at most `MAX_SIZE` hashes and at most `MAX_SIZE` flag bytes.
Then for all bytes `rest`, the reader returns `rest` and the tree with the count and the hashes of `t`.
Its bits are the bits of the flag bytes of `t`: the bits of `t`, then clear bits up to a whole byte (`bitsOfBytes_bytesOfBits`).
-/
theorem PartialMerkleTree.read_encode (t : PartialMerkleTree) (hashes : t.hashes.length ≤ 0x02000000)
    (flags : (bytesOfBits t.bits).length ≤ 0x02000000) (rest : List UInt8) :
    PartialMerkleTree.read (t.encode ++ rest) =
      .ok (⟨t.count, t.hashes, bitsOfBytes (bytesOfBits t.bits)⟩, rest) := by
  let fields : UInt32 × CountedList Hash256 × CountedList UInt8 :=
    (t.count, ⟨t.hashes, by omega⟩, ⟨bytesOfBits t.bits, by omega⟩)
  have encoded : t.encode = Codec.encode fields := by
    show _ = Codec.encode t.count ++ (CountedList.encode _ ++ CountedList.encode _)
    simp [PartialMerkleTree.encode, CountedList.encode, CountedList.encodeElems_uint8, fields]
  have fieldsRead : readTreeFields (Codec.encode fields ++ rest) = .ok (fields, rest) :=
    (readTreeFields_agrees _ fields rest).mpr ⟨LawfulCodec.decode_encode fields rest, hashes, flags⟩
  rw [PartialMerkleTree.read_eq, encoded, fieldsRead]
  rfl

/-! ## The builder -/

/--
Let `PartialMerkleTree.build` return the tree `t` for the transaction IDs `txids` and a mask.
Then the list is not empty, it has at most 2^30 entries, and the count of `t` is its length.
-/
theorem PartialMerkleTree.build_count (txids : List Hash256) (mask : List Bool) (t : PartialMerkleTree)
    (built : PartialMerkleTree.build txids mask = .ok t) :
    txids ≠ [] ∧ txids.length ≤ 2 ^ 30 ∧ t.count.toNat = txids.length := by
  unfold PartialMerkleTree.build at built
  split at built
  · cases built
  · next nonEmpty =>
    split at built
    · cases built
    · next bound =>
      split at built
      · cases built
      · simp only [Except.ok.injEq] at built
        subst built
        have le : txids.length ≤ 2 ^ 30 := by simpa [maxBuildLeaves] using bound
        refine ⟨by simpa using nonEmpty, le, ?_⟩
        simp only [UInt32.toNat_ofNat']
        exact Nat.mod_eq_of_lt (by omega)

end DogeLib.Block
