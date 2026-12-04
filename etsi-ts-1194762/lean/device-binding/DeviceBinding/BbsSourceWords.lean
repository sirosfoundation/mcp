-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.FullEnvelopeSourceRows
import DeviceBinding.ConfiguredBbsIssuer

namespace DeviceBinding.AcceptedTranscript

/-- The order of the fields of the CD-5 decoded tuple, before interpretation.
The message response vector follows the three proof responses. The
commitment opening responses precede the final challenge. -/
structure CD5SourceWords (E1 : Type) (undisclosed committed : Nat) where
  firstPoints : Fin 3 → E1
  responses : Fin (3 + undisclosed) → Nat
  commitments : Fin committed → E1
  openingsAndChallenge : Fin (committed + 1) → Nat

private def CD5SourceWords.encodedPoints {E1 : Type} {n : Nat}
    (encode : E1 → Octets) (points : Fin n → E1) : Octets :=
  (List.ofFn points).flatMap encode

/-- A.6.2.4.5 proof_to_octets with the source codec for the decoded E1 points. -/
def CD5SourceWords.frame {E1 : Type} {u n : Nat} (source : CD5SourceWords E1 u n)
    (encode : E1 → Octets) : Octets :=
  frameUint 8 n ++ CD5SourceWords.encodedPoints encode source.firstPoints ++
    (List.ofFn source.responses).flatMap (frameUint 32) ++
    CD5SourceWords.encodedPoints encode source.commitments ++
    (List.ofFn source.openingsAndChallenge).flatMap (frameUint 32)

/-- Keep each original encoded commitment word while interpreting the same
points and response integers in the native subgroup and scalar field. -/
def CD5SourceWords.native {E1 : Type} {u n : Nat} (source : CD5SourceWords E1 u n)
    (encode : E1 → Octets) (point : E1 → BlsG1) : BbsProofWords u n :=
  ⟨point ∘ source.firstPoints,fun i => (source.responses i : BLSScalar),
    CD5SourceWords.encodedPoints encode source.commitments,point ∘ source.commitments,
    fun i => (source.openingsAndChallenge i : BLSScalar)⟩

private theorem encodedPoint {E1 : Type} {encode : E1 → Octets} {point : E1 → BlsG1} {x : E1}
    (read : readBlsG1 false (bytes (encode x)) = some (point x)) : serializeG1 (point x) = encode x := by
  rw [serializeG1,(readBlsG1_checked read).1]
  simp [octets,bytes]

private theorem frame_source_points {E1 : Type} {n : Nat} {encode : E1 → Octets} {point : E1 → BlsG1}
    {points : Fin n → E1} (read : ∀ i, readBlsG1 false (bytes (encode (points i))) = some (point (points i))) :
    frameBbsPointWords (point ∘ points) = CD5SourceWords.encodedPoints encode points := by
  unfold frameBbsPointWords CD5SourceWords.encodedPoints
  rw [← List.map_ofFn,List.flatMap_map]
  apply List.flatMap_congr
  intro p hp
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hp
  exact encodedPoint (read i)

private theorem source_scalar_value {word : Nat} (range : word < blsOrder) :
    (word : BLSScalar).val = word := by
  let _ : NeZero blsOrder := ⟨by decide⟩
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt range]

private theorem source_scalar_nonzero {word : Nat} (range : 0 < word ∧ word < blsOrder) :
    (word : BLSScalar) ≠ 0 := by
  intro zero
  have val := congrArg ZMod.val zero
  rw [source_scalar_value range.2,ZMod.val_zero] at val
  omega

private theorem frame_source_scalars {n : Nat} (scalars : Fin n → Nat) (range : ∀ i, scalars i < blsOrder) :
    (List.ofFn fun i => (Nat.cast (scalars i) : BLSScalar)).flatMap (fun x => frameUint 32 x.val) =
      (List.ofFn scalars).flatMap (frameUint 32) := by
  have mapped : (List.ofFn fun i => (Nat.cast (scalars i) : BLSScalar)) =
      (List.ofFn scalars).map (fun x => (Nat.cast x : BLSScalar)) := (List.map_ofFn).symm
  rw [mapped,List.flatMap_map]
  apply List.flatMap_congr
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  exact congrArg (frameUint 32) (source_scalar_value (range i))

/-- CD-5 accepted re-encoding and its validity checks transport to the actual
native parser at the source's registered dimensions. The point premises
are the finite E1 codec agreements on the words carried by that proof. -/
theorem CD5SourceWords.readBbsProofWords {E1 : Type} {L disclosed committed : Nat}
    (source : CD5SourceWords E1 (L-disclosed) committed) (encode : E1 → Octets) (point : E1 → BlsG1)
    {raw : Octets} (original : source.frame encode = raw)
    (first : ∀ i, readBlsG1 false (bytes (encode (source.firstPoints i))) = some (point (source.firstPoints i)))
    (commitments : ∀ i, readBlsG1 false (bytes (encode (source.commitments i))) = some (point (source.commitments i)))
    (responses : ∀ i, 0 < source.responses i ∧ source.responses i < blsOrder)
    (openings : ∀ i, 0 < source.openingsAndChallenge i ∧ source.openingsAndChallenge i < blsOrder)
    (hDisclosed : disclosed ≤ L) (hCommitted : committed ≤ L-disclosed) (hWidth : L ≤ 128) :
    let words := source.native encode point
    words.Canonical ∧ words.frame = raw ∧
      AcceptedTranscript.readBbsProofWords L disclosed committed raw = some words := by
  let words := source.native encode point
  have firstFrame := frame_source_points first
  have commitmentFrame := frame_source_points commitments
  have canonical : words.Canonical :=
    ⟨fun i => (readBlsG1_checked (first i)).2.1 rfl,fun i => source_scalar_nonzero (responses i),
      fun i => (readBlsG1_checked (commitments i)).2.1 rfl,fun i => source_scalar_nonzero (openings i),
      commitmentFrame.symm⟩
  have frame : words.frame = raw := by
    rw [← original]
    unfold BbsProofWords.frame CD5SourceWords.frame
    rw [show words.firstPoints = point ∘ source.firstPoints from rfl,firstFrame,
      show words.commitments = point ∘ source.commitments from rfl,commitmentFrame]
    change frameUint 8 committed ++ CD5SourceWords.encodedPoints encode source.firstPoints ++
      (List.ofFn (fun i => (Nat.cast (source.responses i) : BLSScalar))).flatMap (fun x => frameUint 32 x.val) ++
      CD5SourceWords.encodedPoints encode source.commitments ++
      (List.ofFn (fun i => (Nat.cast (source.openingsAndChallenge i) : BLSScalar))).flatMap (fun x => frameUint 32 x.val) = _
    rw [frame_source_scalars _ (fun i => (responses i).2),frame_source_scalars _ (fun i => (openings i).2)]
  exact ⟨canonical,frame,frame ▸ readBbsProofWords_frame words hDisclosed hCommitted hWidth canonical⟩

/-- Install the interpreted original CD-5 tuple in one canonical envelope
row. The registered disclosure row is shared with the envelope framing. -/
def CanonicalEnvelopeCredential.of_sourceWords {E1 : Type} {config : FullEnvelopeCredentialConfig}
    {credential : PresentationCredential} {mapped : List Nat}
    (configured : config.check = true) (count : credential.disclosed.length = config.disclosedIndexes.length)
    (pairs : List (Fin config.schemaWidth × BLSScalar))
    (indexes : pairs.map (fun p => p.1.val) = config.disclosedIndexes)
    (values : pairs.map (fun p => p.2.val) = mapped)
    (ordered : pairs.Pairwise (fun left right => left.1 < right.1))
    (hDisclosed : credential.disclosed.length ≤ config.schemaWidth)
    (hCommitted : config.committedIndexes.length ≤ config.schemaWidth - credential.disclosed.length)
    (source : CD5SourceWords E1 (config.schemaWidth - credential.disclosed.length) config.committedIndexes.length)
    (encode : E1 → Octets) (point : E1 → BlsG1) (original : source.frame encode = credential.bbsProof)
    (first : ∀ i, readBlsG1 false (bytes (encode (source.firstPoints i))) = some (point (source.firstPoints i)))
    (commitments : ∀ i, readBlsG1 false (bytes (encode (source.commitments i))) = some (point (source.commitments i)))
    (responses : ∀ i, 0 < source.responses i ∧ source.responses i < blsOrder)
    (openings : ∀ i, 0 < source.openingsAndChallenge i ∧ source.openingsAndChallenge i < blsOrder) :
    CanonicalEnvelopeCredential config credential mapped := by
  have hWidth := (of_decide_eq_true (Bool.and_eq_true_iff.mp configured).1).1
  have read := source.readBbsProofWords encode point original first commitments responses openings
    hDisclosed hCommitted hWidth
  exact ⟨configured,count,pairs,indexes,values,ordered,hDisclosed,hCommitted,source.native encode point,
    read.2.1.symm,read.1⟩

/-- Source generator validity transports through the canonical E1 codec on
the registered points. Using source decode-after-encode on the finite list
is enough to preserve distinctness. -/
theorem registeredBbsGenerators_valid {E1 : Type} {L : Nat} (generators : Socket.SigGens BlsG1 L)
    (points : List E1) (identity p1 : E1) (encode : E1 → Octets) (decode : Octets → Option E1)
    (point : E1 → BlsG1) (registered : generators.Q1 :: List.ofFn generators.H = points.map point)
    (identityEq : point identity = 0) (p1Eq : point p1 = generators.P1)
    (sourceValid : ∀ p ∈ points, p ≠ identity ∧ p ≠ p1) (distinct : points.Nodup)
    (sameEncoding : ∀ p ∈ identity :: p1 :: points, serializeG1 (point p) = encode p)
    (sourceDecodes : ∀ p ∈ identity :: p1 :: points, decode (encode p) = some p) :
    ((generators.Q1 :: List.ofFn generators.H).all (fun p => p != 0 && p != generators.P1)) = true ∧
      (generators.Q1 :: List.ofFn generators.H).Nodup := by
  have injective : ∀ p ∈ identity :: p1 :: points, ∀ q ∈ identity :: p1 :: points, point p = point q → p = q := by
    intro p hp q hq same
    have bytesEq : encode p = encode q := by rw [← sameEncoding p hp, same, sameEncoding q hq]
    exact Option.some.inj ((sourceDecodes p hp).symm.trans (bytesEq ▸ sourceDecodes q hq))
  have inFamily {p : E1} (h : p ∈ points) : p ∈ identity :: p1 :: points :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  rw [registered]
  refine ⟨List.all_eq_true.mpr ?_,distinct.map_on (fun p hp q hq => injective p (inFamily hp) q (inFamily hq))⟩
  intro native member
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp member
  have h := sourceValid p hp
  have notIdentity : point p ≠ 0 := fun eq =>
    h.1 (injective p (inFamily hp) identity List.mem_cons_self (eq.trans identityEq.symm))
  have notP1 : point p ≠ generators.P1 := fun eq =>
    h.2 (injective p (inFamily hp) p1 (List.mem_cons_of_mem _ List.mem_cons_self) (eq.trans p1Eq.symm))
  simp [notIdentity,notP1]

/-- The configured public issuer supplies the selected E2 reader input and
that single canonical issuer domain before the first proof is read. -/
theorem ConfiguredBbsPublicKey.registeredReader {limbs coreCount L : Nat} (r : BbsEphRequest limbs coreCount L)
    (bp2 : BlsG2) (key : ConfiguredBbsPublicKey (r.issuerSetup bp2))
    (wire : key.wire = r.scope.issuerKey) (point : key.point = r.issuer) :
    readBlsIssuerKey (bytes r.scope.issuerKey) = some r.issuer ∧
      r.hashToScalar bbsDomainDst
        (bbsDomainPayload r.scope.issuerKey (frameCredentialHeader L r.scope.issuerSchema) r.generators) =
        some key.domain := by
  refine ⟨by rw [← wire,key.read_wire,point],?_⟩
  rw [← wire]
  exact key.domainRead

end DeviceBinding.AcceptedTranscript
