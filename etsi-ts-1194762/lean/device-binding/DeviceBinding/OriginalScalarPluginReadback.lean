-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.AnnexRequestRegistration
import DeviceBinding.DateRangePort
import DeviceBinding.PolynomialPseudonymPort

namespace DeviceBinding.AcceptedTranscript

private def canonicalScalar (word : Octets) : Option BLSScalar :=
  let value := unsigned word
  if value < blsOrder then some (value : BLSScalar) else none

private def readRangeDigit (word : Octets) : Option (BlsG1 × BLSScalar × BLSScalar × BLSScalar) := do
  let d ← readBlsG1 true (bytes (word.take 48))
  let zb ← canonicalScalar ((word.drop 48).take 32)
  let zs ← canonicalScalar ((word.drop 80).take 32)
  let zt ← canonicalScalar (word.drop 112)
  pure (d, zb, zs, zt)

/-- A.7.3.6 reads a canonical scalar and exactly one digit per configured base. -/
def readDateRangeProof (k : Nat) (input : Octets) : Option (Agm.Range.Proof BLSScalar BlsG1) := do
  if input.length ≠ 36 + 144 * k ∨ input.take 4 ≠ [82, 71, 80, 1] then none else
  let challenge ← canonicalScalar ((input.drop 4).take 32)
  let digits ← readVector readRangeDigit 144 k (input.drop 36)
  pure ⟨challenge, List.ofFn digits⟩

/-- A.7.4.5 reads the nonidentity pseudonym and the two separate response vectors.
    Zero field words are accepted by the canonical scalar reader. -/
def readPolynomialPseudonymProof (k : Nat) (basePoint : BlsG1) (input : Octets) :
    Option (BlsG1 × Pseudonym.Proof BLSScalar k) := do
  if input.length ≠ 84 + 64 * k ∨ input.take 4 ≠ [80, 83, 78, 1] then none else
  let nym ← readBlsG1 false (bytes ((input.drop 4).take 48))
  if nym = basePoint then none else
  let challenge ← canonicalScalar ((input.drop 52).take 32)
  let zm ← readVector canonicalScalar 32 k ((input.drop 84).take (32 * k))
  let zs ← readVector canonicalScalar 32 k (input.drop (84 + 32 * k))
  pure (nym, challenge, fun i => (zm i, zs i))

private def packedBound (word : Octets) : Option Nat := do
  let value := unsigned word
  let year := value / 10000
  let month := value / 100 % 100
  let day := value % 100
  if year < 1900 ∨ year > 9999 ∨ month < 1 ∨ month > 12 ∨ day < 1 ∨ day > 31 then none else
  pure ((year - 1900) * 372 + (month - 1) * 31 + (day - 1))

/-- A.7.3.7.3 uses the registered DATE width, verifies both present packed bounds, and
    clamps only the upper bound. Flag and exact-length checks precede decoding. -/
def dateRangeBounds (bits : Nat) (params : Octets) : Option (Nat × Nat) := do
  if bits < 16 ∨ bits > 32 then none else
  let cap := 2 ^ bits - 1
  let flags ← params.head?
  let tail := params.drop 1
  if flags = 1 ∧ tail.length = 4 then
    let lo ← packedBound tail
    pure (lo, cap)
  else if flags = 2 ∧ tail.length = 4 then
    let hi ← packedBound tail
    pure (0, min cap hi)
  else if flags = 3 ∧ tail.length = 8 then
    let lo ← packedBound (tail.take 4)
    let hi ← packedBound (tail.drop 4)
    pure (lo, min cap hi)
  else none

/-- Bind the typed range verifier to the checked request's canonical DATE params. -/
def readDateRangePortConfig {coreCount : Nat} (context : ScalarPluginContext) (position : Fin coreCount)
    (bits : Nat) : Option (DateRangePortConfig coreCount) := do
  let (lo, hi) ← dateRangeBounds bits context.params.val
  if h : lo < hi ∧ hi < 2 ^ 32 then some ⟨context, position, lo, hi, h.1, h.2⟩ else none

/-- A.7.4.3's exact parameters and A.7.4.7's optional independently selected verifier id. -/
def readPseudonymVerifierId (params : Octets) : Option Octets := do
  let config := octets "known-offender-matching-ssc".toUTF8
  let expected := frameUint 1 config.length ++ config
  if params.take expected.length ≠ expected then none else
  let rest := params.drop expected.length
  let width ← rest.head?
  if width = 0 ∨ rest.length ≠ width.toNat + 1 then none else some (rest.drop 1)

/-- Establish the pseudonym config by running the exact scope calls on the registered,
    canonical parameters and reading the fixed compressed ciphersuite base point. -/
def readPolynomialPseudonymPortConfig {coreCount k : Nat} (context : ScalarPluginContext)
    (positions : Fin k → Fin coreCount) (ownId : Option Octets)
    (hashToCurve : Octets → Octets → Option BlsG1) (hashToScalar : BbsHashToScalar) :
    Option (PolynomialPseudonymPortConfig coreCount k) := do
  let verifierId ← readPseudonymVerifierId context.params.val
  if ownId.isSome ∧ ownId ≠ some verifierId then none else
  if hk : 1 ≤ k ∧ k ≤ 64 then
    match hop : hashToCurve pseudonymScopeDST context.params.val with
    | none => none
    | some op =>
      if op = 0 then none else
      match hz : hashToScalar pseudonymScalarDST context.params.val with
      | none => none
      | some z =>
        match hb : readBlsG1 false (bytes pseudonymBasePointOctets) with
        | none => none
        | some bp => some ⟨context, positions, hk.2, hashToCurve, hashToScalar, op, z, bp, hop, hz, hb⟩
  else none

/-- The selected plugin identifiers, params and attribute names belong to the same
    credential as the BBS/EPH proof. Positions themselves come from the registered schema. -/
structure ScalarPluginRequestBinding {limbs coreCount L k : Nat} (base : BbsEphRequest limbs coreCount L)
    (request : AnnexPresentationRequest) (date : DateRangePortConfig coreCount)
    (pseudonym : PolynomialPseudonymPortConfig coreCount k) : Prop where
  dateEntry : request.plugins[date.context.index.val]? = some
    ⟨octets "date-range/1".toUTF8, base.layout.credentialIndex, date.context.attributeName.val, date.context.params.val⟩
  pseudonymEntry : request.plugins[pseudonym.context.index.val]? = some
    ⟨octets "pseudonym/1".toUTF8, base.layout.credentialIndex, pseudonym.context.attributeName.val,
      pseudonym.context.params.val⟩

structure OriginalScalarPlugins (k : Nat) where
  dateStatement : DateRangePortStatement
  dateProof : Agm.Range.Proof BLSScalar BlsG1
  pseudonymStatement : PolynomialPseudonymPortStatement k
  pseudonymProof : Pseudonym.Proof BLSScalar k

variable {limbs coreCount L k : Nat} {r : BbsEphRequest limbs coreCount L}

/-- Both proofs come from the original presentation parser. Both statements use
    the original envelope and round nonce and the ordered commitments already read by BBS. -/
def readOriginalScalarPlugins (date : DateRangePortConfig coreCount)
    (pseudonym : PolynomialPseudonymPortConfig coreCount k) (digest : ByteArray → BindingDigest)
    (o : BbsEphOutput r) : Option (OriginalScalarPlugins k) := do
  let d ← o.retained.presentation.plugins[date.context.index.val]?
  let p ← o.retained.presentation.plugins[pseudonym.context.index.val]?
  if d.id ≠ octets "date-range/1".toUTF8 ∨ p.id ≠ octets "pseudonym/1".toUTF8 then none else
  let dp ← readDateRangeProof date.digitCount d.proof
  let (nym, pp) ← readPolynomialPseudonymProof k pseudonym.basePoint p.proof
  if hn : (octets r.nonce).length ≤ 64 then
    let core := (BbsPortStatement.ofNative L coreCount o.bbs.statement).commitments
    let env := digest (bytes o.envelope)
    let nonce : PluginNonce := ⟨octets r.nonce, hn⟩
    some ⟨⟨core date.position, env, nonce⟩, dp, ⟨core ∘ pseudonym.positions, nym, env, nonce⟩, pp⟩
  else none

/-- A successful scalar read links proof bodies to the exact original entries and relates
    both transcript inputs to the already-read core, envelope and verifier nonce. -/
theorem readOriginalScalarPlugins_spec {date : DateRangePortConfig coreCount}
    {pm : PolynomialPseudonymPortConfig coreCount k} {digest : ByteArray → BindingDigest}
    {o : BbsEphOutput r} {result : OriginalScalarPlugins k}
    (h : readOriginalScalarPlugins date pm digest o = some result) :
    let core := (BbsPortStatement.ofNative L coreCount o.bbs.statement).commitments
    ∃ d p, o.retained.presentation.plugins[date.context.index.val]? = some d ∧
      o.retained.presentation.plugins[pm.context.index.val]? = some p ∧
      d.id = octets "date-range/1".toUTF8 ∧ p.id = octets "pseudonym/1".toUTF8 ∧
      readDateRangeProof date.digitCount d.proof = some result.dateProof ∧
      readPolynomialPseudonymProof k pm.basePoint p.proof =
        some (result.pseudonymStatement.nym, result.pseudonymProof) ∧
      result.dateStatement.commitment = core date.position ∧
      result.pseudonymStatement.commitments = core ∘ pm.positions ∧
      result.dateStatement.digest = digest (bytes o.envelope) ∧
      result.pseudonymStatement.digest = digest (bytes o.envelope) ∧
      result.dateStatement.nonce.val = octets r.nonce ∧ result.pseudonymStatement.nonce.val = octets r.nonce := by
  unfold readOriginalScalarPlugins at h
  obtain ⟨d, hd, rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p, hp, rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · cases rest
  next ids =>
    obtain ⟨dp, hdp, rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨⟨nym, pp⟩, hpp, rest⟩ := Option.bind_eq_some_iff.mp rest
    dsimp only at rest
    by_cases hn : (octets r.nonce).length ≤ 64
    · rw [dite_eq_left hn] at rest
      cases Option.some.inj rest
      exact ⟨d, p, hd, hp, not_ne_iff.mp (fun h => ids (.inl h)), not_ne_iff.mp (fun h => ids (.inr h)),
        hdp, hpp, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [dite_eq_right hn] at rest
      cases rest

/-- The actual read supplies the two EV-3 wiring obligations on the same core. -/
theorem readOriginalScalarPlugins_wired {date : DateRangePortConfig coreCount}
    {pm : PolynomialPseudonymPortConfig coreCount k} {digest : ByteArray → BindingDigest}
    {o : BbsEphOutput r} {result : OriginalScalarPlugins k} (pg : Socket.PedGens BlsG1)
    (h : readOriginalScalarPlugins date pm digest o = some result) :
    let core := (BbsPortStatement.ofNative L coreCount o.bbs.statement).commitments
    ((∀ i ∈ date.wire, i < (List.ofFn core).length) ∧
      (date.meaning pg).commits result.dateStatement = date.wire.map (fun i => (List.ofFn core).getD i 0)) ∧
    ((∀ i ∈ pm.wire, i < (List.ofFn core).length) ∧
      pm.meaning.commits result.pseudonymStatement = pm.wire.map (fun i => (List.ofFn core).getD i 0)) := by
  obtain ⟨_, _, _, _, _, _, _, _, hd, hp, _, _, _, _⟩ := readOriginalScalarPlugins_spec h
  exact ⟨date.wired pg _ _ hd, pm.wired _ _ hp⟩

section HonestProofWords

private def framePluginScalar (x : BLSScalar) : Octets := frameUint 32 x.val

private theorem framePluginScalar_length (x : BLSScalar) : (framePluginScalar x).length = 32 :=
  frameUint_length _ _

private theorem canonicalScalar_frame (x : BLSScalar) : canonicalScalar (framePluginScalar x) = some x := by
  have fits : x.val < 256 ^ 32 := x.val_lt.trans (by decide : blsOrder < 256 ^ 32)
  unfold canonicalScalar framePluginScalar
  rw [unsigned_frameUint _ _ fits, ite_eq_left x.val_lt, ZMod.natCast_zmod_val]

private theorem take_fixed {xs ys : Octets} {n : Nat} (h : xs.length = n) :
    (xs ++ ys).take n = xs := h ▸ List.take_left

private theorem drop_fixed {xs ys : Octets} {n : Nat} (h : xs.length = n) :
    (xs ++ ys).drop n = ys := h ▸ List.drop_left

private theorem serializeG1_length (p : BlsG1) : (serializeG1 p).length = 48 :=
  encodeBlsG1Point_length p.val

private def frameDateDigit (d : BlsG1 × BLSScalar × BLSScalar × BLSScalar) : Octets :=
  serializeG1 d.1 ++ (framePluginScalar d.2.1 ++ (framePluginScalar d.2.2.1 ++ framePluginScalar d.2.2.2))

private theorem frameDateDigit_length (d : BlsG1 × BLSScalar × BLSScalar × BLSScalar) :
    (frameDateDigit d).length = 144 := by
  simp only [frameDateDigit, List.length_append, serializeG1_length, framePluginScalar_length]

private theorem readRangeDigit_frame (d : BlsG1 × BLSScalar × BLSScalar × BLSScalar) :
    readRangeDigit (frameDateDigit d) = some d := by
  rcases d with ⟨p, b, s, t⟩
  let word := frameDateDigit (p, b, s, t)
  have cut₀ : word.take 48 = serializeG1 p := take_fixed (serializeG1_length p)
  have drop₀ : word.drop 48 = framePluginScalar b ++ (framePluginScalar s ++ framePluginScalar t) :=
    drop_fixed (serializeG1_length p)
  have drop₁ : word.drop 80 = framePluginScalar s ++ framePluginScalar t := by
    rw [show 80 = 48 + 32 by decide, ← List.drop_drop, drop₀]
    exact drop_fixed (framePluginScalar_length b)
  have drop₂ : word.drop 112 = framePluginScalar t := by
    rw [show 112 = 80 + 32 by decide, ← List.drop_drop, drop₁]
    exact drop_fixed (framePluginScalar_length s)
  have cut₁ : (word.drop 48).take 32 = framePluginScalar b := by
    rw [drop₀]
    exact take_fixed (framePluginScalar_length b)
  have cut₂ : (word.drop 80).take 32 = framePluginScalar s := by
    rw [drop₁]
    exact take_fixed (framePluginScalar_length s)
  change readRangeDigit word = _
  unfold readRangeDigit
  rw [cut₀, cut₁, cut₂, drop₂, canonicalScalar_frame, canonicalScalar_frame, canonicalScalar_frame]
  have read : readBlsG1 true (bytes (serializeG1 p)) = some p := by
    simpa only [serializeG1, bytes_octets] using (readBlsG1_encode p (by simp : true = false → _))
  simp [read]

/-- Annex A.7.3.6 RGP1 words in digit order. -/
def frameDateRangeProof {n : Nat} (c : BLSScalar) (d : Fin n → BlsG1 × BLSScalar × BLSScalar × BLSScalar) :
    Octets :=
  [82, 71, 80, 1] ++ (framePluginScalar c ++ (List.ofFn d).flatMap frameDateDigit)

/-- The DATE proof occupies 36 header octets and 144 octets per digit. -/
theorem frameDateRangeProof_length {n : Nat} (c : BLSScalar) (d : Fin n → BlsG1 × BLSScalar × BLSScalar × BLSScalar) :
    (frameDateRangeProof c d).length = 36 + 144 * n := by
  unfold frameDateRangeProof
  rw [List.length_append, List.length_append, framePluginScalar_length,
    flatMap_fixedLength frameDateDigit frameDateDigit_length, List.length_ofFn, Nat.mul_comm n]
  change 4 + (32 + 144 * n) = _
  omega

theorem readDateRangeProof_frame {n : Nat} (c : BLSScalar) (d : Fin n → BlsG1 × BLSScalar × BLSScalar × BLSScalar) :
    readDateRangeProof n (frameDateRangeProof c d) = some ⟨c, List.ofFn d⟩ := by
  let word := frameDateRangeProof c d
  let payload := (List.ofFn d).flatMap frameDateDigit
  have length : word.length = 36 + 144 * n := frameDateRangeProof_length c d
  have header : word.take 4 = [82, 71, 80, 1] := take_fixed rfl
  have drop₀ : word.drop 4 = framePluginScalar c ++ payload := drop_fixed rfl
  have cut_c : (word.drop 4).take 32 = framePluginScalar c := by
    rw [drop₀]
    exact take_fixed (framePluginScalar_length c)
  have digits : word.drop 36 = payload := by
    rw [show 36 = 4 + 32 by decide, ← List.drop_drop, drop₀]
    exact drop_fixed (framePluginScalar_length c)
  change readDateRangeProof n word = _
  unfold readDateRangeProof
  rw [length, header, cut_c, digits, canonicalScalar_frame,
    readVector_frame frameDateDigit d (fun i => frameDateDigit_length (d i)) (fun i => readRangeDigit_frame (d i))]
  simp

private def framePluginScalarVector {n : Nat} (v : Fin n → BLSScalar) : Octets :=
  (List.ofFn v).flatMap framePluginScalar

private theorem framePluginScalarVector_length {n : Nat} (v : Fin n → BLSScalar) :
    (framePluginScalarVector v).length = 32 * n := by
  rw [framePluginScalarVector, flatMap_fixedLength _ framePluginScalar_length, List.length_ofFn, Nat.mul_comm]

private theorem readVector_framePluginScalarVector {n : Nat} (v : Fin n → BLSScalar) :
    readVector canonicalScalar 32 n (framePluginScalarVector v) = some v :=
  readVector_frame framePluginScalar v (fun i => framePluginScalar_length (v i))
    (fun i => canonicalScalar_frame (v i))

/-- Annex A.7.4.5 PSN1 words, in distinct message and opening response arrays. -/
def framePolynomialPseudonymProof {n : Nat} (nym : BlsG1) (proof : Pseudonym.Proof BLSScalar n) : Octets :=
  [80, 83, 78, 1] ++ (serializeG1 nym ++ (framePluginScalar proof.1 ++
    (framePluginScalarVector (fun i => (proof.2 i).1) ++ framePluginScalarVector (fun i => (proof.2 i).2))))

/-- The pseudonym proof has 84 fixed octets and two scalar arrays. -/
theorem framePolynomialPseudonymProof_length {n : Nat} (nym : BlsG1) (proof : Pseudonym.Proof BLSScalar n) :
    (framePolynomialPseudonymProof nym proof).length = 84 + 64 * n := by
  simp only [framePolynomialPseudonymProof, List.length_append, serializeG1_length, framePluginScalar_length,
    framePluginScalarVector_length]
  change 4 + (48 + (32 + (32 * n + 32 * n))) = _
  omega

theorem readPolynomialPseudonymProof_frame {n : Nat} (nym basePoint : BlsG1)
    (proof : Pseudonym.Proof BLSScalar n) (nonzero : nym ≠ 0) (different : nym ≠ basePoint) :
    readPolynomialPseudonymProof n basePoint (framePolynomialPseudonymProof nym proof) = some (nym, proof) := by
  let word := framePolynomialPseudonymProof nym proof
  let zm := framePluginScalarVector (fun i => (proof.2 i).1)
  let zs := framePluginScalarVector (fun i => (proof.2 i).2)
  have length : word.length = 84 + 64 * n := framePolynomialPseudonymProof_length nym proof
  have header : word.take 4 = [80, 83, 78, 1] := take_fixed rfl
  have drop₀ : word.drop 4 = serializeG1 nym ++ (framePluginScalar proof.1 ++ (zm ++ zs)) :=
    drop_fixed rfl
  have cut_nym : (word.drop 4).take 48 = serializeG1 nym := by
    rw [drop₀]
    exact take_fixed (serializeG1_length nym)
  have drop₁ : word.drop 52 = framePluginScalar proof.1 ++ (zm ++ zs) := by
    rw [show 52 = 4 + 48 by decide, ← List.drop_drop, drop₀]
    exact drop_fixed (serializeG1_length nym)
  have cut_c : (word.drop 52).take 32 = framePluginScalar proof.1 := by
    rw [drop₁]
    exact take_fixed (framePluginScalar_length proof.1)
  have drop₂ : word.drop 84 = zm ++ zs := by
    rw [show 84 = 52 + 32 by decide, ← List.drop_drop, drop₁]
    exact drop_fixed (framePluginScalar_length proof.1)
  have cut_zm : (word.drop 84).take (32 * n) = zm := by
    rw [drop₂]
    exact take_fixed (framePluginScalarVector_length _)
  have cut_zs : word.drop (84 + 32 * n) = zs := by
    rw [← List.drop_drop, drop₂]
    exact drop_fixed (framePluginScalarVector_length _)
  have read : readBlsG1 false (bytes (serializeG1 nym)) = some nym := by
    simpa only [serializeG1, bytes_octets] using
      (readBlsG1_encode nym (fun _ h => nonzero (Subtype.ext h)))
  change readPolynomialPseudonymProof n basePoint word = _
  unfold readPolynomialPseudonymProof
  rw [length, header, cut_nym, read, cut_c, cut_zm, cut_zs, canonicalScalar_frame,
    readVector_framePluginScalarVector, readVector_framePluginScalarVector]
  simp [different]

end HonestProofWords

end DeviceBinding.AcceptedTranscript
