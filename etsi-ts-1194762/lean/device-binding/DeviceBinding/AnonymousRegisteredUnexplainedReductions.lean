-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredUnexplainedBound
import DeviceBinding.AnonymousRegisteredIssuerLog
import DeviceBinding.AnonymousMatchedAlternatives

/-! Concrete outputs for the five issuer and opening alternatives on the
physical rows chosen by the registered picker. The issuer games use the
extractor output itself; a matched-opening relation uses the deterministic
finite relation scan at the selected issued row. -/
namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript
open MultiUser MultiUser.DigestSigning
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

variable {L limbs N honest controlled : Nat} {State Nonce : Type}
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (schema : Schema L base.transfer.bx limbs) (p : Profile) (S T U V : Nat)
local notation "Row" => LayoutRow base × WalletLog honest
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps
local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled
local notation "pg" => base.pedersen

/-- The selected BBS proof, read only from the public picked row. -/
noncomputable def pickedBbsProof (z : PickedRows Row p limbs S T U V) : Option ((v.scalar 0).Proof) :=
  ((v.scalar 0).proof ·.output) <$> (z.bbs.bind fun leg => leg.2.1.parsed)

/-- T4 output: the exact extracted signature triple, when there is one. -/
noncomputable def unexplainedForgeOutput (z : PickedRows Row p limbs S T U V) (a : Obs) :
    (Fin L → BLSScalar) × BlsG1 × BLSScalar :=
  match pickedBbsProof base I v p S T U V z with
  | none => (0,0,0)
  | some proof => match bbsExtract pg v a proof with
    | .sig _ m A e => (m,A,e)
    | .key _ => (0,0,0)
    | .genRel _ => (0,0,0)

/-- T5 output: the scalar `-e` returned by the key extractor. -/
noncomputable def unexplainedKeyOutput (z : PickedRows Row p limbs S T U V) (a : Obs) : BLSScalar :=
  match pickedBbsProof base I v p S T U V z with
  | none => 0
  | some proof => match bbsExtract pg v a proof with
    | .key e => -e
    | .sig _ _ _ _ => 0
    | .genRel _ => 0

/-- T6 output: the extractor's explicit BBS generator relation. -/
noncomputable def unexplainedGenOutput (z : PickedRows Row p limbs S T U V) (a : Obs) : List BLSScalar :=
  match pickedBbsProof base I v p S T U V z with
  | none => []
  | some proof => match bbsExtract pg v a proof with
    | .genRel m => [1, v.core.domain ((v.scalar 0).statement a.output)] ++ List.ofFn m ++ [0,0]
    | .sig _ _ _ _ => []
    | .key _ => []

/-- The selected BBS row supplies the proof used by every output. -/
theorem pickedBbsProof_read (z : PickedRows Row p limbs S T U V) (bbs : Obs)
    (h : (z.bbs.bind fun leg => leg.2.1.parsed) = some bbs) :
    pickedBbsProof base I v p S T U V z = some ((v.scalar 0).proof bbs.output) := by
  simp [pickedBbsProof,h]

/-- An unissued-core alternative wins the real signing game whenever the
retained issuance list is the challenger's successful-vector history. -/
theorem unexplainedForgeOutput_wins
    (orig : Original schema I.PK ByteArray BlsG1 honest controlled)
    (accepted : RetainedAcceptance BlsG1 L limbs) (k : I.K)
    (z : PickedRows Row p limbs S T U V) (a bbs : Obs)
    (hbb : (z.bbs.bind fun leg => leg.2.1.parsed) = some bbs)
    (domain : orig.issuerDomain = I.dom (I.pk k))
    (domains : ∀ row ∈ orig.issued, row.record.domain = orig.issuerDomain)
    (bad : ∃ ops m A e, bbsExtract pg v a ((v.scalar 0).proof bbs.output) = .sig ops m A e ∧
      UnissuedCoreForgery v.core.sg (I.sk k) orig accepted m A e) :
    let o := unexplainedForgeOutput base I v p S T U V z a
    SigEq v.core.sg (I.dom (I.pk k)) (I.sk k) o.1 o.2.1 o.2.2 ∧
      o.1 ∉ RegisteredIssuer.successfulVectors orig.registry schema orig.issued := by
  obtain ⟨ops,m,A,e,hext,forge⟩ := bad
  have win := RegisteredIssuer.unissuedCore_socket I schema v.core.sg k domain domains forge
  simpa only [unexplainedForgeOutput,pickedBbsProof_read base I v p S T U V z bbs hbb,hext] using win

/-- A key-exposure alternative wins `keyExp` with the extracted scalar. -/
theorem unexplainedKeyOutput_wins (k : I.K) (z : PickedRows Row p limbs S T U V) (a bbs : Obs)
    (hbb : (z.bbs.bind fun leg => leg.2.1.parsed) = some bbs)
    (bad : IssuerKeyExposure pg v k a ((v.scalar 0).proof bbs.output)) :
    unexplainedKeyOutput base I v p S T U V z a = I.sk k := by
  obtain ⟨e,hext,he⟩ := bad
  simpa only [unexplainedKeyOutput,pickedBbsProof_read base I v p S T U V z bbs hbb,hext] using he

/-- A BBS-generator alternative wins `relExp` at the fixed generator list. -/
theorem unexplainedGenOutput_wins (sg : SigGens BlsG1 L) (hsg : v.core.sg = sg)
    (z : PickedRows Row p limbs S T U V) (a bbs : Obs)
    (hbb : (z.bbs.bind fun leg => leg.2.1.parsed) = some bbs)
    (bad : GeneratorRelationAt pg v a ((v.scalar 0).proof bbs.output)) :
    IsGenRel (allGens sg pg) (unexplainedGenOutput base I v p S T U V z a) := by
  obtain ⟨m,hext,hrel⟩ := bad
  simpa only [unexplainedGenOutput,pickedBbsProof_read base I v p S T U V z bbs hbb,hext,hsg] using hrel


/-- The selected issued row and the public finite opening scan determine both
T7 and T8 outputs. A missing row or extractor return yields empty vectors. -/
noncomputable def unexplainedOpeningOutputs (valid : base.transfer.Valid)
    (orig : Original schema I.PK ByteArray BlsG1 honest controlled)
    (outside : ByteArray → BindingDigest) (GT HT : TomPoint)
    (z : PickedRows Row p limbs S T U V) (a : Obs) : List TomScalar × List BLSScalar :=
  match z.shake.bind (fun leg => leg.2.1.parsed), pickedBbsProof base I v p S T U V z with
  | some b, some proof =>
    match bbsExtract pg v a proof with
    | .sig ops m A e =>
      match firstIssuedRow orig.issued (v.core.domain ((v.scalar 0).statement a.output)) m with
      | some row => selectedOpeningRelations (profile := p) pg v outside GT HT valid
          (pickedViews base p a b z) row.record.publicKey
          (selectedCoreOpenings pg v (.sig ops m A e))
      | none => ([],[])
    | .key _ => ([],[])
    | .genRel _ => ([],[])
  | _, _ => ([],[])

/-- The T7/T8 relation is precisely one component of the public output. -/
theorem unexplainedOpeningOutputs_wins (valid : base.transfer.Valid)
    (orig : Original schema I.PK ByteArray BlsG1 honest controlled)
    (outside : ByteArray → BindingDigest) (GT HT : TomPoint)
    (z : PickedRows Row p limbs S T U V) (a b bbs : Obs)
    (hb : (z.shake.bind fun leg => leg.2.1.parsed) = some b)
    (hbb : (z.bbs.bind fun leg => leg.2.1.parsed) = some bbs)
    (bad : MatchedOpeningRelation pg v orig outside GT HT valid
      (pickedViews base p a b z) ((v.scalar 0).proof bbs.output)) :
    IsGenRel [GT,HT] (unexplainedOpeningOutputs base I v schema p S T U V valid orig outside GT HT z a).1 ∨
    IsGenRel [base.pedersen.Y0,base.pedersen.Y1] (unexplainedOpeningOutputs base I v schema p S T U V valid orig outside GT HT z a).2 := by
  obtain ⟨ops,m,A,e,row,hext,hrow,hrel⟩ := bad
  have hout : unexplainedOpeningOutputs base I v schema p S T U V valid orig outside GT HT z a =
      selectedOpeningRelations (profile := p) pg v outside GT HT valid
        (pickedViews base p a b z) row.record.publicKey
        (selectedCoreOpenings pg v (.sig ops m A e)) := by
    unfold unexplainedOpeningOutputs
    rw [hb, pickedBbsProof_read base I v p S T U V z bbs hbb]
    change (match bbsExtract pg v a ((v.scalar 0).proof bbs.output) with
      | .sig ops' m' A' e' =>
        match firstIssuedRow orig.issued (v.core.domain ((v.scalar 0).statement a.output)) m' with
        | some row' => selectedOpeningRelations (profile := p) pg v outside GT HT valid
            (pickedViews base p a b z) row'.record.publicKey
            (selectedCoreOpenings pg v (.sig ops' m' A' e'))
        | none => ([],[])
      | .key _ => ([],[])
      | .genRel _ => ([],[])) = _
    change bbsExtract pg v a ((v.scalar 0).proof bbs.output) = .sig ops m A e at hext
    change firstIssuedRow orig.issued (v.core.domain ((v.scalar 0).statement a.output)) m = some row at hrow
    simp [hext,hrow]
  rw [hout]
  exact hrel


/-- Prefixing zero coefficients preserves an explicit suffix relation. -/
private theorem isGenRel_zeroPrefix (front suffix : List BlsG1)
    (coeffs : List BLSScalar) (h : IsGenRel suffix coeffs) :
    IsGenRel (front ++ suffix) (List.replicate front.length 0 ++ coeffs) := by
  induction front with
  | nil => simpa using h
  | cons g gs ih =>
    simpa [List.replicate_succ, IsGenRel, zero_smul] using ih

/-- T8's `[Y0,Y1]` relation becomes a relation over the complete BBS and
Pedersen generator list by padding P1, Q1, and all H coefficients with zero. -/
theorem unexplainedPedersenPad (sg : SigGens BlsG1 L) (coeffs : List BLSScalar)
    (h : IsGenRel [base.pedersen.Y0,base.pedersen.Y1] coeffs) :
    IsGenRel (allGens sg base.pedersen) (List.replicate (L+2) 0 ++ coeffs) := by
  have step := isGenRel_zeroPrefix
    ([sg.P1,sg.Q1] ++ List.ofFn sg.H) [base.pedersen.Y0,base.pedersen.Y1] coeffs h
  simpa [allGens, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using step

/-- The selected break alternatives imply concrete outputs that win the
corresponding issuer or generator game, or one of the selected collisions. -/
theorem pickedBreak_concreteGames
    (parsed : ParsedBindingTail pg v)
    (orig : Original schema I.PK ByteArray BlsG1 honest controlled)
    (accepted : RetainedAcceptance BlsG1 L limbs) (k : I.K)
    (z : PickedRows Row p limbs S T U V) (a : Obs)
    (outside table : ByteArray → BindingDigest) (GT HT : TomPoint)
    (valid : base.transfer.Valid) (sg : SigGens BlsG1 L)
    (hsg : v.core.sg = sg)
    (domain : orig.issuerDomain = I.dom (I.pk k))
    (domains : ∀ row ∈ orig.issued, row.record.domain = orig.issuerDomain)
    (bad : PickedBreak base I v parsed schema p valid S T U V orig accepted k z a outside table GT HT) :
    let f := unexplainedForgeOutput base I v p S T U V z a
    let o := unexplainedOpeningOutputs base I v schema p S T U V valid orig outside GT HT z a
    (SigEq sg (I.dom (I.pk k)) (I.sk k) f.1 f.2.1 f.2.2 ∧
      f.1 ∉ RegisteredIssuer.successfulVectors orig.registry schema orig.issued) ∨
    unexplainedKeyOutput base I v p S T U V z a = I.sk k ∨
    IsGenRel (allGens sg pg) (unexplainedGenOutput base I v p S T U V z a) ∨
    IsGenRel [GT,HT] o.1 ∨
    IsGenRel (allGens sg pg) (List.replicate (L+2) 0 ++ o.2) ∨
    selectedCollision pg v (scheduledRound p) table parsed (pickedViews base p a
      ((z.shake.bind fun leg => leg.2.1.parsed).getD a) z) ∨
    collideAt table (bbsB0Address pg v
      ((z.bbs.bind fun leg => leg.2.1.parsed).getD a)) (bbsB0Address pg v a) := by
  obtain ⟨b,bbs,hb,hbb,rest⟩ := bad
  rcases rest with forged | exposed | related | opening | collision | b0
  · have h := unexplainedForgeOutput_wins base I v schema p S T U V orig accepted k z a bbs hbb domain domains forged
    exact Or.inl (by simpa only [hsg] using h)
  · exact Or.inr (Or.inl (unexplainedKeyOutput_wins base I v p S T U V k z a bbs hbb exposed))
  · exact Or.inr (Or.inr (Or.inl
      (unexplainedGenOutput_wins base I v p S T U V sg hsg z a bbs hbb related)))
  · have h := unexplainedOpeningOutputs_wins base I v schema p S T U V valid orig outside GT HT z a b bbs hb hbb opening
    rcases h with tom | ped
    · exact Or.inr (Or.inr (Or.inr (Or.inl tom)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (unexplainedPedersenPad base sg _ ped)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simpa [hb] using collision))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by simpa [hbb] using b0))))))

end DeviceBinding.AnonymousEnrollment.Search
