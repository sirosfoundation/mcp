-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredForgeryBridge
import DeviceBinding.AnonymousRegisteredHonestFreshUnion

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.ShakeFork
open scoped Classical
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {L limbs N honest controlled : Nat} {State Nonce : Type} [SampleableType Nonce]
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (schema : Schema L base.transfer.bx limbs)
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
variable (encode : Nonce → AnnexVerifierNonce)
variable (p : Profile) (valid : base.transfer.Valid) (S T U V : Nat)
variable (check : InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)

local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled
local notation "program" => registeredReplayClient base I v parsed req source schema choose pre
  (fun n => (encode n).val) wallet p S T U V

/-- The selected original retains the sampled honest points and the exact
base-address SHA read in every fixed-table execution of the actual client. -/
theorem registeredReplayClient_fixedFacts
    (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest)
    {z : Option E × Logs honest}
    (seen : z ∈ support (simulateQ (Signing.Table.fixed sha)
      (MultiUser.run keys (program (honestPublicKey ∘ keys)) (fun _ => []))))
    {e : E} (he : z.1 = some e) :
    (∀ i, e.original.registry.publicKey (.inl i) = honestPublicKey (keys i)) ∧
    (∀ acc, e.original.accepted = some acc →
      acc.digest = sha (replayAddress 0 acc.view.target.message)) := by
  rw [registeredReplayClient_split base I v parsed req source schema choose pre wallet
    (fun n => (encode n).val) p S T U V keys] at seen
  simp only [map_eq_bind_pure_comp, simulateQ_bind, mem_support_bind_iff] at seen
  obtain ⟨h,hh,hz⟩ := seen
  simp only [Function.comp_apply, simulateQ_pure, support_pure, Set.mem_singleton_iff] at hz
  subst z
  have facts := registeredReplaySplit_fixedReached base I v parsed req source schema choose pre wallet
    (fun n => (encode n).val) p S T U V keys sha hh he
  exact ⟨facts.1,facts.2.1⟩


private noncomputable def fixedScanScore (keys : Fin honest → EnrollmentSecret)
    (sha : ByteArray → BindingDigest) (z : Option E × Logs honest) : Bool :=
  match z.1.bind (evidencePair base I schema p valid check S T U V) with
  | none => false
  | some pair =>
      decide (pair.accepted.digest = sha (replayAddress 0 pair.accepted.view.target.message)) &&
      (physicalForgery (profile := p) base.pedersen v valid (honestPublicKey ∘ keys)
        (baseAcceptance pair.accepted) pair.original pair.sibling z.2).isSome

theorem pickedScanTrial_fixedScore (keys : Fin honest → EnrollmentSecret)
    (sha : ByteArray → BindingDigest) :
    simulateQ (Signing.Table.fixed sha)
      (scanTrial (profile := p) base.pedersen v valid keys
        (basePairProducer (pickedPairProducer base I v parsed req source schema p valid check choose pre
          (fun n => (encode n).val) wallet S T U V))) =
    (fixedScanScore base I v schema p valid S T U V check keys sha) <$>
      simulateQ (Signing.Table.fixed sha)
        (MultiUser.run keys (program (honestPublicKey ∘ keys)) (fun _ => [])) := by
  rw [pickedScanTrial base I v parsed req source schema p valid check choose pre
    (fun n => (encode n).val) wallet S T U V keys]
  simp only [simulateQ_bind, map_eq_bind_pure_comp]
  apply bind_congr
  rintro ⟨e,logs⟩
  cases h : e.bind (evidencePair base I schema p valid check S T U V) with
  | none => simp [fixedScanScore,h]
  | some pair => simp [fixedScanScore,h,raw,Signing.Table.fixed]


omit [SampleableType Nonce] in
private theorem evidencePair_retained (e : E)
    (pair : PhysicalPair BlsG1 (SelectedOutput base) L limbs base.transfer.reps)
    (found : evidencePair base I schema p valid check S T U V e = some pair) :
    e.original.accepted = some pair.accepted := by
  cases hs : pickRegistered base p (valid.challengeMax.trans (by decide : 128 ≤ 256))
      check S T U V e.rows with
  | none => simp [evidencePair, hs] at found
  | some z =>
    cases ha : e.original.accepted with
    | none => simp [evidencePair, hs, ha] at found
    | some accepted =>
      cases hb : z.original.1.parsed with
      | none => simp [evidencePair, hs, ha, hb] at found
      | some a =>
        cases hc : z.shake.bind (fun leg => leg.2.1.parsed) with
        | none => simp [evidencePair, hs, ha, hb, hc] at found
        | some b =>
          simp [evidencePair, hs, ha, hb, hc] at found
          subst pair
          rfl

private theorem registeredPhysicalForge_fixedScore
    (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest)
    {z : Option E × Logs honest}
    (seen : z ∈ support (simulateQ (Signing.Table.fixed sha)
      (MultiUser.run keys (program (honestPublicKey ∘ keys)) (fun _ => []))))
    (forge : registeredPhysicalForge base I v schema p valid S T U V check z) :
    fixedScanScore base I v schema p valid S T U V check keys sha z = true := by
  obtain ⟨e,pair,he,hpair,scan⟩ := forge
  have facts := registeredReplayClient_fixedFacts base I v parsed req source schema choose pre wallet encode
    p S T U V keys sha seen he
  have accepted := evidencePair_retained base I schema p valid S T U V check e pair hpair
  have digest := facts.2 pair.accepted accepted
  have pub : (fun i => e.original.registry.publicKey (.inl i)) = honestPublicKey ∘ keys := by
    funext i
    exact facts.1 i
  simp [fixedScanScore, he, hpair, digest, ← pub, scan]


private theorem registeredPhysicalForge_fixed_le_scanTrial
    (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest) :
    Pr{let z ← (simulateQ (Signing.Table.fixed sha)
      (MultiUser.run keys (program (honestPublicKey ∘ keys)) (fun _ => [])))}[
        registeredPhysicalForge base I v schema p valid S T U V check z] ≤
    Pr{let won ← (simulateQ (Signing.Table.fixed sha)
      (scanTrial (profile := p) base.pedersen v valid keys
        (basePairProducer (pickedPairProducer base I v parsed req source schema p valid check choose pre
          (fun n => (encode n).val) wallet S T U V))))}[won = true] := by
  rw [pickedScanTrial_fixedScore base I v parsed req source schema choose pre wallet encode
    p valid S T U V check keys sha, prEvent_map]
  exact prEvent_mono_of_support _ _ _
    (fun z seen forge => registeredPhysicalForge_fixedScore base I v parsed req source schema choose pre
      wallet encode p valid S T U V check keys sha seen forge)


private theorem registeredPhysicalForge_le_scanTrial
    (keys : Fin honest → EnrollmentSecret) :
    Pr{let z ← (Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (MultiUser.run keys (program (honestPublicKey ∘ keys)) (fun _ => [])) (fun _ => none))}[
        registeredPhysicalForge base I v schema p valid S T U V check z] ≤
    Pr{let won ← (Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (scanTrial (profile := p) base.pedersen v valid keys
        (basePairProducer (pickedPairProducer base I v parsed req source schema p valid check choose pre
          (fun n => (encode n).val) wallet S T U V))) (fun _ => none))}[won = true] := by
  have h := tableRun_le_add_of_fixed
    (MultiUser.run keys (program (honestPublicKey ∘ keys)) (fun _ => []))
    (scanTrial (profile := p) base.pedersen v valid keys
      (basePairProducer (pickedPairProducer base I v parsed req source schema p valid check choose pre
        (fun n => (encode n).val) wallet S T U V)))
    (fun _ => none)
    (registeredPhysicalForge base I v schema p valid S T U V check)
    (fun won => won = true) 0
    (fun sha => by
      simpa only [add_zero] using
        (registeredPhysicalForge_fixed_le_scanTrial base I v parsed req source schema choose pre
          wallet encode p valid S T U V check keys sha))
  simpa only [add_zero] using h


/-- The scan reduction uses the actual registered evidence run, the same
physical signing history, and the same lazy SHA table. The public scan client
receives only its native pair, enrolled public keys, and observed replies. -/
theorem registeredPhysicalForge_le_pickedScanAdvantage :
    Pr{let z ← (registeredEvidenceRun base I v parsed req source schema choose pre wallet encode
      p S T U V)}[registeredPhysicalForge base I v schema p valid S T U V check z] ≤
    advantage (scanClient (profile := p) base.pedersen v valid
      (basePairProducer (pickedPairProducer base I v parsed req source schema p valid check choose pre
        (fun n => (encode n).val) wallet S T U V))) := by
  have h := prEvent_bind_le_add (sampleHonestKeys honest)
    (fun keys => Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (MultiUser.run keys (program (honestPublicKey ∘ keys)) (fun _ => [])) (fun _ => none))
    (fun keys => Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (scanTrial (profile := p) base.pedersen v valid keys
        (basePairProducer (pickedPairProducer base I v parsed req source schema p valid check choose pre
          (fun n => (encode n).val) wallet S T U V))) (fun _ => none))
    (registeredPhysicalForge base I v schema p valid S T U V check) (fun won => won = true) 0
    (fun keys => by
      simpa only [add_zero] using registeredPhysicalForge_le_scanTrial base I v parsed req source
        schema choose pre wallet encode p valid S T U V check keys)
  calc
    Pr{let z ← (registeredEvidenceRun base I v parsed req source schema choose pre wallet encode
        p S T U V)}[registeredPhysicalForge base I v schema p valid S T U V check z] ≤
      Pr{let won ← (Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (scanProgram (profile := p) base.pedersen v valid
          (basePairProducer (pickedPairProducer base I v parsed req source schema p valid check choose pre
            (fun n => (encode n).val) wallet S T U V))) (fun _ => none))}[won = true] := by
        rw [scanProgram, tableRun_liftComp_bind]
        simpa only [registeredEvidenceRun, add_zero] using h
    _ = advantage (scanClient (profile := p) base.pedersen v valid
      (basePairProducer (pickedPairProducer base I v parsed req source schema p valid check choose pre
        (fun n => (encode n).val) wallet S T U V))) :=
      pickedScanAdvantage base I v parsed req source schema p valid check choose pre
        (fun n => (encode n).val) wallet S T U V


/-- Once a supported selected-issuance certificate supplies the pointwise
cover, the honest-fresh residual is charged to the public strong ECDSA scan,
one actual replay-point collision budget, and one named selected-break budget.
The two budgets are explicit premises until their reductions are instantiated. -/
theorem completedHonestFresh_le_scan_add_replay_add_break
    (namedBreak : Option E × Logs honest → Prop)
    (cover : ∀ z ∈ support (registeredEvidenceRun base I v parsed req source schema choose pre
      wallet encode p S T U V),
      completedHonestFresh base I v schema encode p valid S T U V check z →
        (registeredPhysicalForge base I v schema p valid S T U V check z ∨
          registeredPhysicalReplayPoint base I schema z) ∨ namedBreak z)
    (replayBound breakBound : ENNReal)
    (collision : Pr{let z ← (registeredEvidenceRun base I v parsed req source schema choose pre
      wallet encode p S T U V)}[registeredPhysicalReplayPoint base I schema z] ≤ replayBound)
    (breaks : Pr{let z ← (registeredEvidenceRun base I v parsed req source schema choose pre
      wallet encode p S T U V)}[namedBreak z] ≤ breakBound) :
    Pr{let z ← (registeredEvidenceRun base I v parsed req source schema choose pre
      wallet encode p S T U V)}[completedHonestFresh base I v schema encode p valid S T U V check z] ≤
      (advantage (scanClient (profile := p) base.pedersen v valid
        (basePairProducer (pickedPairProducer base I v parsed req source schema p valid check choose pre
          (fun n => (encode n).val) wallet S T U V))) + replayBound) + breakBound := by
  have split := completedHonestFresh_le_forgery_add_replay_add_break base I v parsed req source
    schema choose pre wallet encode p valid S T U V check
    (registeredPhysicalForge base I v schema p valid S T U V check)
    (registeredPhysicalReplayPoint base I schema) namedBreak cover replayBound breakBound collision breaks
  exact split.trans (add_le_add (add_le_add
    (registeredPhysicalForge_le_pickedScanAdvantage base I v parsed req source schema choose pre wallet
      encode p valid S T U V check) le_rfl) le_rfl)

end DeviceBinding.AnonymousEnrollment.Search
