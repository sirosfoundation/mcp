-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9FirstAcceptingProbability
import DeviceBinding.G9JointRecovery

/-! # First-accepting extraction for the registered original four-entry game

The original is the decorated phase-two output, including its retained wire.
The issuer key, successful raw issuances and sampled nonce stay with it on
every path. The nonce loss covers prior verifier-address hits.
-/

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9
open Star Socket CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3000000

variable {limbs coreCount L k : Nat} (base : BbsEphRequest limbs coreCount L)
variable (date : DateRangePortConfig coreCount) (pm : PolynomialPseudonymPortConfig coreCount k)
variable (digest : ByteArray → BindingDigest)
local notation "Output" => RegisteredWireOutput base date pm digest
local notation "O" => (fun o : Output => RegisteredWireOutput.original o)
local notation "W" => (fun o : Output => RegisteredWireOutput.width o)

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable {profile : Profile} (messageHash : ByteArray → P256Scalar)
variable {K : Type} (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2))
variable (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
variable (issuer : ConfiguredBbsPublicKey (base.issuerSetup bp2)) (point : issuer.point = base.issuer)
variable (nondegenerate : ∀ x : BlsG1, pairing x bp2 = 0 → x = 0)
variable {Nonce : Type} [SampleableType Nonce] [Fintype Nonce]
variable (policy : RegisteredIssuerPolicy L) (encodeNonce : Nonce → ByteArray)

local notation "R" => originalScalarReads base date pm digest
local notation "V" => registeredScalarPorts base pairing bp2 O W date pm R
local notation "D" => runtimeDevicePort base O
local notation "C" => runtimeBbsCorePort base pairing bp2 O W keyGen key sign issuer point nondegenerate
local notation "P" => registeredPlugins base pairing bp2 O W date pm R
local notation "Answer" => MixedChallenge profile limbs base.transfer.reps base.transfer.bc
local notation "Decorated" => Output × (Fin 4 → Answer)
local notation "S" => setting (profile := profile) (deviceCodec base) V D p256_order_annihilates messageHash
  base.pedersen tomGT tomHT (fun _ => true)
local notation "X" => socket (profile := profile) (deviceCodec base) V D p256_order_annihilates messageHash
  base.pedersen tomGT tomHT (fun _ => true) C P
local notation "I" => BbsIssuerSetup.issuerModel (base.issuerSetup bp2) keyGen key sign
local notation "SlotNonce" => registeredSlotNonce base pairing bp2 O W date pm R
local notation "Binds" => directNonce encodeNonce SlotNonce
local notation "Disclosed" => runtimeRawDisclosed base O policy
local notation "Adv" => UnfAdv Key Answer BLSScalar BlsG1 RawIssuerMessage Nonce Output
  (ConfiguredBbsPublicKey (base.issuerSetup bp2)) L
local notation "Decorate" => decorateOriginalUnforgeAdv (keys (deviceCodec base) V D)
local notation "Siblings" => (fun i : Fin 4 => Proof (profile := profile) (deviceCodec base) V i)
local notation "Recovered" => K × List (Fin L → RawIssuerMessage) × Nonce × ExtOut Decorated Siblings
local notation "DeviceLimbs" => (fun M : Fin L → RawIssuerMessage =>
  List.ofFn (fun j => ZMod.val (policy.encode (M (base.layout.layout.limbsSignedIndex j)))))

local notation "Accepted" => realLayoutOriginalAccepted (profile := profile) base date pm digest pairing bp2
  messageHash keyGen key sign issuer point nondegenerate encodeNonce
local notation "Original" => fourSlotOriginalRawAcceptExp (profile := profile) (deviceCodec base) V D
  p256_order_annihilates messageHash base.pedersen tomGT tomHT (fun _ => true) C P policy encodeNonce SlotNonce

local notation "Recover" => (fun (A : Adv) q₂ =>
  FirstAccepting.recovery X policy.encode policy.admits (Decorate A) (q₂ + 4))
local notation "Checked" => RecoveryEvent X policy.encode policy.admits Binds (Disclosed ∘ Prod.fst)

/-- Keep the very first presentation even if verification or sibling selection fails. -/
noncomputable def realLayoutRecoveryFirstAccepting (A : Adv) (q₂ : Nat) :
    ProbComp ((Decorated × Recovered) × Nat) := do
  let k ← (I).keyGen
  let (st, σ, log) ← (simulateQ (phase1Impl (gameIssue policy.encode policy.admits k))
    (A.phase1 ((I).pk k))).run ((fun _ => none), [])
  let n ← $ᵗ Nonce
  (fun r => ((r.1.1, k, log, n, r.1.2), r.2)) <$>
    (FirstAccepting.extractWithCenter S (X).slot (q₂ + 4)
      (phase2Prover (Decorate A) st σ n))

local notation "Coupled" => realLayoutRecoveryFirstAccepting (profile := profile) base date pm digest pairing bp2
  messageHash keyGen key sign issuer point nondegenerate policy

omit [Fintype Nonce] in
/-- Forgetting the original presentation leaves the first-accepting extraction and count unchanged. -/
theorem realLayoutRecoveryFirstAccepting_forget (A : Adv) (q₂ : Nat) :
    (fun z => (z.1.2, z.2)) <$> Coupled A q₂ = Recover A q₂ := by
  simp only [realLayoutRecoveryFirstAccepting, FirstAccepting.recovery, FirstAccepting.recoveryK,
    map_bind, Functor.map_map]
  apply bind_congr
  intro k
  apply bind_congr
  rintro ⟨st, σ, log⟩
  apply bind_congr
  intro nonce
  rw [← FirstAccepting.extractWithCenter_forget S _ (q₂ + 4), Functor.map_map]
  rfl

omit [Fintype Nonce] in
open Classical in
/-- The original-verification marginal uses the cached challenge lookups of the native game. -/
theorem realLayoutRecoveryFirstAccepting_accept (A : Adv) (q₂ : Nat)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    (fun z => decide (Accepted z.1.2.1 z.1.2.2.2.1 z.1.1)) <$> Coupled A q₂ =ᵈ Original A := by
  simp only [realLayoutRecoveryFirstAccepting, fourSlotOriginalRawAcceptExp, map_bind]
  apply EvalDistEq.bind_right
  intro k
  apply EvalDistEq.bind_right
  rintro ⟨st, σ, log⟩
  apply EvalDistEq.bind_right
  intro nonce
  have budget := decorateOriginalUnforgeAdv_queryBound (keys (deviceCodec base) V D) A q₂ hq₂ st nonce
  have remaining := isQueryBoundP_cacheFirst σ ((Decorate A).phase2 st nonce) (q₂ + 4)
    ((isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp budget)
  have center := FirstAccepting.extractWithCenter_phase2 S (X).slot
    σ ((Decorate A).phase2 st nonce) (q₂ + 4)
    ((isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp remaining)
  have observed := EvalDistEq.map center (fun o => decide (Accepted k nonce o))
  simp only [Functor.map_map] at observed
  simp only [Functor.map_map, phase2Prover]
  refine observed.trans ?_
  have same :
      ((fun z : Decorated × Cache Key Answer => decide (Accepted k nonce z.1)) <$>
        (simulateQ roImpl ((Decorate A).phase2 st nonce)).run σ) =
      (do
        let (o, afterWallet) ← (simulateQ roImpl (A.phase2 st nonce)).run σ
        let (answers, _) ← (simulateQ roImpl (collectMixed (fun i => keys (deviceCodec base) V D i o))).run afterWallet
        pure (decide (Accepted k nonce (o, answers)))) := by
    simp only [decorateOriginalUnforgeAdv, simulateQ_bind, StateT.run_bind, simulateQ_pure,
      StateT.run_pure, map_bind, map_pure]
  rw [same]
  apply EvalDistEq.bind_right
  rintro ⟨o, afterWallet⟩
  apply EvalDistEq.bind_right
  rintro ⟨answers, afterVerifier⟩
  intro event
  apply congrArg (fun b : Bool => prEvent ((event <$> pure b) : ProbComp Prop))
  exact decide_eq_decide.mpr Iff.rfl

omit [Fintype Nonce] in
/-- A returned sibling set belongs to the original presentation of that execution. -/
theorem realLayoutRecoveryFirstAccepting_agrees (A : Adv) (q₂ : Nat)
    {z : (Decorated × Recovered) × Nat} (hz : z ∈ support (Coupled A q₂))
    {o : Decorated} {π₂ : (i : Fin 4) → Siblings i}
    (extracted : z.1.2.2.2.2 = some (o, π₂)) : z.1.1 = o := by
  unfold realLayoutRecoveryFirstAccepting at hz
  simp only [mem_support_bind_iff, support_map] at hz
  obtain ⟨k, _, ⟨st, σ, log⟩, _, nonce, _, r, hr, rfl⟩ := hz
  exact FirstAccepting.extractWithCenter_agrees S (X).slot (q₂ + 4)
    (phase2Prover (Decorate A) st σ nonce) hr extracted

/-- Four decorated queries and four verifier positions. The incompatible-answer
allowance affects the failure probability only. -/
theorem realLayoutRecoveryFirstAccepting_bound
    (injectiveNonce : Function.Injective encodeNonce)
    (checkedMap : base.disclosures = policy.readDisclosed)
    (seedChecks : ∀ M, policy.admits M → ∀ i,
      policy.encode (M (base.layout.layout.indexes (pm.positions i))) ≠ 0)
    (deviceChecks : ∀ M, policy.admits M → IsDeviceEncoding base.transfer.bx (DeviceLimbs M))
    (A : Adv) (q₁ q₂ : Nat)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    adv (Original A) ≤
      (4 * q₁ : ℝ≥0∞) / Fintype.card Nonce +
      ((q₂ + 8) * fourEll profile limbs base.transfer.reps base.transfer.bc : ℝ≥0∞) /
        Fintype.card Answer +
      FirstAccepting.B_FA X policy.encode policy.admits (Decorate A) (q₂ + 4) (Disclosed ∘ Prod.fst) +
      Pr{let z ← (Coupled A q₂)}[Checked z.1.2] ∧
    expRuns (Coupled A q₂) ≤ (q₂ : ℝ≥0∞) + 9 := by
  have projected := realLayoutRecoveryFirstAccepting_forget base date pm digest pairing bp2
    messageHash keyGen key sign issuer point nondegenerate policy A q₂
  have hWired := registeredSocket_wired base pairing bp2 O W date pm R messageHash (fun _ => true)
    keyGen key sign issuer point nondegenerate (profile := profile)
  have hDomain : DomOK X := fun z _ => runtimeBbsCore_domain base pairing bp2 O W keyGen key sign
    issuer point nondegenerate z.1
  have hDisclosed : DisclosedOK X policy.encode (Disclosed ∘ Prod.fst) := fun z _ =>
    runtimeBbsCore_disclosed base pairing bp2 O W policy keyGen key sign issuer point nondegenerate checkedMap z.1
  have hIssued : IssLink X policy.encode policy.admits := by
    refine g9RegisteredIssLink (deviceCodec base) V D messageHash base.pedersen tomGT tomHT (fun _ => true)
      C P policy.encode policy.admits base.layout.layout.indexes date.position pm.positions
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ hLength => hLength)
      (fun _ _ hLength hValues => ⟨hLength, hValues⟩) seedChecks ?_
    intro M admitted
    have selected := deviceChecks M admitted
    change IsDeviceEncoding base.transfer.bx
      (List.ofFn fun j => (policy.encode (M (base.layout.layout.indexes (base.layout.layout.position j)))).val)
    simpa only [base.layout.layout.atPosition] using selected
  have hd := unforge_hashMult (profile := profile) (deviceCodec base) V D p256_order_annihilates messageHash
    base.pedersen tomGT tomHT (fun _ => true)
  have hslots := fourSlotBounds profile limbs base.transfer.reps base.transfer.bc
  have hphase₂ := decorateOriginalUnforgeAdv_queryBound (keys (deviceCodec base) V D) A q₂ hq₂
  constructor
  · have transport := fourSlotOriginalRawAcceptExp_eq (profile := profile) (deviceCodec base) V D
      p256_order_annihilates messageHash base.pedersen tomGT tomHT (fun _ => true) C P policy encodeNonce SlotNonce A
    refine (le_of_eq (congrArg adv transport)).trans ?_
    have hb := FirstAccepting.recoverFA X policy.encode policy.admits Binds (fun _ => 1) (Disclosed ∘ Prod.fst) 1
      (fourEll profile limbs base.transfer.reps base.transfer.bc) hd hslots
      (socket_coreSound (deviceCodec base) V D p256_order_annihilates messageHash base.pedersen tomGT tomHT
        (fun _ => true) C P)
      (socket_plugSound (deviceCodec base) V D p256_order_annihilates messageHash base.pedersen tomGT tomHT
        (fun _ => true) C P) hWired hDisclosed hDomain hIssued
      (directNonce_bound encodeNonce injectiveNonce SlotNonce) (Decorate A) q₁ (q₂ + 4)
      (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hq₁ pk))
      (fun st n => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hphase₂ st n))
    have checked : Pr{let z ← (Coupled A q₂)}[Checked z.1.2] =
        Pr{let z ← (Recover A q₂)}[Checked z.1] := by
      erw [← projected, prEvent_map]
    rw [checked, mul_comm 4]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one,
      one_mul, mul_one, Nat.cast_add, Nat.cast_ofNat, show (3 + 1 : ℝ≥0∞) = 4 by norm_num,
      add_assoc, show (4 + 4 : ℝ≥0∞) = 8 by norm_num] using! hb
  · have cost := expectedCalls_map_output Prod.snd (Coupled A q₂)
    erw [projected, ← expRuns_eq_expectedCalls, ← expRuns_eq_expectedCalls] at cost
    rw [← cost]
    have hc := FirstAccepting.recovery_cost X policy.encode policy.admits hd (Decorate A) (q₂ + 4)
    refine hc.trans (le_of_eq ?_)
    push_cast
    ring

private abbrev SlotResults {n : Nat} (T : Fin n → Type) := (i : Fin n) → T i

local notation "Payload" => IssuanceCertificate Decorated (SlotResults Siblings)
  (Fin L → RawIssuerMessage) (List (BLSScalar × BLSScalar) × (Fin L → BLSScalar) × BlsG1 × BLSScalar)
  (SlotResults (fun p : Fin 3 => List (BLSScalar × BLSScalar) × Meaning.Wit (PairSocket.meaning X p)))
local notation "Observation" => RecoveryObservation Decorated K (Fin L → RawIssuerMessage) Nonce Payload
local notation "Observe" => recoveryObservation base date pm digest pairing bp2 messageHash keyGen
  key sign issuer point nondegenerate policy
local notation "Reader" => readIssuanceCertificate base date pm digest pairing bp2 messageHash
  keyGen key sign issuer point nondegenerate policy
local notation "Valid" => CertificateValid base date pm digest pairing bp2 messageHash keyGen key sign
  issuer point nondegenerate policy encodeNonce

/-- Apply the original G9 certificate reader to the first-accepting result. -/
noncomputable def fourEntryCertificateExtractorFirstAccepting (A : Adv) (q₂ : Nat) :
    ProbComp (Observation × Nat) :=
  (fun z => (Observe z.1, z.2)) <$> Coupled A q₂

local notation "Extract" => fourEntryCertificateExtractorFirstAccepting base date pm digest pairing bp2
  messageHash keyGen key sign issuer point nondegenerate policy

omit [Fintype Nonce] in
/-- Even before validation, any returned certificate names this very original. -/
theorem fourEntryCertificateExtractorFirstAccepting_agrees (A : Adv) (q₂ : Nat)
    {z : Observation × Nat} (hz : z ∈ support (Extract A q₂))
    {c : Payload} (hc : z.1.certificate = some c) : c.original = z.1.original := by
  rw [fourEntryCertificateExtractorFirstAccepting, support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  change Reader w.1.2 = some c at hc
  have extracted : w.1.2.2.2.2 = some (c.original, c.siblings) := by
    cases he : w.1.2.2.2.2 with
    | none => simp [readIssuanceCertificate, he] at hc
    | some pair =>
      obtain ⟨o, sib⟩ := pair
      simp only [readIssuanceCertificate, he, bind, Option.bind] at hc
      split at hc <;> try contradiction
      split at hc <;> try contradiction
      split at hc <;> try contradiction
      cases hc
      rfl
  exact (realLayoutRecoveryFirstAccepting_agrees base date pm digest pairing bp2 messageHash
    keyGen key sign issuer point nondegenerate policy A q₂ hw extracted).symm

omit [SampleableType Nonce] [Fintype Nonce] in
/-- Recover the fourth witness from the checked outputs and reconstruct acceptance
with the decorated answers. This implication is independent of the search algorithm. -/
theorem certificate_of_checked
    (deviceChecks : ∀ M, policy.admits M → IsDeviceEncoding base.transfer.bx (DeviceLimbs M))
    (z : Recovered) (h : Checked z) :
    ∃ c, Reader z = some c ∧ z.2.2.2 = some (c.original, c.siblings) ∧
      Accepted z.1 z.2.2.1 c.original ∧ Valid z.1 z.2.1 z.2.2.1 c := by
  obtain ⟨o, π₂, hout, hok, hpk, hnonce, hpairs, hchecked⟩ := h
  have checked := hchecked
  obtain ⟨M, _, _, _, hrecord, _, hadmits, _, _, _, _, _, hplugins⟩ := checked
  obtain ⟨ops, sig, hext, _, hwire, _⟩ := hplugins 2
  have hresult : selectedDeviceResult D V p256_order_annihilates messageHash base.pedersen tomGT tomHT
      (fun _ => true) C P o π₂ = .inl (ops, sig) := hext
  obtain ⟨Q, hQ, hcoordinates, hvalid, hpoint⟩ := realLayoutRecoveredDevice base date pm digest pairing bp2
    messageHash keyGen key sign issuer point nondegenerate policy o π₂ M ops sig hpairs hresult hwire
      (deviceChecks M hadmits)
  obtain ⟨c, hc, hr, valid⟩ := certificate_of_joint base date pm digest pairing bp2 messageHash
    keyGen key sign issuer point nondegenerate policy encodeNonce z
    ⟨o, π₂, M, ops, sig, Q, hout, hok, hpk, hnonce, hpairs, hchecked, hrecord, hresult,
      hQ, hcoordinates, hvalid, hpoint⟩
  have same : c.original = o := (Prod.mk.inj (Option.some.inj (hr.symm.trans hout))).1
  refine ⟨c, hc, hr, ?_, valid⟩
  rw [same]
  refine ⟨?_, hpk, hnonce⟩
  have hacc : (S).accepts o o.2 = true := by
    rw [StarSetting.accepts, Bool.and_eq_true]
    refine ⟨hok, List.all_eq_true.mpr (fun i _ => ?_)⟩
    have answer : ((S).fs i).chal ((S).stmt i o) ((S).proof i o) = o.2 i := by
      fin_cases i <;> rfl
    simp only [CompactFS.accepts, (hpairs i).1.1, answer, decide_true, Bool.and_self]
  rw [show o = (o.1, o.2) from rfl, setting_accepts] at hacc
  simpa only [nativeAccepts, decide_true, Bool.and_true] using hacc

private theorem missing_le {α : Type} (run : ProbComp α) (accept valid checked : α → Prop)
    {loss : ℝ≥0∞}
    (h : Pr{let z ← run}[accept z] ≤ loss + Pr{let z ← run}[checked z])
    (sound : ∀ z ∈ support run, checked z → accept z ∧ valid z) :
    Pr{let z ← run}[accept z ∧ ¬ valid z] ≤ loss := by
  have success := prEvent_mono_of_support run checked (fun z => accept z ∧ valid z) sound
  have finite : Pr{let z ← run}[accept z ∧ valid z] ≠ ⊤ := prEvent_ne_top _
  refine (ENNReal.add_le_add_iff_left finite).mp ?_
  rw [← prEvent_eq_prEvent_and_add_prEvent_and_not run accept valid, add_comm]
  exact h.trans (add_le_add le_rfl success)

/-- Original acceptance, failure to return a valid certificate for that same original,
and unconditional expected complete phase-two runs of one first-accepting experiment.
The cost includes the initial run. -/
theorem fourEntryJointRecoveryFirstAccepting
    (injectiveNonce : Function.Injective encodeNonce)
    (checkedMap : base.disclosures = policy.readDisclosed)
    (seedChecks : ∀ M, policy.admits M → ∀ i,
      policy.encode (M (base.layout.layout.indexes (pm.positions i))) ≠ 0)
    (deviceChecks : ∀ M, policy.admits M → IsDeviceEncoding base.transfer.bx (DeviceLimbs M))
    (A : Adv) (q₁ q₂ : Nat)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    Pr{let z ← (Extract A q₂)}[Accepted z.1.issuerKey z.1.nonce z.1.original] =
      adv (fourSlotOriginalRawAcceptExp (deviceCodec base) V D p256_order_annihilates messageHash
        base.pedersen tomGT tomHT (fun _ => true) C P policy encodeNonce SlotNonce A) ∧
    Pr{let z ← (Extract A q₂)}[Accepted z.1.issuerKey z.1.nonce z.1.original ∧
      ¬ ∃ c, z.1.certificate = some c ∧ c.original = z.1.original ∧
        Valid z.1.issuerKey z.1.issuances z.1.nonce c] ≤
      (4 * q₁ : ℝ≥0∞) / Fintype.card Nonce +
      ((q₂ + 8) * fourEll profile limbs base.transfer.reps base.transfer.bc : ℝ≥0∞) /
        Fintype.card Answer +
      FirstAccepting.B_FA X policy.encode policy.admits (Decorate A) (q₂ + 4) (Disclosed ∘ Prod.fst) ∧
    expRuns (Extract A q₂) ≤ (q₂ : ℝ≥0∞) + 9 := by
  classical
  have bound := realLayoutRecoveryFirstAccepting_bound base date pm digest pairing bp2 messageHash
    keyGen key sign issuer point nondegenerate policy encodeNonce injectiveNonce checkedMap
    seedChecks deviceChecks A q₁ q₂ hq₁ hq₂
  have marginal := (realLayoutRecoveryFirstAccepting_accept base date pm digest pairing bp2 messageHash
    keyGen key sign issuer point nondegenerate policy encodeNonce A q₂ hq₂).prEvent_eq (· = true)
  simp only [prEvent_map, decide_eq_true_eq] at marginal
  refine ⟨?_, ?_, ?_⟩
  · rw [fourEntryCertificateExtractorFirstAccepting, prEvent_map]
    exact marginal
  · rw [fourEntryCertificateExtractorFirstAccepting, prEvent_map]
    refine missing_le _ _ _ (fun z => Checked z.1.2) (marginal.le.trans bound.1) ?_
    intro z hz h
    obtain ⟨c, hc, hr, accepted, valid⟩ := certificate_of_checked base date pm digest pairing bp2
      messageHash keyGen key sign issuer point nondegenerate policy encodeNonce deviceChecks z.1.2 h
    have same := realLayoutRecoveryFirstAccepting_agrees base date pm digest pairing bp2 messageHash
      keyGen key sign issuer point nondegenerate policy A q₂ hz hr
    rw [← same] at accepted
    exact ⟨accepted, c, hc, same.symm, valid⟩
  · rw [fourEntryCertificateExtractorFirstAccepting, expRuns_eq_expectedCalls,
      expectedCalls_map_output, ← expRuns_eq_expectedCalls]
    exact bound.2

end DeviceBinding.AcceptedTranscript.G9
