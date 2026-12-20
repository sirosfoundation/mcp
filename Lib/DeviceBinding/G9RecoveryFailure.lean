-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9RegisteredRecovery
import DeviceBinding.G9RecoveryCenter

/-! # Accepted original presentations without a checked recovery

One execution retains the original presentation, the extraction result and the
complete-run count. The original verifier's acceptance and checked recovery
are events of this execution.
-/

open OracleComp OracleSpec ENNReal Rewinding

namespace DeviceBinding.AcceptedTranscript.G9

open Star Socket CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 800000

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
variable {Nonce : Type} [SampleableType Nonce]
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

/-- The native verifier's result on the first presentation and its verifier answers. -/
def realLayoutOriginalAccepted (k : K) (nonce : Nonce) (o : Decorated) : Prop :=
  nativeAccepts (profile := profile) (deviceCodec base) V D p256_order_annihilates messageHash
    base.pedersen tomGT tomHT (fun _ => true) (fun _ => True) o.1
    (fun i => mixedReply (keys (deviceCodec base) V D i o.1) (o.2 i)) = true ∧
  (X).pkOf ((S).stmt 0 o) = (I).pk k ∧ (∀ i, Binds i ((S).stmt i o) nonce)

local notation "Accepted" => realLayoutOriginalAccepted (profile := profile) base date pm digest pairing bp2
  messageHash keyGen key sign issuer point nondegenerate encodeNonce
local notation "Checked" => RealLayoutRecoveryEvent (profile := profile) base date pm digest pairing bp2
  messageHash keyGen key sign issuer point nondegenerate policy encodeNonce

/-- Hold the original output even if a compatible sibling cannot be obtained. -/
noncomputable def realLayoutRecoveryWithOriginal (A : Adv) (q₂ : Nat) :
    ProbComp ((Decorated × Recovered) × Nat) := do
  let k ← (I).keyGen
  let (st, σ, log) ← (simulateQ (phase1Impl (gameIssue policy.encode policy.admits k))
    (A.phase1 ((I).pk k))).run ((fun _ => none), [])
  let n ← $ᵗ Nonce
  (fun r => ((r.1.1, k, log, n, r.1.2), r.2)) <$>
    (socketExtractorWithCenter S (fun i => ((X).slot i).compat)
      (phase2Prover (Decorate A) st σ n) (q₂ + 4))

local notation "Coupled" => realLayoutRecoveryWithOriginal (profile := profile) base date pm digest pairing bp2
  messageHash keyGen key sign issuer point nondegenerate policy
local notation "Recover" => realLayoutRecoveryExperiment (profile := profile) base date pm digest pairing bp2
  messageHash keyGen key sign issuer point nondegenerate policy
local notation "Original" => fourSlotOriginalRawAcceptExp (profile := profile) (deviceCodec base) V D
  p256_order_annihilates messageHash base.pedersen tomGT tomHT (fun _ => true) C P policy encodeNonce SlotNonce
local notation "Loss" => fourSlotRawUnforgeBound (profile := profile) (deviceCodec base) V D
  p256_order_annihilates messageHash base.pedersen tomGT tomHT (fun _ => true) C P policy Disclosed

/-- Forgetting the original presentation leaves the checked extraction and its count unchanged. -/
theorem realLayoutRecoveryWithOriginal_forget (A : Adv) (q₂ : Nat) :
    (fun z => (z.1.2, z.2)) <$> Coupled A q₂ = Recover A q₂ := by
  simp only [realLayoutRecoveryWithOriginal, realLayoutRecoveryExperiment, fullRecoveryExtract, map_bind]
  apply bind_congr
  intro k
  apply bind_congr
  rintro ⟨st, σ, log⟩
  apply bind_congr
  intro nonce
  rw [← socketExtractorWithCenter_forget S _ _ (q₂ + 4), Functor.map_map, Functor.map_map]
  rfl

open Classical in
/-- The original-verification marginal uses the cached challenge lookups of the native game. -/
theorem realLayoutRecoveryWithOriginal_accept (A : Adv) (q₂ : Nat)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    (fun z => decide (Accepted z.1.2.1 z.1.2.2.2.1 z.1.1)) <$> Coupled A q₂ =ᵈ Original A := by
  simp only [realLayoutRecoveryWithOriginal, fourSlotOriginalRawAcceptExp, map_bind]
  apply EvalDistEq.bind_right
  intro k
  apply EvalDistEq.bind_right
  rintro ⟨st, σ, log⟩
  apply EvalDistEq.bind_right
  intro nonce
  have budget := decorateOriginalUnforgeAdv_queryBound (keys (deviceCodec base) V D) A q₂ hq₂ st nonce
  have remaining := isQueryBoundP_cacheFirst σ ((Decorate A).phase2 st nonce) (q₂ + 4)
    ((isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp budget)
  have center := socketExtractorWithCenter_phase2 S (fun i => ((X).slot i).compat)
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

/-- A returned sibling set belongs to the original presentation of that execution. -/
theorem realLayoutRecoveryWithOriginal_agrees (A : Adv) (q₂ : Nat)
    {z : (Decorated × Recovered) × Nat} (hz : z ∈ support (Coupled A q₂))
    {o : Decorated} {π₂ : (i : Fin 4) → Siblings i}
    (extracted : z.1.2.2.2.2 = some (o, π₂)) : z.1.1 = o := by
  unfold realLayoutRecoveryWithOriginal at hz
  simp only [mem_support_bind_iff, support_map] at hz
  obtain ⟨k, _, ⟨st, σ, log⟩, _, nonce, _, r, hr, rfl⟩ := hz
  exact socketExtractorWithCenter_agrees S (fun i => ((X).slot i).compat)
    (phase2Prover (Decorate A) st σ nonce) (q₂ + 4) hr extracted

/-- Verified sibling pairs certify acceptance of the original presentation with its own answers. -/
theorem realLayoutRecoveryWithOriginal_checked_accept (A : Adv) (q₂ : Nat)
    {z : (Decorated × Recovered) × Nat} (hz : z ∈ support (Coupled A q₂))
    (checked : Checked z.1.2) :
    Accepted z.1.2.1 z.1.2.2.2.1 z.1.1 := by
  obtain ⟨o, π₂, M, ops, sig, Q, extracted, hok, hpk, hnonce, hpairs, _⟩ := checked
  have center := realLayoutRecoveryWithOriginal_agrees base date pm digest pairing bp2 messageHash
    keyGen key sign issuer point nondegenerate policy A q₂ hz extracted
  rw [center]
  refine ⟨?_, hpk, hnonce⟩
  have hacc : (S).accepts o o.2 = true := by
    rw [StarSetting.accepts, Bool.and_eq_true]
    refine ⟨hok, List.all_eq_true.mpr (fun i _ => ?_)⟩
    have answer : ((S).fs i).chal ((S).stmt i o) ((S).proof i o) = o.2 i := by
      fin_cases i <;> rfl
    simp only [CompactFS.accepts, (hpairs i).1.1, answer, decide_true, Bool.and_self]
  rw [show o = (o.1, o.2) from rfl, setting_accepts] at hacc
  simpa only [nativeAccepts, decide_true, Bool.and_true] using hacc

variable [Fintype Nonce]

/-- Acceptance without a checked joint recovery in the same execution costs at most the ordinary
native reduction bound. The complete-run count belongs to that execution. -/
theorem realLayoutRecoveryFailure
    (injectiveNonce : Function.Injective encodeNonce)
    (checkedMap : base.disclosures = policy.readDisclosed)
    (seedChecks : ∀ M, policy.admits M → ∀ i,
      policy.encode (M (base.layout.layout.indexes (pm.positions i))) ≠ 0)
    (deviceChecks : ∀ M, policy.admits M → IsDeviceEncoding base.transfer.bx (DeviceLimbs M))
    (A : Adv) (q₁ q₂ : Nat)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    Pr{let z ← (Coupled A q₂)}[Accepted z.1.2.1 z.1.2.2.2.1 z.1.1 ∧ ¬ Checked z.1.2] ≤
      Loss (Decorate A) q₁ (q₂ + 4) ∧
    expRuns (Coupled A q₂) ≤ 1 + ((q₂ + 8) * fourEll profile limbs base.transfer.reps base.transfer.bc : ℝ≥0∞) := by
  classical
  have h := realLayoutRecovery base date pm digest pairing bp2 messageHash keyGen key sign
    issuer point nondegenerate policy encodeNonce injectiveNonce checkedMap seedChecks deviceChecks A q₁ q₂ hq₁ hq₂
  have projected := realLayoutRecoveryWithOriginal_forget base date pm digest pairing bp2 messageHash
    keyGen key sign issuer point nondegenerate policy A q₂
  constructor
  · let run := Coupled A q₂
    let accepts (z : (Decorated × Recovered) × Nat) := Accepted z.1.2.1 z.1.2.2.2.1 z.1.1
    let succeeds (z : (Decorated × Recovered) × Nat) := Checked z.1.2
    have accepted : Pr{let z ← run}[accepts z] = adv (Original A) := by
      have marginal := (realLayoutRecoveryWithOriginal_accept base date pm digest pairing bp2 messageHash
        keyGen key sign issuer point nondegenerate policy encodeNonce A q₂ hq₂).prEvent_eq (· = true)
      simpa only [prEvent_map, decide_eq_true_eq, run, accepts, adv] using marginal
    have checked : Pr{let z ← run}[succeeds z] = Pr{let z ← (Recover A q₂)}[Checked z.1] := by
      rw [← projected, prEvent_map]
    have both : Pr{let z ← run}[accepts z ∧ succeeds z] = Pr{let z ← run}[succeeds z] := by
      refine prEvent_congr_of_support _ _ _ fun z hz => ?_
      exact ⟨And.right, fun hs => ⟨realLayoutRecoveryWithOriginal_checked_accept base date pm digest
        pairing bp2 messageHash keyGen key sign issuer point nondegenerate policy encodeNonce A q₂ hz hs, hs⟩⟩
    have finite : Pr{let z ← run}[succeeds z] ≠ ⊤ := prEvent_ne_top _
    refine (ENNReal.add_le_add_iff_left finite).mp ?_
    calc
      Pr{let z ← run}[succeeds z] + Pr{let z ← run}[accepts z ∧ ¬ succeeds z] =
          Pr{let z ← run}[accepts z] := by
        rw [← both, ← prEvent_eq_prEvent_and_add_prEvent_and_not run accepts succeeds]
      _ = adv (Original A) := accepted
      _ ≤ Loss (Decorate A) q₁ (q₂ + 4) + Pr{let z ← run}[succeeds z] := by rw [checked]; exact h.1
      _ = _ := add_comm _ _
  · have cost := expectedCalls_map_output Prod.snd (Coupled A q₂)
    rw [projected, ← expRuns_eq_expectedCalls, ← expRuns_eq_expectedCalls] at cost
    exact cost.symm.le.trans h.2

end DeviceBinding.AcceptedTranscript.G9
