-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1SampleReadback

/-! # The BBS pairing sample as a simulation resource

Two explicit distribution transformations at a fixed public registration.
Project the public first two points from a candidate view. In the reverse
direction test a candidate pair and rerandomize on success, reporting
abort on failure. Only the analysis uses the issuer exponent. The
transformations neither assert an efficient sample generator from the
public key alone nor reduce pair generation to a hardness assumption. -/

namespace DeviceBinding.AcceptedTranscript.G1.Adaptive

open G9 CanonicalFourSlot G2 Socket OracleComp OracleSpec ENNReal MeasureTheory BbsVectorPrivacy

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000

variable {L N U k limbs : ℕ} {base : BbsEphRequest limbs N L}
    {date : DateRangePortConfig N} {pm : PolynomialPseudonymPortConfig N k}
    {ctx : RegisteredFrameContext base date pm}
    (pub : PublicParameters ctx U)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

abbrev PairSource := ProbComp (Option (BlsG1 × BlsG1))
local notation "Wire" => WireObservation limbs base.transfer
local notation "PD" => base.pairingData pairing pub.bp₂

/-- External data only. The table component is unused. -/
noncomputable def proposedPoints (z : Wire) : Option (BlsG1 × BlsG1) :=
  match z.1 with
  | none => none
  | some (env,input) =>
    (readRegisteredWireOutput base date pm pub.digest ctx.request env input).bind (pointsAt pub.digest)

noncomputable def pairMiss (src : PairSource) : ℝ≥0∞ :=
  Pr{let item ← src}[readSample PD item = none]

noncomputable def simulatePair (item : Option (BlsG1 × BlsG1)) : ProbComp Wire :=
  match readSample PD item with
  | none => pure (none,fun _ => none)
  | some t => pub.sampleSimulatorAfter (fun _ => none) t

noncomputable def usingSource (src : PairSource) : ProbComp Wire :=
  src >>= simulatePair pub pairing

theorem projection (z : Wire) :
    readSample PD (proposedPoints pub z) = wireSample ctx pairing pub.bp₂ pub.digest z := by
  rcases z with ⟨_ | ⟨env,input⟩,cache⟩ <;> rfl

theorem fromView (real candidate : ProbComp Wire) (ε δ : ℝ≥0∞)
    (honest : Pr{let b ← (real >>= verifyWalletObservation ctx pub.bp₂ pub.digest pairing)}[b = false] ≤ ε)
    (sim : viewDistance real candidate ≤ δ) :
    pairMiss pub pairing (proposedPoints pub <$> candidate) ≤ ε + δ := by
  rw [pairMiss,prEvent_map]
  simp only [projection]
  exact wire_miss_transfer ctx pairing pub.bp₂ pub.digest real candidate ε δ honest sim

theorem pair_suffices (src : PairSource) (x : BLSScalar)
    (key : base.issuer = x • pub.bp₂) (nd : ∀ a, pairing a pub.bp₂ = 0 → a = 0) :
    viewDistance (pub.simulator x) (usingSource pub pairing src) ≤ pairMiss pub pairing src := by
  let : MeasurableSpace Wire := ⊤
  let : MeasurableSpace (Option (BlsG1 × BlsG1)) := ⊤
  let bad : Set (Option (BlsG1 × BlsG1)) := {item | readSample PD item = none}
  have replace : (src >>= fun _ => pub.simulator x) =ᵈ pub.simulator x :=
    EvalDistEq.bind_const _ _
  have split := measureETVDist_bind_bind_le_of_bad src (fun _ => pub.simulator x)
    (simulatePair pub pairing) Measurable.of_discrete Measurable.of_discrete
    (bad := bad) MeasurableSet.of_discrete 0 ?_
  · refine (measureETVDist_congr replace.symm EvalDistEq.rfl).trans_le ?_
    rw [pairMiss,prEvent_eq_evalDist_of_discrete]
    simpa only [zero_mul,add_zero,bad,usingSource] using split
  apply ae_evalDist_of_forall_mem_support src
  intro item _ good
  have somePair : readSample PD item ≠ none := good
  obtain ⟨s,hs⟩ := Option.ne_none_iff_exists'.mp somePair
  have valid := readSample_valid PD x key nd hs
  have h := pub.sampleSimulatorAfter_law (fun _ => none) s x valid
  rw [PublicParameters.simulatorAfter_empty] at h
  simp only [simulatePair,hs]
  exact (measureETVDist_congr EvalDistEq.rfl h).trans_le (measureETVDist_self _).le

theorem fromPair (src : PairSource) (x : BLSScalar)
    (key : base.issuer = x • pub.bp₂) (nd : ∀ a, pairing a pub.bp₂ = 0 → a = 0)
    (real : ProbComp Wire) (δ : ℝ≥0∞) (sim : viewDistance real (pub.simulator x) ≤ δ) :
    viewDistance real (usingSource pub pairing src) ≤ δ + pairMiss pub pairing src := by
  let : MeasurableSpace Wire := ⊤
  exact (measureETVDist_triangle _ (pub.simulator x) _).trans
    (add_le_add sim (pair_suffices pub pairing src x key nd))

/-- The two directions use the same registered wallet and observation.
The supplier can be randomized, and its failure is charged unconditionally.
No admission restriction is silently added to a proposed simulation. -/
theorem resource_bounds (w : PrivateCredential L) (x : BLSScalar)
    (key : base.issuer = x • pub.bp₂) (nd : ∀ a, pairing a pub.bp₂ = 0 → a = 0)
    (ε : ℝ≥0∞)
    (honest : Pr{let b ← (pub.wallet w >>= verifyWalletObservation ctx pub.bp₂ pub.digest pairing)}[
      b = false] ≤ ε)
    (disclosed : pub.disclosedMatches w) (nym : pub.nymMatches w) (adm : pub.admitted w x)
    (hHT : tomHT ≠ 0) (hEntries : 0 < limbs * base.transfer.reps) :
    (∀ candidate, pairMiss pub pairing (proposedPoints pub <$> candidate) ≤
      ε + viewDistance (pub.wallet w) candidate) ∧
    (∀ src, viewDistance (pub.wallet w) (usingSource pub pairing src) ≤
      preparationSamplerLoss N + pub.stageLoss + pairMiss pub pairing src) := by
  exact ⟨fun candidate => fromView pub pairing _ candidate _ _ honest le_rfl,
    fun src => fromPair pub pairing src x key nd _ _
      (pub.registeredFourEntryPrivacy w x disclosed nym adm hHT hEntries)⟩

end DeviceBinding.AcceptedTranscript.G1.Adaptive
