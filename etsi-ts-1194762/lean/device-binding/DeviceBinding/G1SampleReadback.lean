-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1WalletCompleteness
import DeviceBinding.G1SamplePrior

/-! # The registered BBS wire exposes a usable pairing sample

Use the original output octets, including absence and rejection.
The sample reader takes public registration, an envelope and
presentation and a pairing test. It ignores the final oracle table.
Every supported successful re-verification implies that the reader
produces a valid sample at the actual issuer. -/

namespace DeviceBinding.AcceptedTranscript.G1.Adaptive

open G9 CanonicalFourSlot G2 Socket OracleComp OracleSpec ENNReal MeasureTheory BbsVectorPrivacy

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000

variable {L N U k limbs : ℕ} {base : BbsEphRequest limbs N L}
    {date : DateRangePortConfig N} {pm : PolynomialPseudonymPortConfig N k}
    (ctx : RegisteredFrameContext base date pm)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (bp : BlsG2) (digest : ByteArray → BindingDigest)

local notation "Sample" => IssuerSample BlsG1
local notation "Wire" => WireObservation limbs base.transfer
local notation "Output" => RegisteredWireOutput base date pm digest
local notation "O" => (fun o : Output => RegisteredWireOutput.original o)
local notation "W" => (fun o : Output => RegisteredWireOutput.width o)
local notation "V" => registeredScalarPorts base pairing bp O W date pm (originalScalarReads base date pm digest)
local notation "D" => runtimeDevicePort base O
local notation "M" => (deviceSignatureRepresentative ∘ digest)
local notation "keyAt" => keys (deviceCodec base) V D
local notation "checkAt" => nativeCheckAt (profile := Profile.sharedBit) (deviceCodec base) V D
  p256_order_annihilates M base.pedersen tomGT tomHT
local notation "Answer" => MixedChallenge Profile.sharedBit limbs base.transfer.reps base.transfer.bc
local notation "verdict" => nativeAccepts (profile := Profile.sharedBit) (deviceCodec base) V D
  p256_order_annihilates M base.pedersen tomGT tomHT (fun _ => true) (fun _ => True)

def pointsAt (o : Output) : Option (BlsG1 × BlsG1) :=
  let s := BbsPortStatement.ofNative L N o.output.bbs.statement
  some (s.Abar,s.Bbar)

theorem sampleAt {o : Output} (answers : Fin 4 → Answer)
    (ha : verdict o (fun i => mixedReply (keyAt i o) (answers i)) = true) :
    readSample (base.pairingData pairing bp) (pointsAt digest o) ≠ none := by
  have all := (Bool.and_eq_true _ _).mp ha |>.2
  have first := List.all_eq_true.mp all 0 (by decide)
  have he := bbsSlot_transport (profile := Profile.sharedBit) pairing bp M o _ _ _ rfl rfl rfl
  change checkAt 0 o (mixedReply (keyAt 0 o) (answers 0)) = true at first
  rw [he.1] at first
  exact readSample_of_accepts (base.pairingData pairing bp) ((he.2 _).symm.trans first)

/-- Public projection of the two points from the registered reader.
No oracle completion or signing key is supplied. -/
noncomputable def wireSample (z : Wire) : Option Sample :=
  match z.1 with
  | none => none
  | some (env,input) =>
    readSample (base.pairingData pairing bp)
      ((readRegisteredWireOutput base date pm digest ctx.request env input).bind (pointsAt digest))

theorem wireSample_valid (x : BLSScalar) (key : base.issuer = x • bp)
    (nd : ∀ a, pairing a bp = 0 → a = 0) {z : Wire} {s : Sample}
    (hit : wireSample ctx pairing bp digest z = some s) : s.Valid x := by
  rcases z with ⟨_ | ⟨env,input⟩,cache⟩
  · contradiction
  · exact readSample_valid (base.pairingData pairing bp) x key nd hit

theorem accepted_exposes (z : Wire)
    (ok : true ∈ support (verifyWalletObservation ctx bp digest pairing z)) :
    wireSample ctx pairing bp digest z ≠ none := by
  rcases z with ⟨_ | ⟨env,input⟩,cache⟩
  · simp [verifyWalletObservation] at ok
  cases h : readRegisteredWireOutput base date pm digest ctx.request env input with
  | none =>
    simp [verifyWalletObservation,verifyHonestWire,h] at ok
  | some o =>
    simp only [verifyWalletObservation,verifyHonestWire,h,StateT.run_bind,StateT.run_pure,
      support_map,mem_support_bind_iff,support_pure,Set.mem_singleton_iff,Set.mem_image] at ok
    obtain ⟨_,⟨⟨replies,_⟩,_,rfl⟩,ver⟩ := ok
    simp only [wireSample,h]
    exact sampleAt pairing bp digest replies ver

/-- All misses, including aborts, are charged to the ordinary
verification experiment on the same view. -/
theorem wire_miss_le (draw : ProbComp Wire) :
    Pr{let z ← draw}[wireSample ctx pairing bp digest z = none] ≤
      Pr{let b ← (draw >>= verifyWalletObservation ctx bp digest pairing)}[b = false] := by
  classical
  rw [prEvent_eq_tsum_ite,prEvent_bind_eq_tsum]
  refine tsum_le_tsum (fun z => ?_)
  split
  next miss =>
    have fail : Pr{let b ← verifyWalletObservation ctx bp digest pairing z}[b = false] = 1 := by
      refine (prEvent_eq_one_iff _ _).mpr ?_
      rintro (_|_) hb
      · rfl
      · exact (accepted_exposes ctx pairing bp digest z hb miss).elim
    rw [fail,mul_one]
  next => exact zero_le


/-- Any generator of views within δ of a reference distribution
yields a generator of public samples, with failure at most δ plus
the full honest abort-or-rejection mass. No efficiency assumption is
built into either the candidate distribution or the reader. -/
theorem wire_miss_transfer (real candidate : ProbComp Wire) (ε δ : ℝ≥0∞)
    (honest : Pr{let b ← (real >>= verifyWalletObservation ctx bp digest pairing)}[b = false] ≤ ε)
    (sim : viewDistance real candidate ≤ δ) :
    Pr{let z ← candidate}[wireSample ctx pairing bp digest z = none] ≤ ε + δ := by
  let : MeasurableSpace Wire := ⊤
  let event := fun z => wireSample ctx pairing bp digest z = none
  have bound := (measure_absDiff_apply_le_measureETVDist real candidate
    (s := {z | event z}) MeasurableSet.of_discrete).trans sim
  rw [← prEvent_eq_evalDist_of_discrete real event,
    ← prEvent_eq_evalDist_of_discrete candidate event] at bound
  exact (ENNReal.absDiff_le_iff.mp bound).2.trans
    (add_le_add ((wire_miss_le ctx pairing bp digest real).trans honest) le_rfl)

end DeviceBinding.AcceptedTranscript.G1.Adaptive
