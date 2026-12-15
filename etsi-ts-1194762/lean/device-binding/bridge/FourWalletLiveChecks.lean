-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import FourWalletSupportedPayload

/-! The other side of the four-entry boundary. Expose all local checks of
the original logical verifier and their actual oracle support. This is a
statement about the Lean verifier, without an ACL2 acceptance premise. -/
namespace DeviceBinding.AcceptedTranscript.FourWallet.Bridge
open G1 Star AnonymousEnrollment
section Native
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


/-- Native operands come from one parse, and all four replies must be
jointly reachable on the wallet's actual cache. Includes the original
request, envelope and presentation rather than a reassembled statement. -/
def LiveChecks (z : Wire) : Prop :=
  ∃ (env : Octets) (input : ByteArray) (o : Output) (answers : Fin 4 → Answer)
    (after : Cache Key Answer),
    z.1 = some (env,input) ∧
    readRegisteredWireOutput base date pm digest ctx.request env input = some o ∧
    o.request = ctx.request ∧ o.output.envelope = env ∧ o.output.presentation = input ∧
    (answers,after) ∈ support ((simulateQ roImpl (collectMixed (fun i => keyAt i o))).run z.2) ∧
    ∀ i, checkAt i o (mixedReply (keyAt i o) (answers i)) = true

theorem accepted_checks (z : Wire)
    (ok : true ∈ support (verifyWalletObservation ctx bp digest pairing z)) :
    LiveChecks ctx pairing bp digest z := by
  rcases z with ⟨_ | ⟨env,input⟩,cache⟩
  · simp [verifyWalletObservation] at ok
  cases h : readRegisteredWireOutput base date pm digest ctx.request env input with
  | none => simp [verifyWalletObservation,verifyHonestWire,h] at ok
  | some o =>
    simp only [verifyWalletObservation,verifyHonestWire,h,StateT.run_bind,StateT.run_pure,
      support_map,mem_support_bind_iff,support_pure,Set.mem_singleton_iff,Set.mem_image] at ok
    obtain ⟨_,⟨⟨replies,after⟩,reached,rfl⟩,ver⟩ := ok
    obtain ⟨rq, originalEnv, originalBytes⟩ := readRegisteredWireOutput_inputs base date pm digest h
    refine ⟨env,input,o,replies,after,rfl,h,rq,originalEnv,originalBytes,reached,?_⟩
    have every := (Bool.and_eq_true _ _).mp ver |>.2
    intro i
    exact List.all_eq_true.mp every i (by simp)

theorem checks_accepted {z : Wire} (facts : LiveChecks ctx pairing bp digest z) :
    true ∈ support (verifyWalletObservation ctx bp digest pairing z) := by
  obtain ⟨env,input,o,answers,after,returned,h,_,_,_,reached,each⟩ := facts
  rcases z with ⟨first,cache⟩
  change first = some (env,input) at returned
  subst first
  simp only [verifyWalletObservation,verifyHonestWire,h,StateT.run_bind,StateT.run_pure,
    support_map,mem_support_bind_iff,support_pure,Set.mem_singleton_iff,Set.mem_image]
  have passed : verdict o (fun i => mixedReply (keyAt i o) (answers i)) = true := by
    refine Bool.and_eq_true_iff.mpr ⟨?_,List.all_eq_true.mpr (fun i _ => each i)⟩
    simp
  exact ⟨_, ⟨(answers,after), reached, rfl⟩, passed⟩
end Native

open G9 G2 Socket OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000
variable (p : Parameters) (n : Nonce)
variable (d : {s : P256Scalar // s ≠ 0}) (exponent : (Fin 6 → BLSScalar) → BLSScalar)
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
local notation "pub" => p.publicData policy.readDisclosed n
local notation "holder" => credential d p.gen p.domain p.x (exponent (messages d))
local notation "ctx₆" => p.context policy.readDisclosed n

/-- Count a failed verifier draw even on outputs for which a different
draw might pass. The original signability and salt hypotheses are retained. -/
theorem issued_payload_checks
    (ok : p.Signable d (exponent (messages d)))
    (salts : FourWalletRetry.FrameSaltFibres ctx₆ p.digest) :
    let trial := (pub).wallet holder >>= fun z =>
      Prod.mk z <$> verifyWalletObservation ctx₆ p.bp₂ p.digest pairing z
    Pr{let x ← trial}[¬ (x.2 = true ∧ Payload p policy.readDisclosed n x.1 ∧
      LiveChecks ctx₆ pairing p.bp₂ p.digest x.1)] ≤ (2 ^ 123 : ℝ≥0∞)⁻¹ := by
  intro trial
  have bound := (p.issuedWalletOnFrames n d exponent pairing ok salts).2.2.2.1
  have law : Prod.snd <$> trial = ((pub).wallet holder >>= verifyWalletObservation ctx₆ p.bp₂ p.digest pairing) := by
    unfold trial
    rw [map_bind]
    apply congrArg
    funext z
    simp
  rw [← law, prEvent_map] at bound
  refine le_trans (le_of_eq ?_) bound
  apply prEvent_congr_of_support
  intro x supported
  obtain ⟨z,seen,s⟩ := (mem_support_bind_iff _ _ _).mp supported
  rw [support_map] at s
  obtain ⟨(_|_),accepted,rfl⟩ := s
  · simp
  · have payload := wallet_payload p policy.readDisclosed n holder z seen
    have native := accepted_checks ctx₆ pairing p.bp₂ p.digest z accepted
    simp [payload,native]

end DeviceBinding.AcceptedTranscript.FourWallet.Bridge
