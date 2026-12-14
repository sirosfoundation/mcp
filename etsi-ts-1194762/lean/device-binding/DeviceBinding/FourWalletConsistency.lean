-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.FourWalletModel
import DeviceBinding.FourWalletEndpoint

/-! Simultaneous satisfiability in the abstract model. The fixed replies
in this construction witness consistency only. For an actual deployment
use Parameters.issuedWallet with the registered primitive interpretations. -/
namespace DeviceBinding.AcceptedTranscript.FourWallet

open AnonymousEnrollment G9 G2 G1 Socket OracleComp OracleSpec ENNReal CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxRecDepth 9000
set_option maxHeartbeats 2400000

/-- Under structural BLS assumptions, one choice of parameters and
credential works for every fresh 32-byte nonce. In particular no condition
on a prepared holder or any run's acceptance is a premise here. -/
theorem jointlySatisfiable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (bp₁ : BlsG1) (bp₂ : BlsG2) (gen : SigGens BlsG1 6) (ped : PedGens BlsG1)
    (bpRead : readBlsG1 false (bytes pseudonymBasePointOctets) = some bp₁)
    (bp_ne : bp₂ ≠ 0)
    (cyclic : Function.Bijective (fun u : BLSScalar => u • ped.Y1))
    (distinct : ((gen.Q1 :: List.ofFn gen.H).all (fun point => point != 0 && point != gen.P1)) = true ∧
      (gen.Q1 :: List.ofFn gen.H).Nodup) :
    ∃ (p : Parameters) (d : {s : P256Scalar // s ≠ 0}) (e : BLSScalar),
      p.Signable d e ∧ FourWalletRetry.SmallSaltFibres p.digest ∧
      ∀ n : Nonce,
        let w := credential d p.gen p.domain p.x e
        let pub := p.publicData policy.readDisclosed n
        let ctx := p.context policy.readDisclosed n
        policy.issue (configuredCoreIssuer _ (p.signingKey n) (fun _ => e)) () (rawMessages d) =
          some (w.signaturePoint, w.signatureExponent) ∧
        pub.admitted w p.x ∧
        (∃ r, ∀ j, (pub.issued w r).core.points p.ped j ≠ 0) ∧
        (0 < Pr{let b ← (pub.wallet w >>= verifyWalletObservation ctx p.bp₂ p.digest pairing)}[b = true]) ∧
        (Pr{let b ← (pub.wallet w >>= verifyWalletObservation ctx p.bp₂ p.digest pairing)}[b = false]
          ≤ (2 ^ 123 : ℝ≥0∞)⁻¹) ∧
        viewDistance (pub.wallet w) (pub.simulator p.x) ≤ preparationSamplerLoss 6 + pub.stageLoss := by
  obtain ⟨p,d,e,he,denom,point,hash⟩ :=
    signableModel bp₁ bp₂ gen ped bpRead bp_ne cyclic distinct
  have ok : p.Signable d e := ⟨he, denom, point⟩
  have salts : FourWalletRetry.SmallSaltFibres p.digest := by
    rw [hash]
    intro pre v hv
    rcases hv with rfl | rfl <;> simp [p256Order]
  refine ⟨p,d,e,ok,salts,?_⟩
  intro n
  obtain ⟨issue,_,_,valid,_,_,⟨r,clean,_,_⟩,failure,privacy⟩ :=
    p.issuedWallet n d (fun _ => e) pairing ok salts
  exact ⟨issue, valid, ⟨r,clean⟩, p.positive_acceptance n d (fun _ => e) pairing ok salts, failure, privacy⟩

end DeviceBinding.AcceptedTranscript.FourWallet
