-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.LiveSeparateAuthentication
import DeviceBinding.LiveIssuerMixture

/-! # The external credential oracle through separate root and derivation queries

A BBS challenger cannot supply its secret key to the compiled presentation
adversary. Its signing port is carried outside both the derivation cache and
the typed tuple-padding cache. Serving the enrollment policy commutes exactly
with these stateful translations.
-/
namespace DeviceBinding.CanonicalFourSlot
open OracleComp OracleSpec Socket Signing.ReplayAuxiliary DeviceBinding.DerivedAuxiliary
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

variable {G1 Out : Type} {L limbs : Nat} {profile : Profile} {cfg : TransferConfig}

noncomputable def openSeparateProver (valid : cfg.Valid)
    (P : LiveSeparateDeviceProver limbs cfg.reps G1 Out L) : LiveNativeProver profile limbs cfg.reps cfg.bc G1 Out L := by
  let h : cfg.bc ≤ 384 := valid.challengeMax.trans (by decide)
  letI := Signing.sampleableDiscardedDeviceBits profile limbs cfg.reps cfg.bc h
  exact fun Q => Prod.fst <$> (simulateQ (relay (Signing.restoreRawTupleImpl
    (Signing.rawDeviceTupleEquiv profile limbs cfg.reps cfg.bc h)))
      (Prod.fst <$> (simulateQ (relay forwardImpl) (P Q)).run emptyTranslation)).run (fun _ => none)

private theorem serve_eq_resolve {A : Type} {aux : OracleSpec A} (I : Issuer BLSScalar G1 L) (k : I.K)
    (indices : Fin limbs → Fin L) (values : List Nat) :
    serveEnrolled (aux := aux) I k indices values = resolve (enrolledReply I k indices values) := by
  funext t
  cases t <;> rfl

theorem serving_openSeparateProver (I : Issuer BLSScalar G1 L) (k : I.K) (valid : cfg.Valid)
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) (indices : Fin limbs → Fin L)
    (client : I.PK → LiveSeparateDeviceProver limbs cfg.reps G1 Out L) :
    compiledLiveProver (profile := profile) (cfg := cfg) k width indices
      (fun pk => openSeparateProver valid (client pk)) =
    restoreSeparateDeviceProver (profile := profile) valid (serveSeparateDeviceProver I k indices cfg.bx width client) := by
  funext Q
  simp only [compiledLiveProver, serveSeparateDeviceProver, serve_eq_resolve, openSeparateProver,
    restoreSeparateDeviceProver, Signing.restoreRawTuple, StateT.run'_eq, forward, simulateQ_map, StateT.run_map, relay_fixed]

/-- The device challenger forwards only the calls made after the independent
credential setup. Private draws of a BBS key leave its signing log untouched. -/
theorem strongForgeExperiment_mixture {F Point Msg A : Type} [Field F] [Fintype F]
    [AddCommGroup Point] [Module F Point] (xModOrder : Point → F) (G : Point) (hash : Msg → F)
    (draw : ProbComp A) (attacker : A → Point → OracleComp (Signing.SigningSpec F Msg)
      (Msg × Signing.Signature F)) :
    (draw >>= fun a => Signing.strongForgeExperiment xModOrder G hash (attacker a)) =ᵈ
      Signing.strongForgeExperiment xModOrder G hash (fun Q => do
        let a ← embed (Aux := Msg →ₒ Option (Signing.Signature F)) draw
        attacker a Q) := by
  have coins {B : Type} (p : ProbComp B) (d : F) (log : Signing.Log F Msg) :
      (simulateQ (Signing.signingImpl xModOrder G hash d)
        (embed (Aux := Msg →ₒ Option (Signing.Signature F)) p)).run log =
        (fun a => (a, log)) <$> p := by
    induction p using OracleComp.inductionOn with
    | pure a => simp [embed]
    | query_bind n next ih =>
      simp only [embed, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind] at *
      change (((fun a => (a,log)) <$> (liftM (unifSpec.query n) : ProbComp _)) >>= _) = _
      erw [bind_map_left]
      exact bind_congr ih
  simp only [Signing.strongForgeExperiment, simulateQ_bind, StateT.run_bind, coins, bind_map_left, bind_assoc]
  apply EvalDistEq.bind_bind_swap

end DeviceBinding.CanonicalFourSlot
