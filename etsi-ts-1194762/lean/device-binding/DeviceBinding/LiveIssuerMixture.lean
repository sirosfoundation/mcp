-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.LiveIssuerForgedPresentation

/-! # Drawing an independent device inside a single credential forgery game -/
namespace DeviceBinding.CanonicalFourSlot
open OracleComp OracleSpec Socket Signing.ReplayAuxiliary
variable {F G Choice Out : Type} {L : Nat}

private theorem signingCoins_run (I : Issuer F G L) (k : I.K) (p : ProbComp Out) (initial : List (Fin L → F)) :
    (simulateQ (signImpl I k) (embed (Aux := SignSpec F G L) p)).run initial = (fun z => (z,initial)) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [embed]
  | query_bind n next ih =>
    simp only [embed, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind] at *
    change (((fun a => (a,initial)) <$> (liftM (unifSpec.query n) : ProbComp _)) >>= _) = _
    erw [bind_map_left]
    exact bind_congr ih

variable [Field F] [AddCommGroup G] [Module F G]
/-- The device reduction can sample its key from its own coins, after the
credential challenger has sampled the BBS key and before any issuance. -/
theorem forgeExp_mixture (I : Issuer F G L) (sg : SigGens G L) (draw : ProbComp Choice)
    (R : Choice → I.PK → OracleComp (unifSpec + SignSpec F G L) ((Fin L → F) × G × F)) :
    (draw >>= fun d => forgeExp I sg (R d)) =ᵈ forgeExp I sg (fun pk => do
      let d ← embed (Aux := SignSpec F G L) draw
      R d pk) := by
  simp only [forgeExp, simulateQ_bind, StateT.run_bind, signingCoins_run, bind_map_left, bind_assoc]
  apply EvalDistEq.bind_bind_swap

section Registered
variable {G1 Tom State Output Nonce : Type} {limbs coreCount : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
variable [SampleableType Nonce] {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (hash : ByteArray → P256Scalar) (GT HT : Tom)
variable (vs : Nonce → PreNonceVerifier G1 Tom Output limbs coreCount L cfg I pg) (sg : SigGens G1 L)
variable (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) (indices : Fin limbs → Fin L)
variable (before : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
variable (client : State → Nonce → I.PK → LiveNativeProver profile limbs cfg.reps cfg.bc G1 Output L) (q : Nat)

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

theorem randomDevicePresentationBreak_forge (fixedGenerators : ∀ n, (vs n).core.sg = sg) :
    let keys := Signing.sampleSigningKey P256Scalar
    let values := fun d : {s : P256Scalar // s ≠ 0} => registeredLimbs cfg.bx width (d.val • p256Generator)
    let draw := fun d : {s : P256Scalar // s ≠ 0} => fun k =>
      (preNonceDraw I k (d.val • p256Generator) indices (values d) before : ProbComp ((State × IssuedVectors L) × Nonce))
    let prover := fun k st n => compiledLiveProver (cfg := cfg) k width indices (client st n)
    let breaks := fun d : {s : P256Scalar // s ≠ 0} => fun k => draw d k >>= fun row =>
      livePolicyBreak pg hash GT HT (vs row.2) (prover k row.1.1 row.2) d.val k indices (values d) q
    let residual := fun d : {s : P256Scalar // s ≠ 0} => fun k => draw d k >>= fun row =>
      residualCredentialTrial pg hash GT HT (vs row.2) (prover k row.1.1 row.2) d.val k q
    let R := fun (d : {s : P256Scalar // s ≠ 0}) pk => simulateQ (forwardEnrollment indices (values d))
      (acrossNonceCandidate pg hash GT HT vs d.val before client pk q)
    Pr{let b ← keys >>= fun d => I.keyGen >>= breaks d}[b = true] ≤
      Pr{let b ← keys >>= fun d => I.keyGen >>= residual d}[b = true] +
      Pr{let b ← forgeExp I sg (fun pk => do let d ← embed (Aux := SignSpec BLSScalar G1 L) keys; R d pk)}[b = true] := by
  intro keys values draw prover breaks residual R
  rw [← (forgeExp_mixture I sg keys R).prEvent_eq (· = true)]
  apply prEvent_bind_le_add_of_forall_le
  intro d
  exact enrolledPresentationBreak_forge pg hash GT HT vs sg d.val width indices before client q fixedGenerators

end Registered
end DeviceBinding.CanonicalFourSlot
