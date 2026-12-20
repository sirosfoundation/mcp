-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.LiveIssuerAttribution

/-! # The registered presentation's BBS forgery reduction

After sampling the verifier nonce, the same enrolled issuer remains available
through physical presentation replays. A signature outside its enrollment
policy and at its own domain is charged to the ordinary BBS forgery game.
Core and binding breaks and signatures under another domain remain separate.
-/
namespace DeviceBinding.CanonicalFourSlot
open OracleComp OracleSpec Socket Star ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

variable {G1 Tom State Out Nonce : Type} {L limbs coreCount : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
variable [SampleableType Nonce]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1) (messageHash : ByteArray → P256Scalar) (GT HT : Tom)
variable (vs : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg) (sg : SigGens G1 L)
variable (secret : P256Scalar) (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
variable (indices : Fin limbs → Fin L)
variable (before : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
variable (client : State → Nonce → I.PK → LiveNativeProver profile limbs cfg.reps cfg.bc G1 Out L) (q : Nat)

local notation "registered" => registeredLimbs cfg.bx width (secret • p256Generator)
local notation "draw" => fun k => (preNonceDraw I k (secret • p256Generator) indices registered before :
    ProbComp ((State × IssuedVectors L) × Nonce))
local notation "prover" => fun k st n => compiledLiveProver (cfg := cfg) k width indices (client st n)

open Classical in
noncomputable def issuerCandidateWin (k : I.K) (z : (Fin L → BLSScalar) × G1 × BLSScalar) : Bool :=
  decide (SigEq sg (I.dom (I.pk k)) (I.sk k) z.1 z.2.1 z.2.2 ∧
    OffPolicy (I := I) k indices registered (I.dom (I.pk k)) z.1)

theorem enrolledPresentationBreak_forge (generators : ∀ n, (vs n).core.sg = sg) :
    let breaks := fun k => draw k >>= fun row => livePolicyBreak pg messageHash GT HT (vs row.2)
      (prover k row.1.1 row.2) secret k indices registered q
    let residual := fun k => draw k >>= fun row => residualCredentialTrial pg messageHash GT HT (vs row.2)
      (prover k row.1.1 row.2) secret k q
    let R := fun pk => acrossNonceCandidate pg messageHash GT HT vs secret before client pk q
    Pr{let b ← I.keyGen >>= breaks}[b = true] ≤ Pr{let b ← I.keyGen >>= residual}[b = true] +
      Pr{let b ← forgeExp I sg (fun pk => simulateQ (forwardEnrollment indices registered) (R pk))}[b = true] := by
  classical
  intro breaks residual R
  let score := fun k => issuerCandidateWin (I := I) (cfg := cfg) sg secret width indices k
  let candidate := fun k => draw k >>= fun row =>
    score k <$> nativeCredentialTrial pg messageHash GT HT (vs row.2) secret (prover k row.1.1 row.2) q
  have split : Pr{let b ← I.keyGen >>= breaks}[b = true] ≤ Pr{let b ← I.keyGen >>= residual}[b = true] +
        Pr{let b ← I.keyGen >>= candidate}[b = true] := by
    refine prEvent_bind_le_add_of_forall_le _ _ _ _ _ _ _ fun k => ?_
    unfold breaks residual candidate
    refine prEvent_bind_le_add_of_forall_le _ _ _ _ _ _ _ fun row => ?_
    have h := livePolicyBreak_residual_or_forge pg messageHash GT HT (vs row.2) (prover k row.1.1 row.2)
      secret k indices registered q
    simpa only [generators row.2, score, issuerCandidateWin, prEvent_norm, decide_eq_true_eq] using h
  have physical (k : I.K) : candidate k = score k <$> (Prod.fst <$>
      (simulateQ (singleEnrollmentSignImpl I k indices registered) (R (I.pk k))).run []) := by
    rw [acrossNonceCandidate_projection pg messageHash GT HT vs secret before client k q width indices]
    simp only [candidate, map_bind]
  have standard := acrossNonceCandidate_forge pg messageHash GT HT vs secret client before sg q width indices
  dsimp only at standard
  apply split.trans
  refine add_le_add le_rfl ?_
  simpa only [physical, score, issuerCandidateWin, R, prEvent_norm, decide_eq_true_eq] using standard

end DeviceBinding.CanonicalFourSlot
