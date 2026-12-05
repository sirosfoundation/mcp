-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.EnrolledPublicGames

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket ENNReal MeasureTheory

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

/-- The retained event in the enrolled quadratic theorem is paid for by three explicit games and public hash and signing losses. -/
theorem enrolled_public_kept_bound [DecidableEq G1] [DecidableEq Tom] [SampleableType Nonce]
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (indexFits : limbs*cfg.reps ≤ 65536) (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (secret : P256Scalar) (nonzero : secret ≠ 0) (outsideShake : ByteArray → Prefix128)
    {issuanceWidth : Nat} (signedIndex : Fin issuanceWidth → Fin L) (issuedLimbs : List Nat)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray) (qH s T U V : Nat)
    (shaBudget : ∀ st n, PFunctor.FreeM.IsChargeBound (wallet st n (secret • p256Generator)) clientShaCharge qH)
    (budget : ∀ st n, IsQueryBoundP (wallet st n (secret • p256Generator)) (fun t => physicalSignCost t = true) s)
    (framed : ∀ k n (o : InnerDigestNative.Observation Out limbs cfg.reps × SigningLog),
      registeredScore (profile := profile) pg (verifier n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ salt m hn, innerMessage pg (verifier n) o.1.output = deviceMessageAddress salt m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size) :
    let cost := qH + registeredVerifierShaCharge profile limbs cfg.reps
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
    let Q := secret • p256Generator
    let Z := IssuedSearchState (↥keys → BindingDigest) I.K State Nonce L
    let setup : ProbComp Z := publicIssuedState (I := I) keys Q signedIndex issuedLimbs pre
    let run := fun (z : Z) => bbsCont (profile := profile) (T := T) (U := U) (V := V) pg verifier parsed
      (bbsOutsideBytes z.1) secret outsideShake wallet [] z.2.2.1.1 z.2.2.2
    let coeffs := fun (z : Z) => bbsRelationVectorsAt (profile := profile) pg verifier encodeNonce GT HT valid
      schemaWidth (bbsOutsideBytes z.1) secret z.2.1 z.2.2.2
    let strong := fun (z : Z) => registeredStrongDraw (profile := profile) pg (verifier z.2.2.2) GT HT valid
      z.2.1 schemaWidth (encodeNonce z.2.2.2) (bbsOutsideBytes z.1) outsideShake (parsed z.2.2.2)
      (wallet z.2.2.1.1 z.2.2.2) secret fallback
    let completeRun := (do let ext ← $ᵗ (↥keys → BindingDigest)
                           let r ← issuanceRun (I := I) Q signedIndex issuedLimbs pre
                             (bbsCont (profile := profile) (T := T) (U := U) (V := V) pg verifier parsed
                               (bbsOutsideBytes ext) secret outsideShake wallet [])
                           pure (ext,r))
    Pr{let z ← completeRun}[bbsKeptAt (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth
          (bbsOutsideBytes z.1) z.2.1 z.2.2.1.2 z.2.2.2 ∧
        bbsMainAt (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
          (bbsOutsideBytes z.1) secret z.2.1 z.2.2.1.2 z.2.2.2] ≤
      (adv (setup >>= strong) + s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞))) +
      (adv (relExp [GT,HT] (setup >>= fun z => (fun r => (coeffs z r).1) <$> run z)) +
       adv (relExp [pg.Y0,pg.Y1] (setup >>= fun z => (fun r => (coeffs z r).2) <$> run z))) +
      (deviceTrialLoss limbs T U (Fintype.card (PARoles profile)) (cost+cost) +
       V * ((((4*cost+3) * ((4*cost+3)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹))) := by
  intro cost
  obtain ⟨footprint,h⟩ := enrolledIssuance_kept_recovery_le (profile := profile) pg verifier parsed encodeNonce
    indexFits GT HT valid schemaWidth secret outsideShake signedIndex issuedLimbs pre wallet [] qH T U V shaBudget
  refine ⟨footprint, fun keys incl => ?_⟩
  intro Q Z setup run coeffs strong completeRun
  have named := enrolled_recovery_games (profile := profile) pg verifier parsed encodeNonce indexFits GT HT valid
    schemaWidth keys secret nonzero outsideShake signedIndex issuedLimbs pre wallet fallback s T U V budget framed
  exact (h keys incl).trans (add_le_add named le_rfl)

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
