-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.EnrolledIssuancePublicCollision

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket ENNReal

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

/-- Signature recovery or a selected commitment conflict on the very same record. -/
def bbsRecoveryAt {T U V : Nat}
    (encodeNonce : Nonce → ByteArray) (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (k : I.K) (n : Nonce) (r : BbsRecord Out limbs cfg.reps T U V) : Prop :=
  let fits := valid.challengeMax.trans (by decide : 128 ≤ 256)
  let v := verifier n
  let score := registeredScore (profile := profile) pg v GT HT valid k schemaWidth (encodeNonce n)
  let table := bbsOutside outside r.1.1
  let views := selectedViews (T := T) (U := U) fits table (scheduledRound profile) score (fun o => o.binding) r.2
  let second := bbsSecond pg v outside score r.1.2.2 r.2.2.1.2 r.1.1 r.1.2.1
  selectedRecovery pg v table GT HT valid views (secret • p256Generator)
      (selectedFromSecond pg v views.original second)

/-- Eliminate both hash bad events from the kept term without changing the original, the issuance log, or the recovered candidate. -/
theorem enrolledIssuance_kept_recovery_le
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (indexFits : limbs*cfg.reps ≤ 65536) (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128) {issuanceWidth : Nat} (signedIndex : Fin issuanceWidth → Fin L)
    (issuedLimbs : List Nat)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (log : SigningLog) (qH T U V : Nat)
    (budget : ∀ st n, PFunctor.FreeM.IsChargeBound (wallet st n (secret • p256Generator)) clientShaCharge qH) :
    let cost := qH + registeredVerifierShaCharge profile limbs cfg.reps
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      let run := (do
        let ext ← $ᵗ (↥keys → BindingDigest)
        let r ← issuanceRun (I := I) (secret • p256Generator) signedIndex issuedLimbs pre
          (bbsCont (profile := profile) (T := T) (U := U) (V := V) pg verifier parsed (bbsOutsideBytes ext)
            secret outsideShake wallet log)
        pure (ext,r))
      let kept := fun (z : (↥keys → BindingDigest) × I.K × ((State × List (Fin L → BLSScalar)) × Nonce) × BbsRecord Out limbs cfg.reps T U V) =>
        bbsKeptAt (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth
          (bbsOutsideBytes z.1) z.2.1 z.2.2.1.2 z.2.2.2
      Pr{let z ← run}[kept z ∧ bbsMainAt (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
        (bbsOutsideBytes z.1) secret z.2.1 z.2.2.1.2 z.2.2.2] ≤
      Pr{let z ← run}[kept z ∧ bbsRecoveryAt (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth
        (bbsOutsideBytes z.1) secret z.2.1 z.2.2.1.2 z.2.2.2] +
        (deviceTrialLoss limbs T U (Fintype.card (PARoles profile)) (cost+cost) +
         V * ((((4*cost+3) * ((4*cost+3)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹))) := by
  intro cost
  obtain ⟨footprint,bound⟩ := enrolledIssuance_public_collisions_le (profile := profile)
    pg verifier parsed encodeNonce indexFits GT HT valid schemaWidth secret outsideShake signedIndex issuedLimbs
    pre wallet log qH T U V budget
  refine ⟨footprint, fun keys incl => ?_⟩
  intro run kept
  let Z := (↥keys → BindingDigest) × I.K × ((State × List (Fin L → BLSScalar)) × Nonce) × BbsRecord Out limbs cfg.reps T U V
  let recover := fun z : Z => bbsRecoveryAt (profile := profile) pg verifier encodeNonce GT HT valid schemaWidth
    (bbsOutsideBytes z.1) secret z.2.1 z.2.2.1.2 z.2.2.2
  let bad := fun z : Z => bbsHashBadAt (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
    (bbsOutsideBytes z.1) z.2.1 z.2.2.1.2 z.2.2.2
  apply le_trans (b := Pr{let z ← run}[(kept z ∧ recover z) ∨ bad z])
  · apply prEvent_mono
    intro z h
    obtain ⟨hk, hmain⟩ := h
    change recover z ∨ bad z at hmain
    exact hmain.elim (fun h => Or.inl ⟨hk,h⟩) Or.inr
  · exact (prEvent_or_le run _ _).trans (add_le_add le_rfl (bound keys incl))

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
