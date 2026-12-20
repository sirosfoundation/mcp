-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryEnrolledSchedule

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket CanonicalFourSlot

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

/-- Acceptance in the registered, shared-SHA experiment is bounded by the
physical-signature/local-conflict outcome, selected original SHA collisions,
and failure to attribute the original commitments to the enrolled public key.
All three events are restricted to successful finite extraction schedules.
The theorem charges attribution failure explicitly and does not assume that
the supplied opening selector succeeds. The outside SHA/SHAKE tables are fixed. -/
theorem enrolled_registered_bound (indexFits : limbs*cfg.reps ≤ 65536) (GT HT : Tom) (valid : cfg.Valid)
    (k : I.K) (schemaWidth : Nat) (nonce : ByteArray)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (wallet : OracleComp Client Out) (parsed : ParsedBindingTail pg v) (log : SigningLog)
    (qH qG : Nat) (shaBudget : PFunctor.FreeM.IsChargeBound wallet clientShaCharge qH)
    (shakeBudget : IsQueryBoundP wallet asksShake qG) (ht hx T U : Nat) (Q : P256Point)
    (core : SearchRecord Obs limbs cfg.reps T U → DeviceOpenings)
    (framed : ∀ o : Obs × SigningLog, registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce o = true →
      ∃ s n hn, innerMessage pg v o.1.output = deviceMessageAddress s n hn ∧ 16 ≤ n.size ∧ 32 ≤ hn.size) :
    let fits := valid.challengeMax.trans (by decide : 128 ≤ 256)
    let score := registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce
    let rounds := scheduledRound profile
    let run := registeredSearch (profile := profile) pg v outside secret outsideShake parsed wallet log T U
    let views := selectedViews (T := T) (U := U) fits outside rounds score (fun o => o.binding)
    let kept := fun z : SearchRecord Obs limbs cfg.reps T U =>
      changedGood (fun o : Obs × SigningLog => o.1.binding) (fun _ => score) (recordPair z) = true ∧
        ¬searchMiss fits outside rounds z.2.1.1 (fun p => score p.1.1) (fun p => p.1.1.1.binding) z.2.1.2 z.2.2
    let cost := qH + registeredVerifierShaCharge profile limbs cfg.reps
    let loss := scarcityAllowance limbs cfg.reps cfg.bc (cost+cost) (Fintype.card (PARoles profile)) ht hx +
      trialAllowance limbs cfg.reps (Fintype.card (PARoles profile)) ht hx T U
    let verify := fun w => observedExperiment (profile := profile) pg v secret (sha outside w) outsideShake wallet parsed log
    let oracleDraw := ($ᵗ World limbs cfg.reps : ProbComp _)
    let e := (Pr{let r ← oracleDraw >>= verify}[firstGood (fun _ => score) r = true]).toReal
    let outcome := fun z => selectedRecovery pg v outside GT HT valid (views z) Q (core z) ∨
      selectedCollision pg v rounds (sha outside z.2.1.2) parsed (views z) ∨
      ¬ enrolledOpenings pg v (views z).original Q (core z)
    e^2 ≤ ((qG+1 : Nat) : ℝ) *
      ((Pr{let z ← run}[kept z ∧ outcome z] + min 1 loss).toReal + e / (2^128 : Nat)) := by
  classical
  intro fits score rounds run views kept cost loss verify oracleDraw e outcome
  have bound := registered_candidate_bound (profile := profile) pg v rounds indexFits GT HT valid k schemaWidth nonce
    outside secret outsideShake wallet parsed log qH qG shaBudget shakeBudget ht hx T U
  have equal : Pr{let z ← run}[kept z] = Pr{let z ← run}[kept z ∧ outcome z] := by
    apply le_antisymm
    · apply prEvent_mono_of_support
      intro z sampled good
      refine ⟨good,?_⟩
      by_cases existsOpen : enrolledOpenings pg v (views z).original Q (core z)
      · rcases enrolled_schedule_recovers (profile := profile) pg v indexFits outside secret outsideShake parsed wallet
          log GT HT valid k schemaWidth nonce z sampled framed good.1 good.2 Q (core z) existsOpen with recovered | collision
        · exact Or.inl recovered
        · exact Or.inr (Or.inl collision)
      · exact Or.inr (Or.inr existsOpen)
    · exact prEvent_mono run _ _ fun _ h => h.1
  rw [← equal]
  exact bound

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
