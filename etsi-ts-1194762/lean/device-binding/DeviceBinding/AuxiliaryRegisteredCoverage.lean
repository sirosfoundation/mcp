-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryRegisteredLoss
import DeviceBinding.ShakeForkProbability

/-! Quadratic bit-replay success and finite auxiliary search for the same
registered original. The result stops at available response candidates. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket CanonicalFourSlot

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

abbrev SearchRecord (A : Type) (limbs reps T U : Nat) :=
  Sample × ((Family limbs reps A A × World limbs reps) × SearchCoins reps T U)

def recordPair {A : Type} {limbs reps T U : Nat} (z : SearchRecord A limbs reps T U) :
    PairReport (A × SigningLog) :=
  (z.1,(z.2.1.1 z.2.1.2).1)

theorem registered_candidate_bound {R : Type} [Fintype R] (rounds : R → SMRound)
    (indexFits : limbs * cfg.reps ≤ 65536) (GT HT : Tom) (valid : cfg.Valid)
    (k : I.K) (schemaWidth : Nat) (nonce : ByteArray)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (P : OracleComp Client Out) (parsed : ParsedBindingTail pg v) (log : SigningLog)
    (qH qG : Nat) (shaBudget : PFunctor.FreeM.IsChargeBound P clientShaCharge qH)
    (shakeBudget : IsQueryBoundP P asksShake qG) (ht hx T U : Nat) :
    let score := registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce
    let scored := fun (_ : DigestWords) => score
    let root := fun a : Obs × SigningLog => a.1.binding
    let oracleDraw := ($ᵗ World limbs cfg.reps : ProbComp _)
    let verify := fun w => observedExperiment (profile := profile) pg v secret (sha outside w) outsideShake P parsed log
    let first := firstGood scored
    let fork := changedGood root scored
    let run := registeredSearch (profile := profile) pg v outside secret outsideShake parsed P log T U
    let missed := fun z : SearchRecord Obs limbs cfg.reps T U =>
      searchMiss (valid.challengeMax.trans (by decide)) outside rounds z.2.1.1
        (fun r => score r.1.1) (fun r => root r.1.1) z.2.1.2 z.2.2
    let cost := qH + registeredVerifierShaCharge profile limbs cfg.reps
    let loss := scarcityAllowance limbs cfg.reps cfg.bc (cost+cost) (Fintype.card R) ht hx +
      trialAllowance limbs cfg.reps (Fintype.card R) ht hx T U
    let e := (Pr{let r ← oracleDraw >>= verify}[first r = true]).toReal
    let kept := Pr{let z ← run}[fork (recordPair z) = true ∧ ¬missed z]
    e ^ 2 ≤ ((qG+1 : Nat) : ℝ) * ((kept + min 1 loss).toReal + e / (2^128 : Nat)) := by
  classical
  intro score scored root oracleDraw verify first fork run missed cost loss e kept
  let realFork := Pr{let r ← oracleDraw >>= verify}[fork r = true]
  have quadratic : e^2 ≤ ((qG+1 : Nat) : ℝ) * (realFork.toReal + e / (2^128 : Nat)) :=
    mix_pair_success oracleDraw verify first fork _ _ fun w _ =>
      observedPair_acceptance (profile := profile) pg v secret (sha outside w) outsideShake P qG shakeBudget log
        GT HT valid k schemaWidth nonce parsed
  have law := (registeredSearch_observed (profile := profile) pg v outside secret outsideShake parsed P log T U).map Prod.snd
  have marginal : (recordPair <$> run) =ᵈ oracleDraw >>= verify := by
    simpa only [run,recordPair,oracleDraw,verify,map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def,bind_pure] using law
  have prob := marginal.prEvent_eq (fun r => fork r = true)
  rw [prEvent_map] at prob
  let bad := fun z : SearchRecord Obs limbs cfg.reps T U => score (recordPair z).2.1 = true ∧ missed z
  have charge : Pr{let z ← run}[bad z] ≤ loss :=
    registered_search_loss (profile := profile) pg v rounds indexFits GT HT valid k schemaWidth nonce outside
      secret outsideShake P parsed log qH shaBudget ht hx T U
  have split : realFork ≤ kept + min 1 loss := by
    rw [show realFork = Pr{let z ← run}[fork (recordPair z) = true] from prob.symm]
    let good := fun z => fork (recordPair z) = true ∧ ¬missed z
    apply (prEvent_mono run _ (fun z => good z ∨ bad z) (fun z win => ?_)).trans
    · exact (prEvent_or_le run good bad).trans (add_le_add (le_refl _) (le_min (prEvent_le_one _) charge))
    · by_cases miss : missed z
      · have accepted : score (recordPair z).2.1 = true := by
          simp only [fork,changedGood,Bool.and_eq_true,firstGood,scored] at win
          exact win.1.1.1
        exact Or.inr ⟨accepted,miss⟩
      · exact Or.inl ⟨win,miss⟩
  have finite : kept + min 1 loss ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨prEvent_ne_top _, lt_top_iff_ne_top.mp ((min_le_left 1 loss).trans_lt (by simp))⟩
  exact quadratic.trans (mul_le_mul_of_nonneg_left (add_le_add (ENNReal.toReal_mono finite split) le_rfl) (by positivity))

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
