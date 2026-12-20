-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.ServicePrefix
import Socket.Credential.AverageVariation

/-! # Public signing reduction for a history of prior shows

One conditional state comparison suffices. The analysis can use the
issuer key in its price. The client cannot access this price or key.
The external signing log stays with the challenger. -/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Pair.Service
open Star FirstAccepting Rewinding

variable {F G Msg H Chal Out B : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Nonce R₁ R₂ T : Type} [SampleableType Nonce]
variable (X : Pair I G Msg S)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L)
  (J : FreshSigner I R₁ R₂ T)
  (real : I.Key → A.St → Cache H Chal → ProbComp (B × A.St × Cache H Chal))
  (ideal : I.Public → A.St → Cache H Chal → ProbComp (A.St × Cache H Chal))
  (q₂ : ℕ)

set_option maxHeartbeats 550000

open MeasureTheory in
theorem continuation_cost {d : ℕ} (hd : HashMult S d) (pk : I.Public)
    (st : A.St) (σ : Cache H Chal) :
    expRuns (ideal pk st σ >>= late X A q₂) ≤ 1 + (d * (q₂ + (P + 1)) : ℝ≥0∞) := by
  let : MeasurableSpace (A.St × Cache H Chal) := ⊤
  let : MeasurableSpace Nonce := ⊤
  rw [expRuns_eq_expectedCalls,expectedCalls_bind]
  refine (lintegral_mono (g := fun _ => 1 + (d * (q₂ + (P + 1)) : ℝ≥0∞)) ?_).trans (by simp)
  intro x
  change expectedCalls (late X A q₂ x) ≤ _
  rw [late,expectedCalls_bind]
  refine (lintegral_mono (g := fun _ => 1 + (d * (q₂ + (P + 1)) : ℝ≥0∞)) ?_).trans (by simp)
  intro n
  dsimp only
  rw [expectedCalls_map_output X.authOut,← expRuns_eq_expectedCalls]
  simpa only [Nat.cast_add,Nat.cast_one] using extract_cost S X.slots d hd q₂
    (phase2Prover A x.1 x.2 n)

variable (s : ℕ) (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (q₁ : ℕ) (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (fee : I.Key → B → ℝ≥0∞)
    (compare : ∀ k st σ, CacheSize σ q₁ →
      Session.tv (Prod.snd <$> real k st σ) (ideal (I.pk k) st σ) ≤
        Session.average (real k st σ) (fun z => fee k z.1))

local notation "Q" => start X A J real
include hs hq₁ compare

theorem comparison :
    Session.tv (scored X A J real q₂) (onlineTrial J (send X A ideal q₂)) ≤
      Session.average (Q) (fun z => fee z.1 z.2.1) := by
  let : MeasurableSpace (I.Key × Option ((Fin L → F) × I.Auth) × List (Fin L → F)) := ⊤
  let client := fun pk st t => Prod.fst <$> (ideal pk st t >>= late X A q₂)
  change Session.tv _ (onlineTrial J (X.cutClient A client)) ≤ _
  rw [Session.tv,measureETVDist_congr EvalDistEq.rfl (X.cut_law J A client s hs)]
  unfold scored
  rw [start,Session.underBind]
  refine (Session.weighted (X.onlineStart J A) (X.onlineStart J A) _ _ _ ?_).trans_eq
    (by rw [Session.same,zero_add])
  rintro ⟨k,st,t,log⟩ h
  dsimp only [client]
  rw [Session.underMap,Functor.map_map]
  have small := compare k st t (initial_size X A J s hs q₁ hq₁ h)
  have both := Session.postprocess (Prod.snd <$> real k st t) (ideal (I.pk k) st t) (late X A q₂)
  exact (Independent.distance_map
    (fun z : Option ((Fin L → F) × I.Auth) × ℕ => (k,z.1,log.map fun m => X.frame.enc ∘ m))
    ((Prod.snd <$> real k st t) >>= late X A q₂)
    (ideal (I.pk k) st t >>= late X A q₂)).trans (both.trans small)

theorem signature :
    authentication X A (Q) q₂ ≤ onlineForge J (send X A ideal q₂) +
      Session.average (Q) (fun z => fee z.1 z.2.1) := by
  let : MeasurableSpace (I.Key × Option ((Fin L → F) × I.Auth) × List (Fin L → F)) := ⊤
  have d := (prEvent_le_prEvent_add_measureETVDist (scored X A J real q₂)
    (onlineTrial J (send X A ideal q₂)) (fun z => IsForgery I z.1 z.2.1 z.2.2)
    Measurable.of_discrete).trans (add_le_add le_rfl
      (comparison X A J real ideal q₂ s hs q₁ hq₁ fee compare))
  rw [← projection,prEvent_map] at d
  exact d

end Socket.Credential.Pair.Service
