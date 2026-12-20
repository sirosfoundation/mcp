-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.ServiceReport

/-! A single public client for the issuer event, including exceptional outputs.
The projection cost is paid once for the union. Only the issuer challenger scores it. -/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Pair.Service.Report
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

local notation "Q" => start X A J real
variable (s : ℕ) (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
noncomputable def late (r : A.St × Cache H Chal) :
    ProbComp (ExtOut Out Proof × ℕ) := do
  let n ← $ᵗ Nonce
  FirstAccepting.extract S X.slots q₂ (phase2Prover A r.1 r.2 n)

noncomputable def send (pk : I.Public) :=
  X.cutClient A (fun pk st t => Prod.fst <$> (ideal pk st t >>= late X A q₂)) pk

include hs in
theorem send_calls (pk : I.Public) :
    IsQueryBoundP (send X A ideal q₂ pk) (fun q => q.isRight = true) s :=
  X.cut_calls A _ s hs pk

/-- Projection of the real run at the signature interface, including
the entitled log held privately by the challenger. -/
noncomputable def scored : ProbComp (I.Key × ExtOut Out Proof × List (Fin L → F)) := do
  let (k,st,t,log) ← X.onlineStart J A
  (fun z => (k,z.1,log.map fun m => X.frame.enc ∘ m)) <$>
    ((Prod.snd <$> real k st t) >>= late X A q₂)

theorem projection :
    (fun z => (z.1.1,z.1.2.2.2,z.1.2.1.map fun m => X.frame.enc ∘ m)) <$>
      outputs X A (Q) q₂ = scored X A J real q₂ := by
  simp only [outputs,start,scored,late,map_bind,bind_assoc,bind_map_left,Functor.map_map]

noncomputable def issuerRisk :=
  Pr{let z ← onlineTrial J (send X A ideal q₂)}[event X z.1 z.2.2 z.2.1]

variable (q₁ : ℕ) (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (fee : I.Key → A.St → Cache H Chal → ℝ≥0∞)
    (compare : ∀ z ∈ support (X.onlineStart J A), CacheSize z.2.2.1 q₁ →
      Session.tv (Prod.snd <$> real z.1 z.2.1 z.2.2.1)
        (ideal (I.pk z.1) z.2.1 z.2.2.1) ≤ fee z.1 z.2.1 z.2.2.1)

include hs hq₁ compare
theorem comparison :
    Session.tv (scored X A J real q₂) (onlineTrial J (send X A ideal q₂)) ≤
      Session.average (X.onlineStart J A) (fun z => fee z.1 z.2.1 z.2.2.1) := by
  let : MeasurableSpace (I.Key × ExtOut Out Proof × List (Fin L → F)) := ⊤
  let client := fun pk st t => Prod.fst <$> (ideal pk st t >>= late X A q₂)
  change Session.tv _ (onlineTrial J (X.cutClient A client)) ≤ _
  rw [Session.tv,measureETVDist_congr EvalDistEq.rfl (X.cut_law J A client s hs)]
  unfold scored
  refine (Session.weighted (X.onlineStart J A) (X.onlineStart J A) _ _ _ ?_).trans_eq
    (by rw [Session.same,zero_add])
  rintro ⟨k,st,t,log⟩ h
  dsimp only [client]
  rw [Functor.map_map]
  have small := compare _ h (initial_size X A J s hs q₁ hq₁ h)
  have both := Session.postprocess (Prod.snd <$> real k st t) (ideal (I.pk k) st t) (late X A q₂)
  exact (Independent.distance_map
    (fun z : ExtOut Out Proof × ℕ => (k,z.1,log.map fun m => X.frame.enc ∘ m))
    ((Prod.snd <$> real k st t) >>= late X A q₂)
    (ideal (I.pk k) st t >>= late X A q₂)).trans (both.trans small)

theorem signature :
    risk X A (Q) q₂ ≤ issuerRisk X A J ideal q₂ +
      Session.average (X.onlineStart J A) (fun z => fee z.1 z.2.1 z.2.2.1) := by
  let : MeasurableSpace (I.Key × ExtOut Out Proof × List (Fin L → F)) := ⊤
  have d := (prEvent_le_prEvent_add_measureETVDist (scored X A J real q₂)
    (onlineTrial J (send X A ideal q₂)) (fun z => event X z.1 z.2.2 z.2.1)
    Measurable.of_discrete).trans (add_le_add le_rfl
      (comparison X A J real ideal q₂ s hs q₁ hq₁ fee compare))
  rw [← projection,prEvent_map] at d
  exact d

end Socket.Credential.Pair.Service.Report
