-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.AdditionalPrefix
import Socket.Credential.AdditionalEvent

/-! Lift the fresh input estimate to a real prefix. The new row is never discarded, even when it would explain the recovered candidate. -/

namespace Socket.Credential.Pair.Service.Supplement
open Star OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {F G Msg H Chal Out B : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Nonce R₁ R₂ T : Type} [SampleableType Nonce]
variable (X : Pair I G Msg S)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L)
  (J : FreshSigner I R₁ R₂ T)
  (real : I.Key → A.St → Cache H Chal → ProbComp (B × A.St × Cache H Chal))
  (draw : ProbComp (Fin L → F))
  (ideal : I.Public → A.St → Cache H Chal → (Fin L → F) → Option (R₁ × R₂) →
    ProbComp (A.St × Cache H Chal))
  (q₂ : ℕ)


variable (s : ℕ) (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun u => u.isRight = true) s)
    (q₁ : ℕ) (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (ε δ η : ℝ≥0∞)
    (compare : ∀ z ∈ support (X.onlineStart J A), CacheSize z.2.2.1 q₁ →
      ∀ m ∈ support draw, ∀ d ∈ support (J.draw z.1), J.returns z.1 d m ≠ none →
        Session.tv (Prod.snd <$> real z.1 z.2.1 z.2.2.1)
          (ideal (I.pk z.1) z.2.1 z.2.2.1 m (J.returns z.1 d m)) ≤ ε)
    (deny : ∀ z ∈ support (X.onlineStart J A), ∀ m ∈ support draw,
      Pr{let d ← J.draw z.1}[J.returns z.1 d m = none] ≤ δ)
    (atom : ∀ m, Pr{let v ← draw}[v = m] ≤ η)

local notation "Q" => start X A J real
include hs hq₁ compare deny atom in
theorem signature :
    Report.risk X A Q q₂ ≤ issuerRisk X A J draw ideal q₂ + (ε + δ + η) := by
  let test := fun z : I.Key × ExtOut Out Proof × List (Fin L → F) =>
    Report.event X z.1 z.2.2 z.2.1
  have E := (send_law X A J draw ideal q₂ s hs).prEvent_eq test
  have lhs : Report.risk X A Q q₂ = Pr{let z ← Report.scored X A J real q₂}[test z] := by
    rw [← Report.projection,prEvent_map]
    rfl
  unfold issuerRisk
  rw [lhs,E,Report.scored,distribute,distribute,
    ← avgConst (X.onlineStart J A) (ε + δ + η),← avgAdd]
  refine Session.average_mono _ _ _ ?_
  rintro ⟨k,st,t,log⟩ hz
  let original := (Prod.snd <$> real k st t) >>= Report.late X A q₂
  let enc := log.map (fun m => X.frame.enc ∘ m)
  let f := finish X A ideal q₂ (I.pk k) (st,t)
  have link : ∀ m ∈ support draw, ∀ d ∈ support (J.draw k), J.returns k d m ≠ none →
      Session.tv (Prod.fst <$> original) (f m (J.returns k d m)) ≤ ε := by
    intro m hm d hd ok
    have base := compare _ hz (initial_size X A J s hs q₁ hq₁ hz) m hm d hd ok
    exact (Independent.distance_map Prod.fst original
      (ideal (I.pk k) st t m (J.returns k d m) >>= Report.late X A q₂)).trans
        ((Session.postprocess _ _ (Report.late X A q₂)).trans base)
  have price := independent X J draw k enc (Prod.fst <$> original) f ε δ η link (deny _ hz) atom
  rw [prEvent_map] at price
  rw [prEvent_map]
  exact price

end Socket.Credential.Pair.Service.Supplement
