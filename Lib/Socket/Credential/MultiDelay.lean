-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MultiHistory
import Socket.Credential.MultiIntegrate

/-! Delaying the first release. One ordinary signing query replaces the
success-conditional reply. The discrepancy branch ends the interaction.
A pending slot never opened is integrated out with no payment. -/
namespace Socket.Credential.MultiUser.Tree
open OracleComp OracleSpec ENNReal Session
variable {n : ℕ} {M R Q Y A B : Type} {a : Roster n M}

theorem rightEq {X : Type} {p q r : ProbComp X} (h : q =ᵈ r) :
    tv p q = tv p r := by
  let : MeasurableSpace X := ⊤
  exact measureETVDist_congr EvalDistEq.rfl h

theorem sameDraw {X Z : Type} {p : ProbComp X} {f g : X → ProbComp Z}
    {d : ℝ≥0∞} (h : ∀ x ∈ support p, tv (f x) (g x) ≤ d) :
    tv (p >>= f) (p >>= g) ≤ d :=
  (weighted p p f g (fun _ => d) h).trans (by rw [same,zero_add]; exact average_le _ _ (fun _ _ => le_rfl))

variable (sign : M → ProbComp (Option R)) (draw : M → ProbComp R)
    (grant : M → ProbComp Bool) (mock : M → Q → ProbComp Y)
    (finish : A → List M → ProbComp B)
    (admit ready : M → Prop) (δ : ℝ≥0∞)
    (splitLaw : ∀ m, admit m ∧ ready m → sign m =ᵈ mixture draw grant m)
    (refusal : ∀ m, admit m ∧ ready m → tv (sign m) (some <$> draw m) ≤ δ)
local notation "F" => frozen sign draw mock finish
local notation "D" => delayed sign grant mock finish

include splitLaw refusal in
theorem defer (p : Tree n M R Q Y A a) (s c : ℕ) (hp : permits admit ready p)
    (h : budget p s c) (j : Journal n M R) :
    tv (D p (entitled j)) (F p j) ≤ (c : ℝ≥0∞) * δ := by
  induction p generalizing j s c with
  | done z =>
    rw [delayed,rightEq (frozen_done sign draw mock finish j z),same]
    exact zero_le
  | toss _ _ ih =>
    rw [permits] at hp
    rw [budget] at h
    rw [delayed,rightEq (frozen_toss sign draw mock finish j _ _)]
    exact sameDraw fun x _ => ih x s c (hp x) (h x) j
  | issue m k ih =>
    rw [permits] at hp
    rw [budget] at h
    rw [delayed,rightEq (frozen_issue sign draw mock finish j m k)]
    exact sameDraw fun x _ => ih x _ _ (hp.2 x) (h.2 x) (.direct m x :: j)
  | «show» i m act q k ih =>
    rw [permits] at hp
    rw [budget] at h
    rw [delayed,rightEq (frozen_show sign draw mock finish j i m act q k)]
    exact sameDraw fun y _ => ih y s c (hp.2 y) (h y) j
  | enroll i m free yes no ih jh =>
    rw [permits] at hp
    rw [budget] at h
    rw [delayed,rightEq (frozen_enroll sign draw grant mock finish j i m free yes no (splitLaw m hp.1))]
    refine sameDraw fun b _ => ?_
    cases b
    · exact jh _ _ hp.2.2 h.2 j
    · exact ih _ _ hp.2.1 h.1 j
  | reveal i m act z k ih =>
    rw [permits] at hp
    rw [budget] at h
    rw [delayed,rightEq (frozen_reveal sign draw mock finish j i m act z k)]
    let g : Option R → ProbComp B
      | none => finish z (entitled j)
      | some x => F (k x) (.release i m x :: j)
    have E : (draw m >>= fun x => F (k x) (.release i m x :: j)) =
        ((some <$> draw m) >>= g) := by rw [bind_map_left]
    rw [E]
    have aux := refusal m hp.1
    cases c with
    | zero => omega
    | succ c =>
      refine (weighted (sign m) (some <$> draw m) _ g (fun _ => (c : ℝ≥0∞) * δ) ?_).trans ?_
      · intro x hx
        rw [support_map] at hx
        obtain ⟨r,_,rfl⟩ := hx
        exact ih r s c (hp.2 r) (h.2 r) (.release i m r :: j)
      · rw [Nat.cast_succ,add_mul,one_mul,add_comm _ δ]
        exact add_le_add aux (average_le _ _ fun _ _ => le_rfl)

include splitLaw refusal in
theorem deferred (p : Tree n M R Q Y A (fun _ => none)) (s c : ℕ) (hp : permits admit ready p)
    (h : budget p s c) :
    tv (D p []) (play sign (fun m _ => mock m) (fun z l => finish z (entitled l))
        p (fun _ => none) []) ≤ (c : ℝ≥0∞) * δ := by
  have E := defer sign draw grant mock finish admit ready δ splitLaw refusal p s c hp h []
  have e : F p [] =ᵈ play sign (fun m _ => mock m) (fun z l => finish z (entitled l))
        p (fun _ => none) [] := by
    unfold frozen
    refine EvalDistEq.trans (EvalDistEq.bind (emptyDraw draw) fun _ => EvalDistEq.rfl) ?_
    rw [pure_bind]
  rw [rightEq e] at E
  exact E

end Socket.Credential.MultiUser.Tree
