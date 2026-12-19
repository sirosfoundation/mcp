-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.FamilyObservation

/-! Honesty of a block can be established one member at a time, without
assuming that the cache is empty or that the block starts the presentation. -/

namespace Socket.Credential.Ordered
open OracleComp OracleSpec OracleObservation ENNReal
variable {ι W F H R : Type} {A : ι → Type} [DecidableEq H] [SampleableType R]
    (V : Observer F A H R) (ready : F → Sigma A → Prop) (cached : Bool)
    (P : Prover W F A H R) (S : Model F A H R)
    (p : ProbComp (Private W F A H R)) (q : ProbComp (Shown F A H R))

variable (ys : List ι) (adm : Private W F A H R → Prop) (price : ι → ℝ≥0∞)

theorem honest_members
    (ok : ∀ prior z, adm z → Good V ready cached prior z →
      ∀ past i, Next ys past i → ∀ x w σ,
        (some (x,w),σ) ∈ support (process P (pure z) past) →
        Good V ready cached (prior ++ past) (some (x,w),σ) →
        Pr{let t ← (simulateQ roImpl (P i w x)).run σ}[¬ Delivered V ready cached i x.1 t] ≤ price i) :
    HonestBlock V ready cached P ys adm (ys.map price).sum := by
  classical
  intro prior z hz g
  induction ys using List.reverseRecOn with
  | nil =>
    simp only [process,List.foldl_nil,List.append_nil,List.map_nil,List.sum_nil]
    exact le_of_eq ((prEvent_eq_zero_iff _ _).mpr (by
      intro y hy miss
      rw [support_pure,Set.mem_singleton_iff] at hy
      exact miss (hy.symm ▸ g)))
  | append_singleton past i ih =>
    rw [process_next,← List.append_assoc,List.map_append,List.sum_append,
      List.map_singleton,List.sum_singleton]
    refine (Session.Visible.union_event _ _ (fun y => ¬ Good V ready cached (prior ++ past) y)
      _ (price i) ?_).trans (add_le_add (ih fun a b ha hb c j h => ok a b ha hb c j (h.extend i)) le_rfl)
    rintro ⟨_ | ⟨x,w⟩,σ⟩ mem hold
    · obtain ⟨_,_,eq,_⟩ := not_not.mp hold
      cases eq
    · rw [realStep,prEvent_map]
      refine (prEvent_mono_of_support _ _ _ ?_).trans
        (ok prior z hz g past i ⟨[],rfl⟩ x w σ mem (not_not.mp hold))
      intro t ht bad fresh
      exact bad (advance V ready cached P (prior ++ past) i x w σ (not_not.mp hold) t ht fresh)

/-- A credential may use any number of steps. Only its prefix error and
entry eligibility are passed to the qualified suffix. -/
theorem presentation (xs : List ι) (α β η δ : ℝ≥0∞)
    (initial : Pr{let z ← process P p xs}[¬ Good V ready cached xs z] ≤ α)
    (shown : Session.tv (expose <$> process P p xs) (visible S q xs) ≤ β)
    (honest : HonestBlock V ready cached P ys adm η)
    (privateView : PrivateBlock P S adm ys δ)
    (reach : ∀ z ∈ support (process P p xs), adm z)
    (gate : Releases V ready (xs ++ ys)) :
    Pr{let y ← real V P p (xs ++ ys)}[¬ Success cached y] ≤ α + η ∧
    Session.tv (real V P p (xs ++ ys)) (ideal V S q (xs ++ ys)) ≤ β + δ :=
  ⟨(honest_report V ready cached P p xs ys adm η honest (fun z hz _ => reach z hz) gate).trans
      (add_le_add initial le_rfl),
    (private_report V P S p q xs ys adm δ privateView reach).trans (add_le_add shown le_rfl)⟩

end Socket.Credential.Ordered
