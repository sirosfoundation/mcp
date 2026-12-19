-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.FamilySchedule

/-! Block contracts apply to the real prefix. Verification, refusals and
both snapshots stay in the observation. The caller chooses which property to use. -/

namespace Socket.Credential.Ordered
open OracleComp OracleSpec OracleObservation ENNReal
variable {ι W F H R : Type} {A : ι → Type} [DecidableEq H] [SampleableType R]
    (V : Observer F A H R) (ready : F → Sigma A → Prop) (cached : Bool)
    (P : Prover W F A H R) (S : Model F A H R)
    (p : ProbComp (Private W F A H R)) (q : ProbComp (Shown F A H R))

variable (xs ys : List ι) (adm : Private W F A H R → Prop) (δ : ℝ≥0∞)

theorem private_members (price : ι → ℝ≥0∞)
    (ok : ∀ z, adm z → ∀ past i, Next ys past i →
      Local P S (process P (pure z) past) (visible S (pure (expose z)) past) i
        (fun _ _ => price i)) :
    PrivateBlock P S adm ys (ys.map price).sum := by
  intro z hz
  have E := process_tv P S (pure z) (pure (expose z)) (fun _ i _ _ => price i)
    price ys (ok z hz) (by
      intro past i _
      refine Session.average_le _ _ ?_
      rintro ⟨_ | x,σ⟩ _
      · exact zero_le
      · exact le_rfl)
  simpa only [map_pure,Session.same,zero_add] using E

theorem private_report (cert : PrivateBlock P S adm ys δ)
    (reach : ∀ z ∈ support (process P p xs), adm z) :
    Session.tv (real V P p (xs ++ ys)) (ideal V S q (xs ++ ys)) ≤
      Session.tv (expose <$> process P p xs) (visible S q xs) + δ :=
  (Session.postprocess _ _ (finish V)).trans (private_append P S p q xs ys adm δ cert reach)

def HonestBlock : Prop :=
  ∀ prior z, adm z → Good V ready cached prior z →
    Pr{let t ← process P (pure z) ys}[¬ Good V ready cached (prior ++ ys) t] ≤ δ

theorem honest_append (cert : HonestBlock V ready cached P ys adm δ)
    (reach : ∀ z ∈ support (process P p xs), Good V ready cached xs z → adm z) :
    Pr{let z ← process P p (xs ++ ys)}[¬ Good V ready cached (xs ++ ys) z] ≤
      Pr{let z ← process P p xs}[¬ Good V ready cached xs z] + δ := by
  have split (u : ProbComp (Private W F A H R)) :
      process P u ys = u >>= fun x => process P (pure x) ys := by
    clear cert
    induction ys using List.reverseRecOn with
    | nil => simp [process]
    | append_singleton past i ih =>
      simp only [process_next]
      exact congrArg (fun μ => μ >>= realStep P i) ih |>.trans (by rw [bind_assoc])
  rw [process_append,split]
  apply Session.Visible.union_event
  intro z hz h
  exact cert xs z (reach z hz (not_not.mp h)) (not_not.mp h)

theorem honest_report (cert : HonestBlock V ready cached P ys adm δ)
    (reach : ∀ z ∈ support (process P p xs), Good V ready cached xs z → adm z)
    (gate : Releases V ready (xs ++ ys)) :
    Pr{let y ← real V P p (xs ++ ys)}[¬ Success cached y] ≤
      Pr{let z ← process P p xs}[¬ Good V ready cached xs z] + δ := by
  classical
  rw [real,bind_map_left]
  refine (Session.Visible.union_event _ _ (fun z => ¬ Good V ready cached (xs ++ ys) z)
    _ 0 ?_).trans ?_
  · intro z _ h
    exact le_of_eq ((prEvent_eq_zero_iff _ _).mpr (fun y hy bad =>
      bad (finish_ok V ready cached (xs ++ ys) gate z (not_not.mp h) y hy)))
  · rw [add_zero]
    exact honest_append V ready cached P p xs ys adm δ cert reach

end Socket.Credential.Ordered
