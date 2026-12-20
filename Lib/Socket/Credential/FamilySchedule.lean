-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.OrderedJoint

/-! Composition at a public boundary of an ordered logical oracle program.
The family sees the actual prefix and cache. No acceptance conditioning. -/

namespace Socket.Credential.Ordered
open OracleComp OracleSpec OracleObservation ENNReal
variable {ι W F H R : Type} {A : ι → Type} [DecidableEq H] [SampleableType R]
    (P : Prover W F A H R) (S : Model F A H R)
    (p : ProbComp (Private W F A H R)) (q : ProbComp (Shown F A H R))

theorem process_append (xs ys : List ι) :
    process P p (xs ++ ys) = process P (process P p xs) ys := by
  simp only [process,List.foldl_append]

omit [DecidableEq H] [SampleableType R] in
theorem visible_append (xs ys : List ι) :
    visible S q (xs ++ ys) = visible S (visible S q xs) ys := by
  simp only [visible,List.foldl_append]

/-- Admission is a condition on an input state. It may restrict the public
request, opening tape or prior table. There is no credential algorithm here. -/
def PrivateBlock (adm : Private W F A H R → Prop) (roles : List ι) (δ : ℝ≥0∞) : Prop :=
  ∀ z, adm z → Session.tv (expose <$> process P (pure z) roles)
    (visible S (pure (expose z)) roles) ≤ δ

theorem private_append (xs ys : List ι) (adm : Private W F A H R → Prop) (δ : ℝ≥0∞)
    (cert : PrivateBlock P S adm ys δ)
    (reach : ∀ z ∈ support (process P p xs), adm z) :
    Session.tv (expose <$> process P p (xs ++ ys)) (visible S q (xs ++ ys)) ≤
      Session.tv (expose <$> process P p xs) (visible S q xs) + δ := by
  have right (v : ProbComp (Shown F A H R)) :
      visible S v ys = v >>= fun y => visible S (pure y) ys := by
    clear cert
    induction ys using List.reverseRecOn with
    | nil => simp [visible]
    | append_singleton past i ih =>
      simp only [visible_next]
      exact congrArg (fun μ => μ >>= fakeStep S i) ih |>.trans (by rw [bind_assoc])
  have left (u : ProbComp (Private W F A H R)) :
      process P u ys = u >>= fun x => process P (pure x) ys := by
    clear cert right
    induction ys using List.reverseRecOn with
    | nil => simp [process]
    | append_singleton past i ih =>
      simp only [process_next]
      exact congrArg (fun μ => μ >>= realStep P i) ih |>.trans (by rw [bind_assoc])
  rw [process_append,visible_append,left,right,map_bind]
  have h := Session.projected_bind (process P p xs) (visible S q xs) expose id
    (fun z => expose <$> process P (pure z) ys) (fun y => visible S (pure y) ys)
    (fun _ => δ)
  rw [id_map] at h
  refine le_trans (h ?_) (add_le_add le_rfl (Session.average_le _ _ (fun _ _ => le_rfl)))
  intro z hz y _ he
  rw [← id_eq y,← he]
  exact cert z (reach z hz)

end Socket.Credential.Ordered
