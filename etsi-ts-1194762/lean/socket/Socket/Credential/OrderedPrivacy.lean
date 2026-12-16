-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.OrderedWallet
import Socket.Credential.PluginProjection
import Socket.Credential.IndependentProduct

/-! # Privacy from local simulations along the actual common prefixes

The component rule is tested only on matched, supported, continuing
prefixes. The simulator receives public data only. At a stopped prefix
no further charge is incurred. There is no independence requirement
between public commitments and the retained private opening data.
-/

namespace Socket.Credential.Ordered
open OracleComp OracleSpec OracleObservation ENNReal

variable {ι W F H R : Type} {A : ι → Type}

def Next (order past : List ι) (i : ι) : Prop := ∃ rest, order = past ++ i :: rest

theorem Next.extend {order past : List ι} {i : ι} (h : Next order past i) (j : ι) :
    Next (order ++ [j]) past i := by
  obtain ⟨rest,rfl⟩ := h
  exact ⟨rest ++ [j],by simp⟩

abbrev Price (F : Type) (A : ι → Type) (H R : Type) :=
  List ι → ι → Packet F A → Cache H R → ℝ≥0∞

noncomputable def fee (cost : Packet F A → Cache H R → ℝ≥0∞)
    (z : Shown F A H R) : ℝ≥0∞ :=
  z.1.elim 0 (fun x => cost x z.2)

variable [DecidableEq H] [SampleableType R]
    (P : Prover W F A H R) (S : Model F A H R)
    (p : ProbComp (Private W F A H R)) (q : ProbComp (Shown F A H R))

def Local (i : ι) (cost : Packet F A → Cache H R → ℝ≥0∞) : Prop :=
  ∀ x w σ, (some (x,w),σ) ∈ support p → (some x,σ) ∈ support q →
    Session.tv ((simulateQ roImpl (P i w x)).run σ) (S i x σ) ≤ cost x σ

theorem step_tv (i : ι) (cost : Packet F A → Cache H R → ℝ≥0∞) (h : Local P S p q i cost) :
    Session.tv (expose <$> (p >>= realStep P i)) (q >>= fakeStep S i) ≤
      Session.tv (expose <$> p) q + Session.average q (fee cost) := by
  rw [map_bind]
  have E := Session.projected_bind p q expose id
    (fun z => expose <$> realStep P i z) (fakeStep S i) (fee cost)
  rw [id_map] at E
  apply E
  rintro ⟨_ | ⟨x,w⟩,σ⟩ hp y hq eq
  · rw [← id_eq y,← eq]
    simp only [realStep,map_pure,expose,Option.map_none,fakeStep,Session.same]
    exact zero_le
  · rw [← id_eq y,← eq] at hq ⊢
    change Session.tv (expose <$> append i x w <$> (simulateQ roImpl (P i w x)).run σ)
      (publish i x <$> S i x σ) ≤ cost x σ
    rw [Functor.map_map,← project i x w]
    exact (Independent.distance_map _ _ _).trans (h x w σ hp hq)

variable (cost : Price F A H R) (δ : ι → ℝ≥0∞)

theorem process_tv (order : List ι)
    (ok : ∀ past i, Next order past i →
      Local P S (process P p past) (visible S q past) i (cost past i))
    (pay : ∀ past i, Next order past i →
      Session.average (visible S q past) (fee (cost past i)) ≤ δ i) :
    Session.tv (expose <$> process P p order) (visible S q order) ≤
      Session.tv (expose <$> p) q + (order.map δ).sum := by
  induction order using List.reverseRecOn with
  | nil => simp only [process,visible,List.foldl_nil,List.map_nil,List.sum_nil,add_zero,le_refl]
  | append_singleton past i ih =>
    have last : Next (past ++ [i]) past i := ⟨[],rfl⟩
    rw [process_next,visible_next,List.map_append,List.sum_append,
      List.map_singleton,List.sum_singleton,← add_assoc]
    exact (step_tv _ _ _ _ _ _ (ok past i last)).trans (add_le_add
      (ih (fun u j e => ok _ _ (e.extend i)) (fun u j e => pay _ _ (e.extend i))) (pay past i last))

theorem privacy (V : Observer F A H R) (order : List ι)
    (ok : ∀ past i, Next order past i →
      Local P S (process P p past) (visible S q past) i (cost past i))
    (pay : ∀ past i, Next order past i →
      Session.average (visible S q past) (fee (cost past i)) ≤ δ i) :
    Session.tv (real V P p order) (ideal V S q order) ≤
      Session.tv (expose <$> p) q + (order.map δ).sum :=
  (Session.postprocess _ _ (finish V)).trans (process_tv P S p q cost δ order ok pay)

/-- Common uniform allowances require only the one-component promises. -/
theorem privacy_uniform (V : Observer F A H R) (order : List ι)
    (ok : ∀ past i, Next order past i →
      Local P S (process P p past) (visible S q past) i (fun _ _ => δ i)) :
    Session.tv (real V P p order) (ideal V S q order) ≤
      Session.tv (expose <$> p) q + (order.map δ).sum := by
  refine privacy P S p q (fun _ i _ _ => δ i) δ V order ok (fun _ i _ => ?_)
  refine Session.average_le _ _ ?_
  rintro ⟨_ | x,σ⟩ _
  · exact zero_le
  · exact le_rfl

end Socket.Credential.Ordered
