-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.OrderedSession

/-! # The unfiltered rows and persistent replies of an ordered session

Both experiments keep the session running after refusal. Each recorded
snapshot agrees with the final table on every previously defined address.
-/

namespace Socket.Credential.Ordered.Repeated
open OracleComp OracleSpec OracleObservation ENNReal MeasureTheory Session

variable {ι Q U W F H R S : Type} {A : ι → Type}

abbrev Transcript (S Q F : Type) (A : ι → Type) (H R : Type) :=
  History S (Cache H R) Q (Delivery F A H R)

def rowReport (y : Delivery F A H R × Cache H R) : Report F A H R :=
  (y.1.1,y.1.2,y.2)

theorem row_split (y : Report F A H R) : rowReport (splitReport y) = y := rfl

/-- All four measures of continuity, through the observer, wallet,
verifier and remainder of the session. -/
def Continuous (call : Kernel Q (Cache H R) (Delivery F A H R)) (σ : Cache H R)
    (k : ℕ) (z : Transcript S Q F A H R) : Prop :=
  z.1.length = k ∧
  Follows (fun a b => Extends b a) σ z.1 z.2.2 ∧
  Extends z.2.2 σ ∧
  ∀ row ∈ z.1,
    row.2 ∈ support (call row.1.1 row.1.2.2) ∧
    Retained row.1.2.2 (rowReport row.2) ∧
    Extends z.2.2 row.2.1.1.2 ∧ Extends z.2.2 row.2.2

variable [DecidableEq H] [SampleableType R]
    (p : Plan Q F H R A) (w : Wallet Q U W F H R A) (u : U)
    (b : Simulator Q F H R A)

theorem held_retains (r : Q) (σ : Cache H R) :
    ∀ y ∈ support (held p w u r σ), Retained σ (rowReport y) := by
  intro y h
  rw [held,support_map] at h
  obtain ⟨v,hv,rfl⟩ := h
  refine real_retains _ _ _ σ ?_ _ v hv
  intro z hz
  rw [Wallet.start,support_map] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  exact LocalCache.real_extends (w.prep u r) σ ht

theorem sample_retains (r : Q) (σ : Cache H R) :
    ∀ y ∈ support (sample p b r σ), Retained σ (rowReport y) := by
  intro y h
  rw [sample,support_map] at h
  obtain ⟨v,hv,rfl⟩ := h
  exact ideal_retains _ _ _ σ (b.retained r σ) (b.keep r) _ v hv

variable (rounds : List (Round S H R Q (Delivery F A H R))) (s : S) (σ : Cache H R)

theorem rows (call : Kernel Q (Cache H R) (Delivery F A H R))
    (ok : ∀ r t, ∀ y ∈ support (call r t), Retained t (rowReport y))
    {z} (h : z ∈ support (run call (rounds.map Round.step) s σ)) :
    Continuous call σ rounds.length z := by
  induction rounds generalizing s σ z with
  | nil =>
    simp only [List.map_nil,run,support_pure,Set.mem_singleton_iff] at h
    subst z
    exact ⟨rfl,rfl,fun _ _ h => h,fun row hm => by cases hm⟩
  | cons a rest ih =>
    simp only [List.map_cons,run,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
    obtain ⟨q,hq,y,hy,t,ht,rfl⟩ := h
    obtain ⟨len,chain,endEq,prev⟩ := ih _ _ ht
    have old := (observer_effect a s σ hq).1
    have localOk := ok _ _ y hy
    have mid : Extends y.2 q.2.2 :=
      fun x r e => localOk.2.1 x r (localOk.1 x r e)
    refine ⟨congrArg Nat.succ len,⟨old,mid,chain⟩,
      (fun x r e => endEq x r (mid x r (old x r e))),?_⟩
    intro row hr
    rcases List.mem_cons.mp hr with rfl | earlier
    · exact ⟨hy,localOk,fun x r e => endEq x r (localOk.2.1 x r e),endEq⟩
    exact prev row earlier

theorem held_history {z} (h : z ∈ support (run (held p w u) (rounds.map Round.step) s σ)) :
    Continuous (held p w u) σ rounds.length z :=
  rows rounds s σ _ (held_retains p w u) h

theorem sample_history {z} (h : z ∈ support (run (sample p b) (rounds.map Round.step) s σ)) :
    Continuous (sample p b) σ rounds.length z :=
  rows rounds s σ _ (sample_retains p b) h

/-- A single public model works for every allowed held credential.
The observer can inspect every refusal and both snapshots. -/
theorem full_session (allowed : U → Prop) (price : U → Q → Cache H R → ℝ≥0∞)
    (path : ∀ v, allowed v →
      OnPath (held p w v) (fun r t => Bill p w v b r t (price v r t))
        (rounds.map Round.step) s σ) :
    (∀ y ∈ support (run (sample p b) (rounds.map Round.step) s σ),
      Continuous (sample p b) σ rounds.length y) ∧
    ∀ v, allowed v →
      (∀ y ∈ support (run (held p w v) (rounds.map Round.step) s σ),
        Continuous (held p w v) σ rounds.length y) ∧
      tv (run (held p w v) (rounds.map Round.step) s σ)
         (run (sample p b) (rounds.map Round.step) s σ) ≤
        expected (held p w v) (price v) (rounds.map Round.step) s σ := by
  refine ⟨fun _ h => sample_history p b rounds s σ h, fun v hv =>
    ⟨fun _ h => held_history p w v rounds s σ h,?_⟩⟩
  exact expected_bound p w v b rounds s σ (price v) (path v hv)

end Socket.Credential.Ordered.Repeated
