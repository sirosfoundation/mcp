-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.OrderedPrivacy
import Socket.Credential.LocalCache
import Socket.Credential.MenuReliability

/-! # Failure accounting for ordered provers and actual verification

An occurrence is responsible for one new response, including the
optional coverage of its verifier reads. Previous checks persist by
extension. The release rule checks packet shape and other public fields.
Successful verification may add fresh cells unless coverage is supplied.
-/

namespace Socket.Credential.Ordered
open OracleComp OracleSpec OracleObservation ENNReal

variable {ι W F H R : Type} {A : ι → Type}

open VerifySchedule
variable (V : Observer F A H R) (ready : F → Sigma A → Prop) (cached : Bool)

/-- Proof of a single response at the table just after that role. -/
def Valid (f : F) (σ : Cache H R) (a : Sigma A) : Prop :=
  ready f a ∧ Pass σ (V.verify f a) ∧ (cached → Covered σ (V.verify f a))

theorem Valid.later {f : F} {σ τ : Cache H R} {a : Sigma A}
    (h : Valid V ready cached f σ a) (e : Extends τ σ) : Valid V ready cached f τ a :=
  ⟨h.1,h.2.1.mono e,fun c => (h.2.2 c).mono e⟩

def Good (past : List ι) (z : Private W F A H R) : Prop :=
  ∃ x w, z.1 = some (x,w) ∧ x.2.map Sigma.fst = past ∧
    ∀ a ∈ x.2, Valid V ready cached x.1 z.2 a

def Delivered (i : ι) (f : F) (t : Option (A i) × Cache H R) : Prop :=
  ∃ a, t.1 = some a ∧ Valid V ready cached f t.2 ⟨i,a⟩

def Releases (order : List ι) : Prop :=
  ∀ x : Packet F A, x.2.map Sigma.fst = order →
    (∀ a ∈ x.2, ready x.1 a) → V.release x = true

def Success (y : Report F A H R) : Prop :=
  y.1.1.isSome ∧ y.2.1 = some true ∧ Extends y.2.2 y.1.2 ∧ (cached → y.2.2 = y.1.2)

variable [DecidableEq H] [SampleableType R]
    (P : Prover W F A H R) (p : ProbComp (Private W F A H R))

def Honest (past : List ι) (i : ι) (ε : ℝ≥0∞) : Prop :=
  ∀ x w σ, (some (x,w),σ) ∈ support (process P p past) →
    Good V ready cached past (some (x,w),σ) →
    Pr{let t ← (simulateQ roImpl (P i w x)).run σ}[¬ Delivered V ready cached i x.1 t] ≤ ε

theorem advance (past : List ι) (i : ι) (x : Packet F A) (w : W) (σ : Cache H R)
    (old : Good V ready cached past (some (x,w),σ))
    (t : Option (A i) × Cache H R)
    (progress : t ∈ support ((simulateQ roImpl (P i w x)).run σ))
    (new : Delivered V ready cached i x.1 t) :
    Good V ready cached (past ++ [i]) (append i x w t) := by
  obtain ⟨y,u,eq,shape,cert⟩ := old
  obtain ⟨a,ok,current⟩ := new
  change some (x,w) = some (y,u) at eq
  cases eq
  refine ⟨push i x a,w,by simp [append,ok],by simp [push,shape],?_⟩
  intro b hb
  rcases List.mem_append.mp hb with prev | last
  · exact Valid.later V ready cached (cert b prev) (LocalCache.real_extends (P i w x) σ (z := t) progress)
  · obtain rfl := List.mem_singleton.mp last
    exact current

theorem process_failure (order : List ι) (ε : ι → ℝ≥0∞)
    (localOk : ∀ past i, Next order past i → Honest V ready cached P p past i (ε i)) :
    Pr{let z ← process P p order}[¬ Good V ready cached order z] ≤
      Pr{let z ← p}[¬ Good V ready cached [] z] + (order.map ε).sum := by
  classical
  induction order using List.reverseRecOn with
  | nil => simp only [process,List.foldl_nil,List.map_nil,List.sum_nil,add_zero,le_refl]
  | append_singleton past i ih =>
    rw [process_next,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,← add_assoc]
    refine (Session.Visible.union_event _ _ (fun z => ¬ Good V ready cached past z) _ (ε i)
      ?_).trans (add_le_add (ih fun a j h => localOk _ _ (h.extend i)) le_rfl)
    rintro ⟨_ | ⟨x,w⟩,σ⟩ hz hold
    · obtain ⟨_,_,eq,_⟩ := not_not.mp hold
      cases eq
    · rw [realStep]
      simp only [prEvent_map]
      refine (prEvent_mono_of_support _ _ _ ?_).trans
        (localOk past i ⟨[],rfl⟩ x w σ hz (not_not.mp hold))
      intro t ht bad fresh
      exact bad (advance V ready cached P past i x w σ (not_not.mp hold) t ht fresh)

theorem finish_ok (order : List ι) (gate : Releases V ready order)
    (z : Private W F A H R) (h : Good V ready cached order z)
    (y : Report F A H R) (hy : y ∈ support (finish V (expose z))) :
    Success cached y := by
  obtain ⟨x,w,eq,shape,cert⟩ := h
  have release := gate x shape fun a ha => (cert a ha).1
  simp only [finish,expose,eq,Option.map_some,release,ite_true,support_map] at hy
  obtain ⟨t,run,rfl⟩ := hy
  have pass := fun a ha => (cert a ha).2.1
  have good := accepted (V.verify x.1) x.2 z.2 pass run
  exact ⟨rfl,congrArg some good.1,good.2,fun c =>
    (accepted_cached (V.verify x.1) x.2 z.2 pass (fun a ha => (cert a ha).2.2 c) run).2⟩

theorem completeness (order : List ι) (ε : ι → ℝ≥0∞)
    (localOk : ∀ past i, Next order past i → Honest V ready cached P p past i (ε i))
    (gate : Releases V ready order) :
    Pr{let y ← real V P p order}[¬ Success cached y] ≤
      Pr{let z ← p}[¬ Good V ready cached [] z] + (order.map ε).sum := by
  classical
  rw [real,bind_map_left]
  refine (Session.Visible.union_event _ _ (fun z => ¬ Good V ready cached order z)
    _ 0 ?_).trans ?_
  · intro z _ h
    exact le_of_eq ((prEvent_eq_zero_iff _ _).mpr (fun y hy bad =>
      bad (finish_ok V ready cached order gate z (not_not.mp h) y hy)))
  · rw [add_zero]
    exact process_failure V ready cached P p order ε localOk

end Socket.Credential.Ordered
