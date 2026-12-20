-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MultiExposure

/-! A bound on the real schedule, and the postcondition for the actual
terminal result including terminal state and its issued record trace. -/
namespace Socket.Credential.MultiUser.Tree
open OracleComp OracleSpec ENNReal Session
variable {n : ℕ} {M R Q Y A : Type} {a : Roster n M}
variable (sign : M → ProbComp (Option R)) (present : M → Option R → Q → ProbComp Y)
    (mock : M → Q → ProbComp Y) (price : M → Q → ℝ≥0∞) (post : A → Prop)
local notation "pay" => charge sign present price
local notation "walk" => play sign present snapshot
local notation "safeAt" => safe sign present mock price post

theorem limits (p : Tree n M R Q Y A a) (v : Vault n R) (j : Journal n M R)
    (d : ℝ≥0∞) (hs : safeAt p d) (h : Authentic sign a v j) :
    pay p v ≤ d ∧ ∀ z ∈ support (walk p v j), post z.1 := by
  induction p generalizing v j d with
  | done =>
    rw [safe] at hs
    exact ⟨zero_le,by simpa only [play,snapshot,support_pure,Set.mem_singleton_iff,forall_eq]⟩
  | toss _ _ ih =>
    rw [safe] at hs
    rw [play,charge]
    refine ⟨average_le _ _ fun x hx => (ih x _ _ d (hs x hx) h).1,fun z hz => ?_⟩
    rw [mem_support_bind_iff] at hz
    obtain ⟨x,hx,ht⟩ := hz
    exact (ih x _ _ d (hs x hx) h).2 z ht
  | issue m k ih =>
    rw [safe] at hs
    rw [play,charge]
    have aux := fun x hx => ih x _ _ d (hs x hx) (h.prepend sign _ (.direct h.actual hx))
    refine ⟨average_le _ _ fun x hx => (aux x hx).1,fun z hz => ?_⟩
    rw [mem_support_bind_iff] at hz
    obtain ⟨x,hx,ht⟩ := hz
    exact (aux x hx).2 z ht
  | enroll i m _ yes no ih jh =>
    rw [safe] at hs
    rw [play,charge]
    constructor
    · refine average_le _ _ ?_
      rintro (_|r) hr
      · exact (jh _ _ d hs.2 (h.prepend sign (.reserve i m none) (.reserve h.actual hr))).1
      · exact (ih _ _ d hs.1 (h.put sign i m r hr)).1
    · intro z hz
      rw [mem_support_bind_iff] at hz
      obtain ⟨x,hx,ht⟩ := hz
      cases x with
      | none => exact (jh _ _ d hs.2 (h.prepend sign (.reserve i m none) (.reserve h.actual hx))).2 z ht
      | some r => exact (ih _ _ d hs.1 (h.put sign i m r hx)).2 z ht
  | «show» i m act q k ih =>
    rw [safe] at hs
    obtain ⟨b,hb,hstep⟩ := hs
    obtain ⟨mem,someR⟩ := h.hold sign i m act
    obtain ⟨_,next⟩ := hstep _ mem someR
    rw [play,charge]
    refine ⟨(add_le_add le_rfl (average_le _ _ fun y hy =>
      (ih y _ _ b (next y hy) h).1)).trans hb,fun z hz => ?_⟩
    rw [mem_support_bind_iff] at hz
    obtain ⟨y,hy,ht⟩ := hz
    exact (ih y _ _ b (next y hy) h).2 z ht
  | reveal i m act _ _ ih =>
    rw [safe] at hs
    obtain ⟨r,hr,rest⟩ := h.drop sign i m act
    have mem := (h.hold sign i m act).1
    rw [hr] at mem
    rw [play,charge,hr]
    exact ih r _ _ d (hs r mem) rest

end Socket.Credential.MultiUser.Tree
