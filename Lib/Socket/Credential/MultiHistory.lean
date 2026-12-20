-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MultiJournal
import Socket.Credential.MultiClient

/-! Guards and end-to-end issuance provenance for arbitrary adaptive trees. -/
namespace Socket.Credential.MultiUser.Tree
open OracleComp OracleSpec ENNReal
variable {n : ℕ} {M R Q Y A : Type} {a : Roster n M}

def permits (admit ready : M → Prop) : {a : Roster n M} → Tree n M R Q Y A a → Prop
  | _, .done _ => True
  | _, .toss _ k => ∀ x, permits admit ready (k x)
  | _, .issue m k => admit m ∧ ∀ x, permits admit ready (k x)
  | _, .enroll _ m _ yes no => (admit m ∧ ready m) ∧ permits admit ready yes ∧ permits admit ready no
  | _, .show _ m _ _ k => (admit m ∧ ready m) ∧ ∀ y, permits admit ready (k y)
  | _, .reveal _ m _ _ k => (admit m ∧ ready m) ∧ ∀ x, permits admit ready (k x)

def snapshot (z : A) (j : Journal n M R) : ProbComp (A × Journal n M R) := pure (z,j)

variable (sign : M → ProbComp (Option R)) (present : M → Option R → Q → ProbComp Y)
    (admit ready : M → Prop)

theorem history (p : Tree n M R Q Y A a) (v : Vault n R) (j : Journal n M R)
    (hp : permits admit ready p) (h : Authentic sign a v j)
    (prior : ∀ m ∈ entitled j, admit m) {z} (hz : z ∈ support (play sign present snapshot p v j)) :
    Proven sign z.2 ∧ ∀ m ∈ entitled z.2, admit m := by
  induction p generalizing v j with
  | done =>
    rw [play,snapshot,support_pure,Set.mem_singleton_iff] at hz
    subst z; exact ⟨h.actual,prior⟩
  | toss _ _ ih =>
    rw [play,mem_support_bind_iff] at hz
    rw [permits] at hp
    obtain ⟨x,_,hx⟩ := hz
    exact ih x v j (hp x) h prior hx
  | issue m k ih =>
    rw [play,mem_support_bind_iff] at hz
    rw [permits] at hp
    obtain ⟨x,hx,ht⟩ := hz
    refine ih x v _ (hp.2 x) (h.prepend sign _ (.direct h.actual hx)) ?_ ht
    cases x
    · exact prior
    · intro w hw
      rcases List.mem_cons.mp hw with e|e
      · exact e.symm ▸ hp.1
      · exact prior w e
  | enroll i m _ _ _ ih jh =>
    rw [play,mem_support_bind_iff] at hz
    rw [permits] at hp
    obtain ⟨x,hx,ht⟩ := hz
    cases x with
    | none => exact jh _ _ hp.2.2 (h.prepend sign _ (.reserve h.actual hx)) prior ht
    | some r => exact ih _ _ hp.2.1 (h.put sign i m r hx) prior ht
  | «show» _ _ _ _ _ ih =>
    rw [play,mem_support_bind_iff] at hz
    rw [permits] at hp
    obtain ⟨x,_,ht⟩ := hz
    exact ih x _ _ (hp.2 x) h prior ht
  | reveal i m act z₀ k ih =>
    obtain ⟨x,hx,rest⟩ := h.drop sign i m act
    rw [permits] at hp
    rw [play,hx] at hz
    refine ih x _ _ (hp.2 x) rest ?_ hz
    intro w hw
    rcases List.mem_cons.mp hw with e|e
    · exact e.symm ▸ hp.1.1
    · exact prior w e

theorem initial {v : Vault n R} : Authentic sign (fun _ => none) v [] :=
  ⟨.start,by simp⟩

end Socket.Credential.MultiUser.Tree
