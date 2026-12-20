-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MultiHistory

/-! The price of a show is taken before fresh presentation randomness.
Other transitions contribute only the continuation cost. The safety
predicate needs table and observation bounds on real reachable paths. -/
namespace Socket.Credential.MultiUser.Tree
open OracleComp OracleSpec ENNReal Session
variable {n : ℕ} {M R Q Y A B : Type} {a : Roster n M}
variable (sign : M → ProbComp (Option R)) (present : M → Option R → Q → ProbComp Y)
    (mock : M → Q → ProbComp Y) (price : M → Q → ℝ≥0∞) (post : A → Prop)

noncomputable def charge : {a : Roster n M} → Tree n M R Q Y A a → Vault n R → ℝ≥0∞
  | _, .done _, _ => 0
  | _, .toss p k, v => average p (fun x => charge (k x) v)
  | _, .issue m k, v => average (sign m) (fun x => charge (k x) v)
  | _, .enroll i m _ yes no, v => average (sign m) fun x =>
      match x with
      | none => charge no v
      | some r => charge yes (Function.update v i (some r))
  | _, .show i m _ q k, v => price m q + average (present m (v i) q) (fun y => charge (k y) v)
  | _, .reveal i _ _ _ k, v =>
      match v i with
      | none => 0
      | some r => charge (k r) (Function.update v i none)

def safe : {a : Roster n M} → Tree n M R Q Y A a → ℝ≥0∞ → Prop
  | _, .done z, _ => post z
  | _, .toss p k, d => ∀ x ∈ support p, safe (k x) d
  | _, .issue m k, d => ∀ r ∈ support (sign m), safe (k r) d
  | _, .enroll _ _ _ yes no, d => safe yes d ∧ safe no d
  | _, .show _ m _ q k, d =>
      ∃ b, price m q + b ≤ d ∧ ∀ r ∈ support (sign m), r ≠ none →
        tv (mock m q) (present m r q) ≤ price m q ∧
        ∀ y ∈ support (present m r q), safe (k y) b
  | _, .reveal _ m _ _ k, d => ∀ r, some r ∈ support (sign m) → safe (k r) d

variable (finish : A → Journal n M R → ProbComp B)
local notation "pay" => charge sign present price
local notation "walk" => play sign present finish
local notation "sim" => play sign (fun m _ => mock m) finish
local notation "safeAt" => safe sign present mock price post

theorem exposure (p : Tree n M R Q Y A a) (v : Vault n R) (j : Journal n M R)
    (d : ℝ≥0∞) (hs : safeAt p d) (h : Authentic sign a v j) :
    tv (sim p v j) (walk p v j) ≤ pay p v := by
  induction p generalizing v j d with
  | done =>
    rw [play,play,charge,same]
  | toss _ _ ih =>
    rw [safe] at hs
    rw [play,play,charge]
    exact (weighted _ _ _ _ _ (fun x hx => ih x _ _ d (hs x hx) h)).trans (by rw [same,zero_add])
  | issue m k ih =>
    rw [safe] at hs
    rw [play,play,charge]
    exact (weighted _ _ _ _ _ (fun x hx => ih x _ _ d (hs x hx)
      (h.prepend sign _ (.direct h.actual hx)))).trans (by rw [same,zero_add])
  | enroll i m _ yes no ih jh =>
    rw [safe] at hs
    rw [play,play,charge]
    refine (weighted (sign m) (sign m) _ _ _ ?_).trans (by rw [same,zero_add])
    rintro (_|r) hr
    · exact jh _ _ d hs.2 (h.prepend sign _ (.reserve h.actual hr))
    · exact ih _ _ d hs.1 (h.put sign i m r hr)
  | «show» i m act q k ih =>
    rw [safe] at hs
    obtain ⟨b,_,hstep⟩ := hs
    obtain ⟨mem,someR⟩ := h.hold sign i m act
    obtain ⟨one,next⟩ := hstep _ mem someR
    rw [play,play,charge]
    exact (weighted _ _ _ _ _ (fun x hx => ih x _ _ b (next x hx) h)).trans (add_le_add one le_rfl)
  | reveal i m act _ _ ih =>
    rw [safe] at hs
    obtain ⟨r,hr,rest⟩ := h.drop sign i m act
    have mem := (h.hold sign i m act).1
    rw [hr] at mem
    rw [play,play,charge,hr]
    exact ih r _ _ d (hs r mem) rest

end Socket.Credential.MultiUser.Tree
