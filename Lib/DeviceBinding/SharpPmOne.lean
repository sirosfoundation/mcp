-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPmReport

/-! One actual signing attempt followed by a fresh verifier nonce on
success. A refusal has an empty log. A presentation abort retains the
entry, nonce, and complete (possibly updated) tagged cache. -/

namespace DeviceBinding.SharpVec.WithPm.Show
open AcceptedTranscript AcceptedTranscript.G2 Star Socket Honest
open OracleComp OracleSpec ENNReal
open SharpDate.Honest (fee)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {L N D k : ℕ} (p : Config L N D) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (x : BLSScalar) {Raw : Type} (pol : Policy L Raw)
    (m : Fin L → Raw) (pk : BlsG1) (h : BLSScalar)
    (nonce : ProbComp PluginNonce) [DecidableEq (Address L N D)]
    (σ : Honest.Table L N D) (τ : DatePm.Last.Table)

def polynomial (v : Fin L → BLSScalar) :=
  Pseudonym.polynomialValue pm.scopeScalar
    (fun j => v (p.layout.pos (pm.positions j))) • pm.scopePoint

structure Extra (v : Fin L → BLSScalar) : Prop where
  allowed : admits p pm v
  count : 1 ≤ k
  op : pm.scopePoint ≠ 0
  bp : pm.basePoint ≠ 0
  nz : polynomial p pm v ≠ 0
  diff : polynomial p pm v ≠ pm.basePoint

abbrev Attempt (L N D k : ℕ) (Raw : Type) :=
  List (Entry L Raw) × Option (PluginNonce × Full L N D k) × Cache (Hash L N D) FieldWord

local notation "I" => issue p x pol m pk

noncomputable def one : ProbComp (Attempt L N D k Raw) := do
  let e ← $ᵗ BLSScalar
  match I e with
  | none => pure ([],none,Sum.elim τ σ)
  | some a =>
    let n ← nonce
    let v ← observed p n hash pm cyclic (Honest.credential h a.input a.reply) σ τ x
    pure ([a],some (n,v),cache v.1)

def delivered (z : Attempt L N D k Raw) : Prop :=
  ∃ a n v, z = ([a],some (n,v),cache v.1) ∧ Logged p x pol m pk a ∧ v.2.2.2 = some true

private theorem fixed {A B : Type} (src : ProbComp A) (next : A → ProbComp B)
    (test : B → Prop) (value : ℝ≥0∞)
    (law : ∀ a, Pr{let b ← next a}[test b] = value) :
    Pr{let b ← src >>= next}[test b] = value := by
  rw [prEvent_bind_eq_tsum]
  simp_rw [law]
  rw [ENNReal.tsum_mul_right,tsum_prEvent_eq_one,one_mul]

theorem one_exact (setup : Setup p x) (ok : Admissible p pol m pk h)
    (extra : Extra p pm (pol.encode ∘ m)) :
    Pr{let z ← one p hash pm cyclic x pol m pk h nonce σ τ}[delivered p x pol m pk z] =
      (1 - fee) ^ (N + 3) := by
  unfold one
  refine Guard.signed x (N + 2) _ _ ?_ ?_
  · intro e good
    have issued : I e ≠ none := mt (issue_iff p x pol m pk h setup ok e).mp good
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp issued
    obtain ⟨eq,ready⟩ := ready_of_issue p x pol m pk h setup ok e ha
    have log := (exact_entry p x pol m pk e ha).2
    have act : Extra p pm a.input.2 := by rw [eq]; exact extra
    have valid : Valid p pm (Honest.credential h a.input a.reply) x :=
      ⟨ready,act.allowed,act.count,act.op,act.bp,act.nz,act.diff⟩
    rw [ha]
    apply fixed
    intro n
    rw [← map_eq_pure_bind,prEvent_map]
    refine (prEvent_congr _ _ _ (fun z => ?_)).trans
      (acceptance p n hash pm cyclic _ σ τ x valid)
    constructor
    · rintro ⟨_,_,_,eq',_,pass⟩
      cases eq'
      exact pass
    · exact fun pass => ⟨a,n,z,rfl,log,pass⟩
  · intro e denied
    rw [(issue_iff p x pol m pk h setup ok e).mpr denied]
    simp [delivered]

end DeviceBinding.SharpVec.WithPm.Show
