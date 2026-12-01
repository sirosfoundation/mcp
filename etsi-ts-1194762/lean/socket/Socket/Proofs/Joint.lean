-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Statements.S2Pair
import Mathlib.Data.List.GetD

/-!
# P1.10 (J) The joint meaning

`jointMeaning : jointMeaningStatement X`. From compatible pairs:
* the core's result holds (`CoreSound`);
* each plugin's result holds (`PlugSound`): a failure event, or openings of its commitments with
  its relation when the issuance predicate holds;
* by the wiring (`Wired`), the plugin's commitments are the core's at `wire p o`, so each plugin
  opening and the core's opening at the same position open one commitment
  (`zip_opens_same`): either some pair differs, an explicit Pedersen relation
  (`pedRel_of_opens`), or the plugin's openings are the core's (`eq_of_zip_eq`).
-/

namespace Socket

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]

/-- Two different openings of one commitment are an explicit Pedersen relation. -/
theorem pedRel_of_opens {pg : PedGens G} {d : G} {a c : F × F} (ha : Opens pg d a)
    (hc : Opens pg d c) (hne : a ≠ c) : PedRel pg a c := by
  refine ⟨hne, ?_⟩
  unfold Opens at ha hc
  have h : a.1 • pg.Y0 + a.2 • pg.Y1 = c.1 • pg.Y0 + c.2 • pg.Y1 := ha.symm.trans hc
  rw [sub_smul, sub_smul]
  calc a.1 • pg.Y0 - c.1 • pg.Y0 + (a.2 • pg.Y1 - c.2 • pg.Y1) =
        (a.1 • pg.Y0 + a.2 • pg.Y1) - (c.1 • pg.Y0 + c.2 • pg.Y1) := by abel
    _ = 0 := by rw [h, sub_self]

/-- Pairs of openings of the same commitments, position by position. -/
theorem zip_opens_same {pg : PedGens G} : ∀ {D : List G} {ops L : List (F × F)},
    List.Forall₂ (Opens pg) D ops → List.Forall₂ (Opens pg) D L →
      ∀ a c, (a, c) ∈ ops.zip L → ∃ d, Opens pg d a ∧ Opens pg d c
  | _, _, _, .nil, .nil, _, _, h => by simp at h
  | _, _, _, .cons h₁ t₁, .cons h₂ t₂, a, c, h => by
      rw [List.zip_cons_cons, List.mem_cons] at h
      rcases h with h | h
      · cases h
        exact ⟨_, h₁, h₂⟩
      · exact zip_opens_same t₁ t₂ a c h

/-- Two lists of one length that agree pairwise are equal. -/
theorem eq_of_zip_eq {β : Type} : ∀ {l₁ l₂ : List β}, l₁.length = l₂.length →
    (∀ a b, (a, b) ∈ l₁.zip l₂ → a = b) → l₁ = l₂
  | [], [], _, _ => rfl
  | a :: l₁, b :: l₂, hlen, h => by
      have hab := h a b (by simp)
      have hl := eq_of_zip_eq (l₁ := l₁) (l₂ := l₂) (by simpa using hlen)
        (fun x y hxy => h x y (by simp [hxy]))
      rw [hab, hl]

variable {L P : ℕ} {Stmt Proof Commit : Fin (P + 1) → Type} {H Chal Out : Type}
  {S : StarSetting (P + 1) Stmt Proof Commit H Chal Out} {I : Issuer F G L}

/-- The core's openings at the wired positions open the plugin's commitments. -/
theorem forall₂_wire {pg : PedGens G} {C : List G} {opsC : List (F × F)}
    (hC : List.Forall₂ (Opens pg) C opsC) {ws : List ℕ} (hws : ∀ b ∈ ws, b < C.length) :
    List.Forall₂ (Opens pg) (ws.map fun b => C.getD b 0)
      (ws.map fun b => opsC.getD b (0, 0)) := by
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr fun b hb => ?_
  have hlt := hws b hb
  have hlen := hC.length_eq
  rw [List.getD_eq_getElem C 0 hlt, List.getD_eq_getElem opsC (0, 0) (hlen ▸ hlt)]
  exact (List.forall₂_iff_get.mp hC).2 _ _ _

/-- **(J) The joint meaning.** -/
theorem jointMeaning (X : PairSocket F G L P S I) : jointMeaningStatement X := by
  intro hcore hplug hwired k o π₂ hok hpk hpairs
  have hc := hcore k (S.stmt 0 o) (S.proof 0 o) (π₂ 0) hpk (hpairs 0)
  refine ⟨hc, fun m A e opsC hsig p => ?_⟩
  have hp := hplug p (S.stmt p.succ o) (S.proof p.succ o) (π₂ p.succ) (hpairs p.succ)
  obtain ⟨hws, hcom⟩ := hwired o hok p
  change X.coreExt (S.stmt 0 o) (S.proof 0 o) (π₂ 0) = _ at hsig
  rw [hsig] at hc
  obtain ⟨hC, -, -, -⟩ := hc
  revert hp
  cases X.ext p (S.stmt p.succ o) (S.proof p.succ o) (π₂ p.succ) with
  | inr b => exact id
  | inl r =>
    obtain ⟨ops, w⟩ := r
    rintro ⟨hops, hrel⟩
    rw [hcom] at hops
    have hL := forall₂_wire hC hws
    by_cases hdiff : ∃ a c, (a, c) ∈ ops.zip ((X.wire p o).map fun b => opsC.getD b (0, 0)) ∧
        a ≠ c
    · left
      obtain ⟨a, c, hmem, hne⟩ := hdiff
      obtain ⟨d, had, hcd⟩ := zip_opens_same hops hL a c hmem
      exact ⟨a, c, hmem, pedRel_of_opens had hcd hne⟩
    · right
      push Not at hdiff
      have heq : ops = (X.wire p o).map fun b => opsC.getD b (0, 0) :=
        eq_of_zip_eq (hops.length_eq.symm.trans hL.length_eq) hdiff
      refine ⟨?_, fun hiss => hrel hiss⟩
      rw [heq, List.map_map]
      rfl

end Socket
