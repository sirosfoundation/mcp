-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.TreeM.Success

/-!
# P6.9 (XT′) Agreement of outputs through a round of a tree proof

`TAgree tf stmtOf proofOf m o o'`: the same statement, the same transcripts `pre r` for `r ≤ m`
and the same challenges for `r < m`. It is reflexive, transitive and decreasing in `m`; on the
reruns of an eager table of the positional run it relates two tables that agree below the position
`j` of round `m` and keep that round at `j` (`tagree_fork`: the prefix lemma
`Star.eagerTable_hashOf_eq` and `Consistent`). No order of the prover's queries is assumed.

Also: `drop_ofFn_cons` (the round reached by dropping `m` rounds is round `m`) and `leafOK_round`
(an accepted leaf has every round at a position, accepted with its value).
-/

open OracleComp OracleSpec Rewinding

namespace Socket

open Star

theorem drop_ofFn_cons {μ : ℕ} {β : Type} (g : Fin μ → β) {m : ℕ} {ρ : β} {R : List β}
    (h : (List.ofFn g).drop m = ρ :: R) : ∃ hm : m < μ, ρ = g ⟨m, hm⟩ := by
  have hm : m < (List.ofFn g).length := by
    by_contra hc
    rw [List.drop_eq_nil_of_le (not_lt.mp hc)] at h
    cases h
  rw [List.drop_eq_getElem_cons hm, List.cons.injEq] at h
  refine ⟨by simpa using hm, ?_⟩
  rw [← h.1, List.getElem_ofFn]

theorem leafOK_round {M P : ℕ} {Chal α : Type} {R₀ : List (RoundData M Chal)}
    {idx : Fin M → α → Option (Fin P)} {ver : Fin M → α → Chal → Bool} {c : Fin P → Chal}
    {b : α} (h : leafOK R₀ idx ver c b = true) {ρ : RoundData M Chal} (hρ : ρ ∈ R₀) :
    ∃ j, idx ρ.entry b = some j ∧ ver ρ.entry b (c j) = true := by
  simp only [leafOK, List.all_eq_true] at h
  have := h ρ hρ
  cases hj : idx ρ.entry b with
  | none => simp [hj] at this
  | some j => simp only [hj] at this; exact ⟨j, rfl, this⟩

section agree

variable {Chal Out A Q : Type} {μ : ℕ} {Pre : Fin μ → Type} (tf : TreeFS μ A Q Chal Pre)
  (stmtOf : Out → A) (proofOf : Out → Q)

/-- **Agreement through round `m`** (see the module docstring). -/
def TAgree (m : ℕ) (o o' : Out) : Prop :=
  stmtOf o = stmtOf o' ∧ ∀ r : Fin μ, (r : ℕ) ≤ m →
    tf.pre r (stmtOf o) (proofOf o) = tf.pre r (stmtOf o') (proofOf o') ∧
    ((r : ℕ) < m → tf.chal r (stmtOf o) (proofOf o) = tf.chal r (stmtOf o') (proofOf o'))

theorem TAgree.refl (m : ℕ) (o : Out) : TAgree tf stmtOf proofOf m o o :=
  ⟨rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩

theorem TAgree.trans {m : ℕ} {o o' o'' : Out} (h : TAgree tf stmtOf proofOf m o o')
    (h' : TAgree tf stmtOf proofOf m o' o'') : TAgree tf stmtOf proofOf m o o'' :=
  ⟨h.1.trans h'.1, fun r hr => ⟨(h.2 r hr).1.trans (h'.2 r hr).1,
    fun hlt => ((h.2 r hr).2 hlt).trans ((h'.2 r hr).2 hlt)⟩⟩

theorem TAgree.mono {m : ℕ} {o o' : Out} (h : TAgree tf stmtOf proofOf (m + 1) o o') :
    TAgree tf stmtOf proofOf m o o' :=
  ⟨h.1, fun r hr => ⟨(h.2 r (by omega)).1, fun hlt => (h.2 r (by omega)).2 (by omega)⟩⟩

end agree

variable {M : ℕ} {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

omit [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal] in
/-- The rounds of a tree proof. -/
theorem rounds_tree {μ : ℕ} (rnd : Fin μ → Fin M) (ts : TreeSlot μ Chal) (A Q : Type)
    (Pre : Fin μ → Type) (tf : TreeFS μ A Q Chal Pre) (stmtOf : Out → A) (proofOf : Out → Q) :
    (LayoutProof.tree μ rnd ts A Q Pre tf stmtOf proofOf).rounds = List.ofFn fun r =>
      (⟨rnd r, ts.arity r - 1, (ts.arity r - 1) * (ts.round r).ell, (ts.round r).compat⟩ :
        RoundData M Chal) := rfl

omit [DecidableEq Chal] [SampleableType Chal] in
/-- **The fork step**: two tables of an eager table of the positional run that agree below the
position `j` of round `m` and keep that round at `j` agree through round `m`. -/
theorem tagree_fork (S : StarSetting M Stmt Proof Commit H Chal Out)
    (Pv : OracleComp (ProverSpec H Chal) Out) {q : ℕ}
    {F : (Fin (q + M) → Chal) → RunOut M q Out}
    (hF : F ∈ support (Rewinding.fixedTape.eagerTable (posRun S Pv q))) {μ : ℕ}
    (rnd : Fin μ → Fin M) (ts : TreeSlot μ Chal) (A Q : Type) (Pre : Fin μ → Type)
    (tf : TreeFS μ A Q Chal Pre) (stmtOf : Out → A) (proofOf : Out → Q)
    (hcons : (LayoutProof.tree μ rnd ts A Q Pre tf stmtOf proofOf).Consistent S)
    (m : ℕ) (ρ : RoundData M Chal) (R : List (RoundData M Chal)) (c c' : Fin (q + M) → Chal)
    (j : Fin (q + M))
    (hR : (LayoutProof.tree μ rnd ts A Q Pre tf stmtOf proofOf).rounds.drop m = ρ :: R)
    (hcc : ∀ k, k < j → c k = c' k) (hj : (F c).idx ρ.entry = some j)
    (hj' : (F c').idx ρ.entry = some j) :
    TAgree tf stmtOf proofOf m (F c).out (F c').out := by
  rw [rounds_tree] at hR
  obtain ⟨hm, rfl⟩ := drop_ofFn_cons _ hR
  have hh := eagerTable_hashOf_eq S Pv q hF hcc hj hj'
  obtain ⟨-, -, h3⟩ := hcons ⟨m, hm⟩ (F c).out
  obtain ⟨hst, hpre⟩ := h3 (F c').out hh
  exact ⟨hst, fun r hr => hpre r hr⟩

end Socket
