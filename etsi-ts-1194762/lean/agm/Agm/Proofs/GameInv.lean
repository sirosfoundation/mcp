-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Game
import Agm.Proofs.EvalV

/-!
# P2.1 The prover phase: invariants and one step of the handler

For the game's handler (`sp = unifSpec`):
- `Inv`: every recorded explanation was taken over a prefix of the current received elements,
  explains the group arguments of its key, which is well formed; every well-formed key carries an
  explanation;
- `StBad`: some recorded challenge lies in the bad set of its hash input, explanations and basis
  prefix;
- `handler_step`: a step keeps `Inv` (given the certificate of the query) and appends the reply's
  group elements to the basis;
- `handler_bad`: from a state that is not bad, one step makes it bad with probability at most
  `ℓ/N` for a hash request and `0` otherwise.
-/

namespace Agm

open OracleComp OracleSpec GroupModel.Interaction
open scoped ENNReal

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]
variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Out E : Type} {ER : E → Type}

/-- The recorded explanations are over prefixes of the received elements and explain their keys'
group arguments; well-formed keys carry explanations. -/
structure Inv (A : AlgStarSetting F G m Stmt Proof Commit H Out) {σ : Type}
    (st : GState F G H σ) : Prop where
  len : ∀ key e En, st.cache key = some e → e.expl = some En → En.2 ≤ st.basis.length
  wf : ∀ key e, st.cache key = some e → key.2 = A.groupsOf key.1 → e.expl.isSome
  expl : ∀ key e En, st.cache key = some e → e.expl = some En →
    key.2 = A.groupsOf key.1 ∧ ExplainsAll (st.basis.take En.2) En.1 key.2

/-- Some recorded challenge is bad for its input, explanations and basis prefix. -/
def StBad (A : AlgStarSetting F G m Stmt Proof Commit H Out) {σ : Type}
    (st : GState F G H σ) : Prop :=
  ∃ key e En, st.cache key = some e ∧ e.expl = some En ∧
    e.chal ∈ A.badOf (st.basis.take En.2) key.1 En.1

theorem inv_empty (A : AlgStarSetting F G m Stmt Proof Commit H Out) {σ : Type}
    (gens : List G) (s : σ) : Inv A (⟨gens, fun _ => none, s⟩ : GState F G H σ) :=
  ⟨by simp, by simp, by simp⟩

theorem not_stBad_empty (A : AlgStarSetting F G m Stmt Proof Commit H Out) {σ : Type}
    (gens : List G) (s : σ) : ¬ StBad A (⟨gens, fun _ => none, s⟩ : GState F G H σ) := by
  simp [StBad]

/-- Appending elements keeps `Inv` and `StBad`'s prefixes. -/
theorem inv_append (A : AlgStarSetting F G m Stmt Proof Commit H Out) {σ σ' : Type}
    (st : GState F G H σ) (hst : Inv A st) (gs : List G) (s' : σ') :
    Inv A (⟨st.basis ++ gs, st.cache, s'⟩ : GState F G H σ') := by
  refine ⟨fun key e En he hE => ?_, fun key e he hk => hst.wf key e he hk,
    fun key e En he hE => ?_⟩
  · have := hst.len key e En he hE
    simp only [List.length_append]
    omega
  · have hn := hst.len key e En he hE
    simp only [List.take_append_of_le_length hn]
    exact hst.expl key e En he hE

theorem stBad_append_iff (A : AlgStarSetting F G m Stmt Proof Commit H Out) {σ σ' : Type}
    (st : GState F G H σ) (hst : Inv A st) (gs : List G) (s' : σ') :
    StBad A (⟨st.basis ++ gs, st.cache, s'⟩ : GState F G H σ') ↔ StBad A st := by
  unfold StBad
  constructor
  · rintro ⟨key, e, En, he, hE, hb⟩
    rw [List.take_append_of_le_length (hst.len key e En he hE)] at hb
    exact ⟨key, e, En, he, hE, hb⟩
  · rintro ⟨key, e, En, he, hE, hb⟩
    refine ⟨key, e, En, he, hE, ?_⟩
    rw [List.take_append_of_le_length (hst.len key e En he hE)]
    exact hb

end Agm
