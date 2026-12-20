-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Star.PosRun.Inv
import VCVio.CryptoFoundations.Rewinding.FixedTape

/-!
# 2.6 The positional run with its coins on the fixed tape

Under VCV-io's fixed-tape reset policy (`Rewinding.fixedTape`), the coins of `posRun` are read
from a tape (`FixedTape.answer`, state: the sampled tape entries and the cursor). `tapeFusedImpl c`
is the fused handler of `Star/PosRun/Fused.lean` with that third layer fused in as well
(`tapeFused_compose`, again `simulateQ_StateT_StateT_compose`): a coin reads the tape; a
random-oracle query is answered as by `fusedImpl c` and leaves the tape alone.

Every step preserves: a prefix of the log, a lower bound of the tape (the tape only grows,
`FixedTape.grows`), and the counter being the log's length.
-/

open OracleComp OracleSpec Rewinding

namespace Star

variable {H Chal : Type} [DecidableEq H] [Inhabited Chal]

/-- The state of the fixed tape: the sampled entries and the cursor. -/
abbrev TapeState := FixedTape.tapeSpec.QueryCache × FixedTape.Cursor

/-- The fused positional run with its coins read from the fixed tape. -/
def tapeFusedImpl {n : ℕ} (c : Fin n → Chal) :
    QueryImpl (VSpec H Chal) (StateT (FState H Chal × TapeState) ProbComp) :=
  fun t => StateT.mk fun st => (fun r => (r.1.1, (r.1.2, r.2))) <$>
    (simulateQ FixedTape.answer ((fusedImpl c t).run st.1)).run st.2

variable {n : ℕ} (c : Fin n → Chal)

/-- **Fusion with the tape.** -/
theorem tapeFused_compose {β : Type} (oa : OracleComp (VSpec H Chal) β) (s : FState H Chal)
    (τ : TapeState) :
    (simulateQ FixedTape.answer ((simulateQ (fusedImpl c) oa).run s)).run τ =
      (fun r => ((r.1, r.2.1), r.2.2)) <$> (simulateQ (tapeFusedImpl c) oa).run (s, τ) :=
  simulateQ_StateT_StateT_compose _ _ _ (fun q s τ => by
    change _ = (fun r => ((r.1, r.2.1), r.2.2)) <$> ((fun r => (r.1.1, (r.1.2, r.2))) <$>
      (simulateQ FixedTape.answer ((fusedImpl c q).run s)).run τ)
    rw [Functor.map_map]
    exact (id_map _).symm) _ _ _

theorem tapeFused_inl_run (k : ℕ) (s : FState H Chal) (τ : TapeState) :
    (tapeFusedImpl c (.inl k)).run (s, τ) =
      (fun p => (p.1, (s, p.2))) <$> (FixedTape.answer k).run τ := by
  change (fun r => (r.1.1, (r.1.2, r.2))) <$>
    (simulateQ FixedTape.answer ((fusedImpl c (.inl k)).run s)).run τ = _
  rw [fusedImpl_inl_run, simulateQ_map, simulateQ_spec_query, StateT.run_map, Functor.map_map]

theorem tapeFused_inr_run (mc : Unit × H) (s : FState H Chal) (τ : TapeState) :
    (tapeFusedImpl c (.inr mc)).run (s, τ) =
      (fun p => (p.1, (p.2, τ))) <$> (fusedImpl c (.inr mc)).run s := by
  change (fun r => (r.1.1, (r.1.2, r.2))) <$>
    (simulateQ FixedTape.answer ((fusedImpl c (.inr mc)).run s)).run τ = _
  cases h : s.1.1 mc with
  | some v => rw [fusedImpl_inr_run_some c mc s h]; simp
  | none => rw [fusedImpl_inr_run_none c mc s h]; simp

/-- The support of one step: a coin keeps the fused state and moves only the tape; a
random-oracle query keeps the tape and steps the fused state. -/
theorem mem_support_tapeFused (t : (VSpec H Chal).Domain) (st : FState H Chal × TapeState)
    {z : (VSpec H Chal).Range t × (FState H Chal × TapeState)}
    (hz : z ∈ support ((tapeFusedImpl c t).run st)) :
    (∃ k, t = .inl k ∧ z.2.1 = st.1 ∧ st.2.1 ≤ z.2.2.1) ∨
      (∃ mc, t = .inr mc ∧ z.2.2 = st.2 ∧
        ∃ y ∈ support ((fusedImpl c (.inr mc)).run st.1), z.2.1 = y.2) := by
  rcases st with ⟨s, w, cur⟩
  rcases t with k | mc
  · rw [tapeFused_inl_run, support_map] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    exact Or.inl ⟨k, rfl, rfl, FixedTape.grows k w cur p hp⟩
  · rw [tapeFused_inr_run, support_map] at hz
    obtain ⟨p, hp, rfl⟩ := hz
    exact Or.inr ⟨mc, rfl, rfl, p, hp, rfl⟩

/-- The log only grows. -/
theorem tapeFused_logPrefix (l₀ : List (Unit × H)) :
    QueryImpl.PreservesInv (tapeFusedImpl (H := H) c)
      (fun st => l₀ <+: st.1.1.2) := by
  intro t st hs z hz
  rcases mem_support_tapeFused c t st hz with ⟨k, -, h, -⟩ | ⟨mc, -, -, y, hy, h⟩
  · rw [h]; exact hs
  · rw [h]; exact logPrefix_persists c l₀ (.inr mc) st.1 hs y hy

/-- The tape only grows. -/
theorem tapeFused_tapeGrows (w₀ : FixedTape.tapeSpec.QueryCache) :
    QueryImpl.PreservesInv (tapeFusedImpl (H := H) c) (fun st => w₀ ≤ st.2.1) := by
  intro t st hs z hz
  rcases mem_support_tapeFused c t st hz with ⟨k, -, -, h⟩ | ⟨mc, -, h, -⟩
  · exact hs.trans h
  · rw [h]; exact hs

/-- The counter is the length of the log. -/
theorem tapeFused_counter :
    QueryImpl.PreservesInv (tapeFusedImpl (H := H) c) (fun st => st.1.2 = st.1.1.2.length) := by
  intro t st hs z hz
  rcases mem_support_tapeFused c t st hz with ⟨k, -, h, -⟩ | ⟨mc, -, -, y, hy, h⟩
  · rw [h]; exact hs
  · rw [h]
    rcases mem_support_fusedImpl c _ st.1 hy with h' | ⟨mc', -, -, h'⟩
    · rw [h']; exact hs
    · rw [h']; simp [hs]

end Star
