-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayScans

/-! Exact positional semantics for a three-query tape and its two scans. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential

namespace HonestRun
open Rewinding

abbrev Row := Fin 9 → FieldWord
abbrev State := FState Address FieldWord

def atSlot (i : Fin 3) : Fin 9 := ⟨i.val,by omega⟩
def answers (c : Row) : Words := c ∘ atSlot
def order (k : Fin 3 → Address) := [((),k 0),((),k 1),((),k 2)]

variable [DecidableEq Address] (c : Row) (k : Fin 3 → Address)

private theorem scan_steps (s u v y : State) (a : Words)
    (h₀ : (fusedImpl c (.inr ((),k 0))).run s = pure (a 0,u))
    (h₁ : (fusedImpl c (.inr ((),k 1))).run u = pure (a 1,v))
    (h₂ : (fusedImpl c (.inr ((),k 2))).run v = pure (a 2,y)) :
    (simulateQ (fusedImpl c) (scan k)).run s = pure (a,y) := by
  simp only [scan,seqFin,simulateQ_bind,simulateQ_spec_query,simulateQ_pure,
    StateT.run_bind,StateT.run_pure,pure_bind]
  rw [show (1:Fin 3) = (0:Fin 2).succ by rfl] at h₁
  rw [show (2:Fin 3) = (0:Fin 1).succ.succ by rfl] at h₂
  simp only [h₀,h₁,h₂,pure_bind]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem scan_law (h : Function.Injective k) :
    ∃ s : State, s.1.2 = order k ∧ s.2 = 3 ∧
      (simulateQ (fusedImpl c) (scan k)).run ((∅,[]),0) = pure (answers c,s) ∧
      (simulateQ (fusedImpl c) (scan k)).run s = pure (answers c,s) := by
  let u : State := (((∅ : ((Unit × Address →ₒ FieldWord) : OracleSpec _).QueryCache).cacheQuery
      ((),k 0) (c 0),[((),k 0)]),1)
  let v : State := ((u.1.1.cacheQuery ((),k 1) (c 1),[((),k 0),((),k 1)]),2)
  let s : State := ((v.1.1.cacheQuery ((),k 2) (c 2),order k),3)
  have ne (i j : Fin 3) (ij : i ≠ j) : ((),k i) ≠ ((),k j) :=
    fun e => ij (h (Prod.mk.inj e).2)
  refine ⟨s,rfl,rfl,scan_steps c k _ u v _ _ ?_ ?_ ?_,scan_steps c k s s s s _ ?_ ?_ ?_⟩
  · exact fusedImpl_inr_run_none c _ _ rfl
  · refine fusedImpl_inr_run_none c _ u ?_
    dsimp [u]
    rw [QueryCache.cacheQuery_of_ne _ _ (ne 1 0 (by decide))]
    rfl
  · refine fusedImpl_inr_run_none c _ v ?_
    dsimp [v,u]
    rw [QueryCache.cacheQuery_of_ne _ _ (ne 2 1 (by decide)),
      QueryCache.cacheQuery_of_ne _ _ (ne 2 0 (by decide))]
    rfl
  · apply fusedImpl_inr_run_some
    dsimp [s,v,u]
    rw [QueryCache.cacheQuery_of_ne _ _ (ne 0 2 (by decide)),
      QueryCache.cacheQuery_of_ne _ _ (ne 0 1 (by decide)),QueryCache.cacheQuery_self]
    rfl
  · apply fusedImpl_inr_run_some
    dsimp [s,v]
    rw [QueryCache.cacheQuery_of_ne _ _ (ne 1 2 (by decide)),QueryCache.cacheQuery_self]
    rfl
  · exact fusedImpl_inr_run_some c _ _ (QueryCache.cacheQuery_self _ _ _)

theorem index (h : Function.Injective k) (i : Fin 3) :
    posIdx (order k) (k i) = some (atSlot i) := by
  have length : i.val < (order k).length := i.isLt
  have first : (order k).idxOf? ((),k i) = some i.val := by
    refine List.idxOf?_eq_some_iff.mpr ⟨length,?_,?_⟩
    · fin_cases i <;> rfl
    · intro j hj
      have hj' : j < 3 := hj.trans i.isLt
      have eq : (order k)[j] = ((),k ⟨j,hj'⟩) := by
        have E : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases E with rfl | rfl | rfl <;> rfl
      exact fun he => (Nat.ne_of_lt hj) (congrArg Fin.val (h (Prod.mk.inj (eq.symm.trans he)).2))
  unfold posIdx
  rw [first]
  simp [atSlot,show i.val < 9 by omega]

end HonestRun
end DeviceBinding.SharpDate.Replay
