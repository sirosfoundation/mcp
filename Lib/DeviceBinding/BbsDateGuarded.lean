-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.BbsDateCell
import Socket.Credential.SessionOracle

/-! # A simulator that never overwrites a prior reply

The extra test is made only on the two proposed addresses. A simulated
collision returns an abort and the unchanged cache. In the actual game
an old address is answered with the existing reply as usual. -/

namespace DeviceBinding.BbsDate.Config.Single
open AcceptedTranscript AcceptedTranscript.G2 Star Socket BbsVectorPrivacy
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {N L U : ℕ} {Msg : Type} {C : Config L N Msg} (p : C.Single U)
    (w : Witness BLSScalar BlsG1 U N)
local notation "Trial" => Output L N Msg × Table

def guarded (σ : Table) (b : FieldWord) (s : BbsReturn U N) (d : RangeReturn) : Trial :=
  match s.1 with
  | none => (none, σ)
  | some a =>
    if (σ (p.scalarKey a)).isSome || (σ (p.rangeKey d.1)).isSome then (none,σ)
    else p.finish σ b s d

noncomputable def withPrior (t : IssuerSample BlsG1) (σ : Table) : ProbComp Trial := do
  let b ← $ᵗ FieldWord
  let s ← rawSampleSim p.stmt t (scalarAnswer b)
  let d ← PSDate.Privacy.dateSimulator C.date C.pg p.ds p.cyclic
  pure (p.guarded σ b s d)

theorem rangeNames (d : RangeReturn) :
    p.Names (p.rangeKey d.1) (p.stmt.commitments C.date.position) :=
  Or.inr ⟨(C.date.fs C.pg).firstMsg p.ds d.1,rfl⟩

theorem clear_eq (σ : Table) (t : IssuerSample BlsG1)
    (clear : p.Clear σ (p.stmt.commitments C.date.position)) :
    p.withPrior t σ = p.simulator t σ := by
  unfold withPrior simulator
  refine bind_congr fun b => bind_congr fun s => bind_congr fun d => ?_
  cases hs : s.1 with
  | none => simp only [guarded,finish,hs]
  | some a =>
    simp only [guarded,hs,clear _ (p.scalarNames a),clear _ (p.rangeNames d)]
    rfl

def ExtendsByTwo (σ τ : Table) : Prop :=
  (∀ j a, σ j = some a → τ j = some a) ∧
  ∃ k l, p.InScope k ∧ p.InScope l ∧ ∀ j, j ≠ k → j ≠ l → τ j = σ j

theorem unchanged (σ : Table) (d : RangeReturn) : p.ExtendsByTwo σ σ :=
  ⟨fun _ _ h => h,p.rangeKey d.1,p.rangeKey d.1,⟨_,p.rangeNames d⟩,⟨_,p.rangeNames d⟩,
    fun _ _ _ => rfl⟩

theorem guarded_cache (σ : Table) (b : FieldWord) (s : BbsReturn U N) (d : RangeReturn) :
    p.ExtendsByTwo σ (p.guarded σ b s d).2 := by
  unfold guarded
  cases hs : s.1 with
  | none => exact p.unchanged σ d
  | some a =>
    dsimp only
    split
    next => exact p.unchanged σ d
    next fresh =>
      simp only [Bool.or_eq_true,Option.isSome_iff_ne_none,not_or,not_not] at fresh
      simp only [finish,hs]
      refine ⟨?_,p.scalarKey a,p.rangeKey d.1,⟨_,p.scalarNames a⟩,⟨_,p.rangeNames d⟩,?_⟩
      · intro j u hu
        have left : j ≠ p.scalarKey a := by rintro rfl; rw [fresh.1] at hu; cases hu
        have right : j ≠ p.rangeKey d.1 := by rintro rfl; rw [fresh.2] at hu; cases hu
        rw [Function.update_of_ne right,Function.update_of_ne left,hu]
      · intro j h g
        rw [Function.update_of_ne g,Function.update_of_ne h]

theorem simulated_cache (σ : Table) (t : IssuerSample BlsG1) {z : Trial}
    (support : z ∈ support (p.withPrior t σ)) : p.ExtendsByTwo σ z.2 := by
  simp only [withPrior,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at support
  obtain ⟨b,_,s,_,d,_,rfl⟩ := support
  exact p.guarded_cache σ b s d

theorem ExtendsByTwo.growth {p : C.Single U} {σ τ : Table}
    (h : p.ExtendsByTwo σ τ) (n : ℕ) (size : CacheSize σ n) : CacheSize τ (n+2) := by
  obtain ⟨_,x,y,_,_,other⟩ := h
  obtain ⟨l,len,covered⟩ := size
  refine ⟨x :: y :: l,by simp; omega,?_⟩
  intro j hj
  by_cases a : j = x
  · exact List.mem_cons.mpr (.inl a)
  by_cases b : j = y
  · exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl b)))
  rw [other j a b] at hj
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (covered j hj))

end DeviceBinding.BbsDate.Config.Single
