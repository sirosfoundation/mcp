-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPrefixReads

/-! Generate a common independent tape for the public query program.
Every call still goes through roStep in the original experiment. -/

namespace DeviceBinding.SharpDate.Profile
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


namespace Lookups

variable [DecidableEq Address]

theorem step_law (a : Address) (σ : Table) :
    (roStep a).run σ =ᵈ step a σ <$> ($ᵗ FieldWord) := by
  cases h : σ a with
  | none =>
    rw [PSDate.Config.fresh_step _ _ h,← map_eq_pure_bind]
    have use : step a σ = fun w => (w,Function.update σ a (some w)) := by
      funext w
      simp [step,h]
    rw [use]
  | some v =>
    have old : (roStep a).run σ = pure (v,σ) := by
      simp [roStep,h,StateT.run_bind,StateT.run_get]
    have use : step a σ = fun _ => (v,σ) := by funext w; simp [step,h]
    rw [old,use]
    exact (EvalDistEq.map_const _ _).symm

theorem fill_law (path : List Address) (σ : Table) (q : ℕ) (bound : path.length ≤ q) :
    go path σ =ᵈ fill path σ <$> tape q := by
  induction path generalizing σ q with
  | nil =>
    rw [go]
    exact (EvalDistEq.map_const (tape q) ([],σ)).symm
  | cons a rest ih =>
    cases q with
    | zero => simp at bound
    | succ q =>
      rw [go,tape]
      refine (EvalDistEq.bind (step_law a σ) (fun _ => EvalDistEq.rfl)).trans ?_
      rw [bind_map_left,map_bind]
      apply EvalDistEq.bind_right
      intro word
      have eq := (ih (step a σ word).2 q (Nat.le_of_succ_le_succ bound)).map
        (fun z => ((step a σ word).1 :: z.1,z.2))
      rw [Functor.map_map] at eq ⊢
      rw [map_eq_pure_bind] at eq
      simp only [fill,List.headD_cons,List.tail_cons]
      exact eq

theorem read_law (path : ListAt) (q : ℕ) (bound : ∀ p, (path p).length ≤ q)
    (p : Parameters) :
    read path p =ᵈ (fun words => prepare path words p) <$> tape q :=
  fill_law (path p) _ q (bound p)

end Lookups

end DeviceBinding.SharpDate.Profile
