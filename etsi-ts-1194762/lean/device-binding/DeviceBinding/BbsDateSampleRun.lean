-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.BbsDateSample

/-! # Both lazy scalar reads, the packet or rejection, and the final table

There is no lookup on a zero randomizer. A post-query abort preserves
the actual cache. The proof of the simulation equality uses freshness of
both address families in the initial cache, not freshness after selection. -/

namespace DeviceBinding.BbsDate.Config.Single
open AcceptedTranscript AcceptedTranscript.G2 Star Socket BbsVectorPrivacy
open OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {N L U : ℕ} {Msg : Type} {C : Config L N Msg} (p : C.Single U)
  (w : Witness BLSScalar BlsG1 U N)
local notation "Tape" => AttemptTape BLSScalar U N
local notation "Board" => PSDate.Privacy.Board C.date

def dateAddress (t : Board) : Addresses :=
  (1,C.date.payload p.ds (portDateFirst C.date
    (DateRange.first (dateModel C.date C.pg p.ds p.cyclic) (dateWitness C.date (p.op w)) t)))

def dateAnswer (t : Board) (b : FieldWord) : RangeReturn :=
  (dateProof C.date C.pg p.ds p.cyclic (p.op w) t (scalarAnswer b),b)

theorem date_first (t : Board) (b : FieldWord) :
    p.rangeKey (p.dateAnswer w t b).1 = p.dateAddress w t :=
  congrArg (fun v => ((1 : Fin 2),C.date.payload p.ds v))
    (dateProof_first C.date C.pg p.ds p.cyclic (p.op w) t (scalarAnswer b))

theorem different (t : Board) (a : Announcements BlsG1 N) :
    p.dateAddress w t ≠ p.scalarKey a :=
  fun h => (by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.fst h)

open Classical in
noncomputable def play (σ : Table) (u : Tape) (t : Board) : ProbComp (Output L N Msg × Table) :=
  if nz : u.1.1 ≠ 0 ∧ u.1.2 ≠ 0 then do
    let r : Nonzero BLSScalar × Nonzero BLSScalar :=
      (⟨u.1.1,nz.1⟩,⟨u.1.2,nz.2⟩)
    let a := first p.stmt w r u.2
    let y ← (roStep (p.scalarKey a)).run σ
    let z ← (roStep (p.dateAddress w t)).run y.2
    let c := scalarAnswer y.1
    let v := respond w r c u.2
    pure (if ValidResponse p.stmt a c v then some (p.pack a v y.1 (p.dateAnswer w t z.1))
          else none,z.2)
  else pure (none, σ)

noncomputable def run (σ : Table) : ProbComp (Output L N Msg × Table) := do
  let u ← $ᵗ Tape
  let t ← $ᵗ Board
  p.play w σ u t

theorem fresh_play (σ : Table) (u : Tape) (t : Board)
    (clear : ∀ a, σ (p.scalarKey a) = none) (fresh : σ (p.dateAddress w t) = none) :
    p.play w σ u t =ᵈ
      (do
        let b ← $ᵗ FieldWord
        let d ← $ᵗ FieldWord
        pure (p.finish σ b (rawAttemptAtTape p.stmt w (scalarAnswer b) u) (p.dateAnswer w t d))) := by
  classical
  by_cases nz : u.1.1 ≠ 0 ∧ u.1.2 ≠ 0
  · let r : Nonzero BLSScalar × Nonzero BLSScalar :=
      (⟨u.1.1,nz.1⟩,⟨u.1.2,nz.2⟩)
    let a := first p.stmt w r u.2
    simp only [play,dite_eq_left nz]
    rw [roStep_run_fresh _ _ (clear a),bind_map_left]
    refine EvalDistEq.rfl.bind fun b => ?_
    have cell : Function.update σ (p.scalarKey a) (some b) (p.dateAddress w t) = none :=
      (Function.update_of_ne (p.different w t a) _ _).trans fresh
    rw [roStep_run_fresh _ _ cell,bind_map_left]
    refine EvalDistEq.rfl.bind fun d => ?_
    simp only [rawAttemptAtTape,dite_eq_left nz,finish,date_first]
    split <;> rfl
  · simp only [play,dite_eq_right nz,rawAttemptAtTape,finish]
    refine EvalDistEq.symm ?_
    exact (EvalDistEq.bind_right _ (fun _ => EvalDistEq.bind_const _ _)).trans (EvalDistEq.bind_const _ _)

theorem run_ideal (σ : Table)
    (clear : ∀ a, σ (p.scalarKey a) = none) (fresh : ∀ t, σ (p.dateAddress w t) = none) :
    p.run w σ =ᵈ p.ideal w σ := by
  unfold run ideal
  refine (EvalDistEq.bind_right _ (fun u => EvalDistEq.bind_right _
    (fun t => p.fresh_play w σ u t clear (fresh t)))).trans ?_
  refine (EvalDistEq.bind_right _ (fun _ => EvalDistEq.bind_bind_swap _ _ _)).trans ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.rfl.bind fun b => ?_
  have eq := rawAttemptAt_eager_eq p.stmt w (scalarAnswer b)
  refine EvalDistEq.trans ?_ (eq.symm.bind_left _)
  rw [bind_map_left]
  simp only [PSDate.Privacy.date,bind_assoc,pure_bind]
  exact EvalDistEq.rfl

theorem single_privacy (x : BLSScalar) (ok : p.Admitted w x)
    (t : IssuerSample BlsG1) (ht : t.Valid x) :
    p.run w (fun _ => none) =ᵈ p.simulator t (fun _ => none) :=
  (p.run_ideal w _ (fun _ => rfl) (fun _ => rfl)).trans
    (p.ideal_simulation w x ok t ht _)

end DeviceBinding.BbsDate.Config.Single
