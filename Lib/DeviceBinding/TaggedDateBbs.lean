-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.TaggedDate
import DeviceBinding.DatePreparation

/-! # BBS role including both kinds of rejection

A missing announcement aborts before any read. A missing response with
a present announcement suppresses the packet and leaves both cells
visible. These correspondences apply even on an occupied initial table. -/
namespace DeviceBinding.BbsDate.Config.Single
open AcceptedTranscript AcceptedTranscript.G2 Star Socket Credential BbsVectorPrivacy
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {N L U : ℕ} {Msg : Type} {C : Config L N Msg} (p : C.Single U)
    (w : Witness BLSScalar BlsG1 U N)
local notation "Tape" => AttemptTape BLSScalar U N
local notation "Core" => FieldWord × BbsReturn U N

open Classical in
noncomputable def taggedCore : Tagged.Role Tape Core Addresses FieldWord where
  tape := $ᵗ Tape
  ask u := if nz : u.1.1 ≠ 0 ∧ u.1.2 ≠ 0 then
    some (p.scalarKey (first p.stmt w (⟨u.1.1,nz.1⟩,⟨u.1.2,nz.2⟩) u.2))
    else none
  answer u b := (b,rawAttemptAtTape p.stmt w (scalarAnswer b) u)
  cell z := z.2.1.map (fun a => (p.scalarKey a,z.1))

def taggedDate :=
  TaggedDate.role C.date C.pg p.ds p.cyclic (p.op w) (fun b => ((1 : Fin 2),b))

def taggedJoin (z : Core) (d : RangeReturn) : Output L N Msg :=
  z.2.1.bind (fun a => z.2.2.map (fun r => p.pack a r z.1 d))

theorem tagged_readback : (p.taggedCore w).Readback := by
  classical
  intro u b
  simp only [taggedCore,rawAttemptAtTape]
  split <;> rfl

theorem tagged_apart : (p.taggedCore w).Apart (p.taggedDate w) := by
  classical
  intro u t h j hc hd
  simp only [taggedCore] at hc
  split at hc
  · rw [← Option.some.inj hc,← Option.some.inj hd]
    exact p.different w t _
  · contradiction

/-- Literal program equality for every table. The schedule does not
inspect response validity before issuing the DATE query. -/
theorem tagged_run (σ : Table) :
    p.run w σ = Tagged.play σ p.taggedJoin (p.taggedCore w) (p.taggedDate w) := by
  classical
  refine bind_congr fun u => bind_congr fun t => ?_
  simp only [play,Tagged.attempt,taggedCore,taggedDate,TaggedDate.role,rawAttemptAtTape]
  split
  · refine bind_congr fun x => bind_congr fun y => ?_
    simp only [taggedJoin,Option.bind_some]
    split <;> rfl
  · rfl

noncomputable def taggedSim (t : IssuerSample BlsG1) : ProbComp Core := do
  let b ← $ᵗ FieldWord
  let s ← rawSampleSim p.stmt t (scalarAnswer b)
  pure (b,s)

theorem tagged_local (x : BLSScalar) (ok : Related p.stmt x w)
    (t : IssuerSample BlsG1) (ht : t.Valid x) :
    (p.taggedCore w).fresh =ᵈ p.taggedSim t := by
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun b => ?_
  have h := rawAttemptAt_sim p.stmt w t.U x (scalarAnswer b) ok p.allCyclic
  rw [← rawSampleSim_same_base p.stmt t x _ ht] at h
  have E := ((rawAttemptAt_eager_eq p.stmt w (scalarAnswer b)).symm.trans h).bind_left
    (fun s => pure (b,s))
  rw [bind_map_left] at E
  exact E

theorem tagged_prior (t : IssuerSample BlsG1) (σ : Table) :
    p.withPrior t σ =
      Tagged.simulate σ p.taggedJoin (p.taggedCore w).cell (p.taggedDate w).cell
        (p.taggedSim t) (PSDate.Privacy.dateSimulator C.date C.pg p.ds p.cyclic) := by
  simp only [withPrior,Tagged.simulate,taggedSim,bind_assoc,pure_bind]
  refine bind_congr fun b => bind_congr fun s => bind_congr fun d => ?_
  cases h : s.1 <;> simp only [Tagged.assemble,taggedCore,taggedDate,TaggedDate.role,
    guarded,finish,rangeKey,taggedJoin,h,Option.map_none,Option.map_some,Option.bind_some]

theorem tagged_clear (x : BLSScalar) (ok : p.Admitted w x)
    (t : IssuerSample BlsG1) (ht : t.Valid x) (σ : Table)
    (clear : p.Clear σ (p.stmt.commitments C.date.position)) :
    p.run w σ =ᵈ p.withPrior t σ := by
  rw [p.tagged_run w σ,p.tagged_prior w t σ]
  refine Tagged.local_simulation _ _ _ _ (p.tagged_readback w)
    (TaggedDate.readback C.date C.pg p.ds p.cyclic (p.op w) (fun b => ((1 : Fin 2),b))) (p.tagged_apart w) ?_ ?_ _ _
    (p.tagged_local w x ok.related t ht)
    (TaggedDate.simulation C.date C.pg p.ds p.cyclic (p.op w) (fun b => ((1 : Fin 2),b)) (p.dateRelated w x ok))
  · intro u h hh
    simp only [taggedCore] at hh
    split at hh
    · rw [← Option.some.inj hh]
      exact clear _ (p.scalarNames _)
    · contradiction
  · intro u h hh
    rw [← Option.some.inj hh]
    exact clear _ (p.dateNames w u)

end DeviceBinding.BbsDate.Config.Single
