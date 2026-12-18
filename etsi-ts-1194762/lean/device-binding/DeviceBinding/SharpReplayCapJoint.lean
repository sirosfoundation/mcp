-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayCapCost
import DeviceBinding.SharpReplayPad

/-! Conditional on the fixed eligible wallet input and public prior, the
four-run counter can be sampled from separate independent words. The
original packet still uses every actual prior reply. -/

namespace DeviceBinding.SharpDate.Replay.HonestRun
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec Rewinding
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

private theorem splitCost (old : Fin 3 → Option FieldWord) (loc : Fin 3 → Fin 9)
    (inj : Function.Injective loc) :
    (fun c : Row => (Pad.visible old (c ∘ loc),capCost old (c ∘ loc))) <$> ($ᵗ Row) =ᵈ
      (do let c ← $ᵗ Row
          let extra ← $ᵗ Words
          pure (Pad.visible old (c ∘ loc),capCost old extra)) := by
  have split := Pad.split old loc inj
  have first : (fun c : Row => Pad.visible old (c ∘ loc)) <$> ($ᵗ Row) =ᵈ
      (Pad.visible old <$> ($ᵗ Words)) := by
    have h := split.map Prod.fst
    simp only [Functor.map_map,Function.comp_def,map_bind,map_pure] at h
    refine h.trans ?_
    rw [map_eq_bind_pure_comp]
    exact EvalDistEq.bind_right _ fun a => OracleComp.EvalDistEq.bind_const _ _
  let pay (v : Words) : ProbComp (Words × ℕ) := do
    let extra ← $ᵗ Words
    pure (v,capCost old extra)
  have last := first.symm.bind_left pay
  simp only [pay,bind_map_left] at last
  refine EvalDistEq.trans ?_ last
  have both := split.map (fun v => (v.1,if v.2 then 4 else 1))
  simpa only [Functor.map_map,Function.comp_def,map_bind,map_pure,decide_eq_true_iff,
    Pad.accept,capCost] using both

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) (r : Honest.Draw d) [DecidableEq Address] (prior : Honest.Table)
local notation "A" => respond p d n hash cyclic w r
local notation "P" => threeCalls p d n hash cyclic w r
local notation "V" => setting p d n hash
local notation "Q" => Honest.queries p d n hash cyclic w r
local notation "B" => simulateQ (cacheFirst prior) (augmented p d n hash P)
local notation "tab" => fixedTape.eagerTable (posRun V B 6)

local notation "T" => trial p d n hash prior P 3
local notation "U" => cappedTrial p d n hash prior P 3 3
local notation "old" => prior ∘ Q

theorem cap_joint (x : BLSScalar) (ready : Eligible p d w r.t r.rho x) :
    (fun z => (z.1.1,z.2)) <$> U =ᵈ (do
      let o ← original p d n hash prior P
      let extra ← $ᵗ Words
      pure (o,capCost (old) extra)) := by
  let charge (o : Decor) : ProbComp (Decor × ℕ) := do
    let extra ← $ᵗ Words
    pure (o,capCost (old) extra)
  have origin := original_law p d n hash prior P 3 (three_budget p d n hash cyclic w r)
  refine ((prior_clipped p d n hash cyclic w r prior x ready).map
    (fun z => (z.1.1,z.2))).trans ?_
  refine EvalDistEq.trans ?_ (origin.bind_left charge)
  rw [Functor.map_map,bind_map_left]
  by_cases fresh : ∀ i, prior (Q i) = none
  · rw [Honest.trial_fresh p d n hash cyclic w r prior fresh,map_eq_bind_pure_comp]
    refine OracleComp.EvalDistEq.bind_congr_of_support _ (fun z hz => ?_)
    have cost := four p d n hash cyclic w r x ready hz
    simp only [Function.comp_apply,cost,capCost_fresh (old) fresh]
    exact (OracleComp.EvalDistEq.bind_const _ _).symm
  obtain ⟨j,hj⟩ := not_forall.mp fresh
  let hits := Finset.univ.filter (fun i => prior (Q i) ≠ none)
  have ne : hits.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let pivot := hits.min' ne
  have hit := (Finset.mem_filter.mp (hits.min'_mem ne)).2
  have before (i : Fin 3) (lt : i < pivot) : prior (Q i) = none := by
    by_contra h
    exact (not_le_of_gt lt) (hits.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  have law := occupied_law p d n hash cyclic w r prior x ready pivot hit before
  refine (law.map _).trans ?_
  refine EvalDistEq.trans ?_ (law.symm.bind_left (fun z => charge z.1.1))
  simp only [map_bind,bind_assoc,pure_bind,map_pure]
  refine OracleComp.EvalDistEq.bind_congr_of_support _ (fun F hF => ?_)
  obtain ⟨loc,inj,rows⟩ := cap_rows p d n hash cyclic w r prior x ready hF pivot
  have saved (c : Row) := (rows c).1
  have price (c : Row) := (rows c).2
  simp only [saved,price,charge]
  have joined := (splitCost (old) loc inj).map (fun z => ((A z.1,z.1),z.2))
  rw [Functor.map_map,map_eq_bind_pure_comp,map_bind] at joined
  simp only [map_bind,map_pure] at joined
  exact joined

end DeviceBinding.SharpDate.Replay.HonestRun
