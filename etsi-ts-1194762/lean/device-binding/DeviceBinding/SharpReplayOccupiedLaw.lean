-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayOccupiedCount
import DeviceBinding.SharpHonestOccupied

/-! Exact joint law on an eligible fixed tape with any prior containing
at least one of the three queried addresses. These are uncapped counts.
The output retains the original packet with the actual prior replies. -/

namespace DeviceBinding.SharpDate.Replay.HonestRun
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec Rewinding
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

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

variable (x : BLSScalar) (ready : Eligible p d w r.t r.rho x)
    (pivot : Fin 3) (hit : prior (Honest.queries p d n hash cyclic w r pivot) ≠ none)
    (before : ∀ i, i < pivot → prior (Honest.queries p d n hash cyclic w r i) = none)
include ready hit before

theorem occupied_law :
    T =ᵈ (do let F ← tab
             let c ← $ᵗ Row
             pure (((F c).out,none),
               if accRun V c (F c) then Fintype.card FieldWord + pivot.val else 1)) := by
  let erase (z : Saved × ℕ) : Saved × ℕ := ((z.1.1,none),z.2)
  have erased : T =ᵈ (erase <$> T) := by
    refine EvalDistEq.of_forall_prEvent_eq (fun e => ?_)
    rw [prEvent_map]
    refine prEvent_congr_of_support _ _ _ (fun z hz => ?_)
    have eq : erase z = z := Prod.ext (Prod.ext rfl
      (Honest.occupied_none p d n hash cyclic w r prior pivot hit hz).symm) rfl
    rw [eq]
  refine erased.trans ?_
  rw [trial,full,Trace.replay,Functor.map_map]
  refine (EvalDistEq.map (ResetPolicy.attempt_eagerTable fixedTape (posRun V B 6) _)
    _).trans ?_
  rw [map_bind]
  refine OracleComp.EvalDistEq.bind_congr_of_support _ (fun F hF => ?_)
  rw [Trace.on_table,map_bind]
  refine EvalDistEq.bind_right _ (fun c => ?_)
  split
  next ok =>
    rw [Functor.map_map,map_eq_bind_pure_comp]
    refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_const
      ((simulateQ (coins (S := ℕ) + counted F)
        (untilFail (roundAt (fun i z => z.idx i) (verRun V) c (F c)))).run 1) _)
    refine OracleComp.EvalDistEq.bind_congr_of_support _ (fun z hz => ?_)
    have cost := occupied_count p d n hash cyclic w r prior x ready pivot hit before hF c ok hz
    change (pure (((F c).out,none),z.2) : ProbComp (Saved × ℕ)) =ᵈ _
    rw [cost]
  next no =>
    rw [map_pure]
    exact EvalDistEq.rfl

theorem counter_law :
    (Prod.snd <$> T) =ᵈ (do
      let F ← tab
      let c ← $ᵗ Row
      pure (if accRun V c (F c) then Fintype.card FieldWord + pivot.val else 1)) := by
  simpa only [map_bind,map_pure] using
    (occupied_law p d n hash cyclic w r prior x ready pivot hit before).map Prod.snd

theorem occupied_support (k : ℕ) :
    k ∈ support (Prod.snd <$> T) ↔ k = 1 ∨ k = Fintype.card FieldWord + pivot.val := by
  rw [support_eq_of_evalDistEq (counter_law p d n hash cyclic w r prior x ready pivot hit before)]
  simp only [mem_support_bind_iff,support_uniformSample,Set.mem_univ,true_and,
    support_pure,Set.mem_singleton_iff]
  constructor
  · rintro ⟨_,_,_,rfl⟩
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  obtain ⟨F,hF⟩ := support_nonempty tab
  obtain ⟨loc,inj,checked⟩ := occupied_check p d n hash cyclic w r prior x ready hF
  rintro (h | h)
  · obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp hit
    obtain ⟨b,hb⟩ := exists_ne a
    let c : Row := fun _ => b
    have no : accRun V c (F c) ≠ true := by
      intro ok
      have impossible := (checked c).1.mp ok pivot
      rw [ha,Option.getD_some] at impossible
      exact hb impossible.symm
    exact ⟨F,hF,c,h.trans (ite_eq_right no).symm⟩
  · let c : Row := Function.extend loc (fun i => (prior (Q i)).getD 0) (fun _ => 0)
    have ok : accRun V c (F c) = true := by
      apply (checked c).1.mpr
      intro i
      unfold c
      rw [inj.extend_apply]
      cases prior (Q i) <;> rfl
    exact ⟨F,hF,c,h.trans (ite_eq_left ok).symm⟩

end DeviceBinding.SharpDate.Replay.HonestRun
