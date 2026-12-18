-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayCapJoint

/-! The four-run counter determines the unbounded count given the three
prior entries. The original packet, including every raw reply, has the
same joint law with the reconstructed count. Arbitrary operational caps
clip this count even when the budget does not allow every sibling. -/

namespace DeviceBinding.SharpDate.Replay.HonestRun
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec Rewinding
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

/-- Four calls if all fresh, otherwise the first occupied role exhausts
its whole pool after a single alternate at each preceding role. -/
def longCount (old : Fin 3 → Option FieldWord) : ℕ :=
  if h : (Pad.occupied old).Nonempty then
    Fintype.card FieldWord + ((Pad.occupied old).min' h).val
  else 4

def fullCost (old : Fin 3 → Option FieldWord) (extra : Words) : ℕ :=
  if capCost old extra = 1 then 1 else longCount old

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
local notation "old" => prior ∘ Q

theorem long_or_one (x : BLSScalar) (ready : Eligible p d w r.t r.rho x)
    {z} (hz : z ∈ support T) : z.2 = 1 ∨ z.2 = longCount (old) := by
  have above (i : Fin 3) : i ∈ Pad.occupied (old) ↔ prior (Q i) ≠ none := by
    simp only [Pad.occupied,Finset.mem_filter,Finset.mem_univ,true_and,
      Function.comp_apply,Option.isSome_iff_ne_none]
  unfold longCount
  split
  next h =>
    let j := (Pad.occupied (old)).min' h
    have hit := (above j).mp (Finset.min'_mem _ h)
    have before (i : Fin 3) (lt : i < j) : prior (Q i) = none := by
      by_contra hi
      exact (not_le_of_gt lt) (Finset.min'_le _ i ((above i).mpr hi))
    apply (occupied_support p d n hash cyclic w r prior x ready j hit before z.2).mp
    rw [support_map]
    exact ⟨z,hz,rfl⟩
  next h =>
    have fresh (i : Fin 3) : prior (Q i) = none := by
      by_contra hi
      exact h ⟨i,(above i).mpr hi⟩
    rw [Honest.trial_fresh p d n hash cyclic w r prior fresh] at hz
    exact Or.inr (four p d n hash cyclic w r x ready hz)

theorem full_joint (x : BLSScalar) (ready : Eligible p d w r.t r.rho x) :
    (fun z => (z.1.1,z.2)) <$> T =ᵈ (do
      let o ← original p d n hash prior P
      let extra ← $ᵗ Words
      pure (o,fullCost (old) extra)) := by
  let expand (a : Decor × ℕ) := (a.1,if a.2 = 1 then 1 else longCount (old))
  have law := (cap_joint p d n hash cyclic w r prior x ready).map expand
  simp only [Functor.map_map,map_bind,map_pure] at law
  refine EvalDistEq.trans ?_ law
  refine EvalDistEq.trans ?_ ((prior_clipped p d n hash cyclic w r prior x ready).symm.map _)
  rw [Functor.map_map]
  refine EvalDistEq.of_forall_prEvent_eq (fun e => ?_)
  rw [prEvent_map,prEvent_map]
  refine prEvent_congr_of_support _ _ _ (fun z hz => ?_)
  have cost : z.2 = if min z.2 4 = 1 then 1 else longCount (old) := by
    rcases long_or_one p d n hash cyclic w r prior x ready hz with h | h
    · rw [h]; rfl
    · split
      · omega
      · exact h
  exact iff_of_eq (congrArg e (Prod.ext rfl cost))

theorem joint_at (x : BLSScalar) (ready : Eligible p d w r.t r.rho x) (t : ℕ) :
    (fun z => (z.1.1,z.2)) <$> cappedTrial p d n hash prior P 3 t =ᵈ (do
      let o ← original p d n hash prior P
      let extra ← $ᵗ Words
      pure (o,min (fullCost (old) extra) (t+1))) := by
  have law := (full_joint p d n hash cyclic w r prior x ready).map
    (fun a => (a.1,min a.2 (t+1)))
  simp only [map_bind,map_pure] at law
  refine ((capped_law p d n hash prior P 3 t).map (fun z => (z.1.1,z.2))).trans ?_
  refine EvalDistEq.trans ?_ law
  rw [Functor.map_map,Functor.map_map]
  have same (z : Saved × ℕ) :
      let y := FirstAccepting.RunLimit.keepOriginal (t+1) z
      (y.1.1,y.2) = (z.1.1,min z.2 (t+1)) := by
    unfold FirstAccepting.RunLimit.keepOriginal
    split
    next over => rw [min_eq_right over.le]
    next short => rw [min_eq_left (le_of_not_gt short)]
  rw [funext same]

end DeviceBinding.SharpDate.Replay.HonestRun
