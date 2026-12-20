-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecReplayBranch

/-! Conditional replay accounting on the actual three proposed addresses.
On prior hits the public report keeps the cached replies and emits no
siblings. On fresh inputs its return indicator uses the retained words. -/

namespace DeviceBinding.SharpVec.Replay.HonestRun
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec Rewinding
open SharpDate.Replay.HonestRun (row_analysis eligible returnBit returnBit_rate)
open Socket.FirstAccepting.RunLimit (keepOriginal)
open SharpDate.Bridge (bitAt wordsAt)
open SharpDate.Replay.HonestRun (fullCost capCost longCount)

open ENNReal
variable {L N D : ℕ}
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Honest.Credential L) (r : Honest.Draw p) [DecidableEq (Address L N D)] (prior : Honest.Table L N D)
local notation "A" => respond p n hash cyclic w r
local notation "P" => threeCalls p n hash cyclic w r
local notation "V" => setting p n hash
local notation "Q" => Honest.queries p n hash cyclic w r
local notation "B" => simulateQ (cacheFirst prior) (augmented p n hash P)
local notation "tab" => fixedTape.eagerTable (posRun V B 6)

local notation "idx" => fun (i : Fin 3) (z : Run L N D) => RunOut.idx z i
local notation "ver" => verRun (q := 6) V


local notation "old" => prior ∘ Q

def tallyOf (stored : Fin 3 → Option FieldWord) (o : Decor L N D) (ok : Bool) :
    ProbComp (Marked L N D) := do
  let bit ← bitAt (some 3) stored o.2
  pure (o,if ok then 4 else 1,bit)

theorem word_price (stored : Fin 3 → Option FieldWord) (extra : Words) :
    wordsAt (some 3) stored extra =
      if SharpDate.Replay.HonestRun.Pad.accept stored extra then 4 else 1 := by
  have large : 4 ≤ longCount stored := by
    have card : 4 ≤ Fintype.card FieldWord := by rw [Fintype.card_fin]; decide
    unfold longCount
    split <;> omega
  change min (fullCost stored extra) 4 = _
  rw [fullCost,capCost]
  split
  · rw [ite_eq_right (by decide : ¬ (4 : ℕ) = 1),min_eq_right large]
  · rfl

theorem branch_law (x : BLSScalar) (ready : Honest.Ready p w x)
    (go : Honest.keep p w r.t r.rho = true)
    {F : Row → Run L N D} (hF : F ∈ support tab) (c : Row) :
    clipped <$> branch p n hash F c =ᵈ tallyOf (old) (F c).out (accRun V c (F c)) := by
  by_cases fresh : ∀ i, prior (Q i) = none
  · obtain ⟨loc,_,checked⟩ := occupied_check p n hash cyclic w r prior x ready go hF
    obtain ⟨loc',_,rows⟩ := occupied_rows p n hash cyclic w r prior hF
    have same : loc' = loc := funext fun i => Option.some.inj
      (((rows 0).2 i).1.symm.trans (((checked 0).2 i).1))
    subst loc'
    have gate := (checked c).1.mpr (fun i => by rw [fresh i]; rfl)
    have agree : (F c).out.2 = c ∘ loc := by
      funext i
      rw [((rows c).2 i).2,fresh i]
      rfl
    have law := fresh_branch p n hash F c gate loc (fun i => ((checked c).2 i).1)
      (fun i y => (((checked c).2 i).2 y).mpr (by rw [fresh i]; rfl)) agree
    have yes : (∀ i, (old) i = none) ∧ 3 ≤ (some 3 : Option ℕ).getD 3 := ⟨fresh,le_rfl⟩
    simp only [tallyOf,bitAt,ite_eq_left yes,gate,ite_true]
    exact law
  · have no : ¬ ((∀ i, (old) i = none) ∧ 3 ≤ (some 3 : Option ℕ).getD 3) := fun h => fresh h.1
    simp only [tallyOf,bitAt,ite_eq_right no,pure_bind]
    exact hit_branch p n hash cyclic w r prior F c x ready go hF fresh

open SharpDate.Replay.HonestRun.Pad (visible accept)

def generated : ProbComp (Decor L N D) :=
  (fun a => (A (visible (old) a),visible (old) a)) <$> ($ᵗ Words)

theorem table_law (x : BLSScalar) (ready : Honest.Ready p w x)
    (go : Honest.keep p w r.t r.rho = true)
    {F : Row → Run L N D} (hF : F ∈ support tab) :
    clipped <$> ((simulateQ (coins (S := ℕ) + counted F)
      (Trace.algorithm V slots 6)).run 0) =ᵈ
      (generated p n hash cyclic w r prior >>= Bridge.tallyAt (old)) := by
  obtain ⟨loc,inj,checked⟩ := occupied_check p n hash cyclic w r prior x ready go hF
  obtain ⟨loc',_,rows⟩ := occupied_rows p n hash cyclic w r prior hF
  have same : loc' = loc := funext fun i => Option.some.inj
    (((rows 0).2 i).1.symm.trans (((checked 0).2 i).1))
  subst loc'
  let install (v : Words × Bool) := tallyOf (old) (A v.1,v.1) v.2
  have law := (SharpDate.Replay.HonestRun.Pad.split (old) loc inj).bind_left install
  rw [bind_map_left,bind_assoc] at law
  simp only [bind_assoc,pure_bind] at law
  rw [Trace.on_table V slots 6 F,map_bind]
  refine EvalDistEq.trans ?_ (law.trans ?_)
  · refine EvalDistEq.bind_right _ (fun c => ?_)
    have out : (F c).out = (A (visible (old) (c ∘ loc)),visible (old) (c ∘ loc)) := by
      have agree : (F c).out.2 = visible (old) (c ∘ loc) := funext fun i => ((rows c).2 i).2
      exact Prod.ext ((rows c).1.trans (congrArg A agree)) agree
    have ch : accRun V c (F c) = decide (accept (old) (c ∘ loc)) :=
      Bool.eq_iff_iff.mpr ((checked c).1.trans decide_eq_true_iff.symm)
    have here := branch_law p n hash cyclic w r prior x ready go hF c
    rw [ch,out] at here
    exact here
  · simp only [generated,bind_map_left,install,tallyOf,Bridge.tallyAt,word_price,decide_eq_true_iff]
    exact EvalDistEq.rfl

end DeviceBinding.SharpVec.Replay.HonestRun
