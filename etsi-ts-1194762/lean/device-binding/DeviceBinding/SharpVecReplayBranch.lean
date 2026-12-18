-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecReplayCount

/-! Conditional on a positional table and an eligible wallet tape, the
three checks determine which branch the operational cutoff takes. On
fresh addresses the retained words govern the sibling-return indicator. -/

namespace DeviceBinding.SharpVec.Replay.HonestRun
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec Rewinding
open SharpDate.Replay.HonestRun (row_analysis eligible returnBit returnBit_rate)
open Socket.FirstAccepting.RunLimit (keepOriginal)
open SharpDate.Bridge (bitAt)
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


local notation "cmp" => fun (i : Fin 3) => PairSlot.compat (slots i)
local notation "old" => prior ∘ Q

abbrev Picks (L N D : ℕ) := Option (Fin 3 → FieldWord × Run L N D) × ℕ
abbrev Marked (L N D : ℕ) := Decor L N D × ℕ × Bool

def clipped (y : Raw L N D × ℕ) : Marked L N D :=
  let z := keepOriginal 4 (keep y.1,y.2)
  (z.1.1,z.2,z.1.2.isSome)

variable (F : Row → Run L N D) (c : Row)

noncomputable def attempts : ProbComp (Picks L N D) :=
  (simulateQ (coins (S := ℕ) + counted F)
    (untilFail (roundAt (idx) (ver) c (F c)))).run 1

noncomputable def pack (z : Picks L N D) : Raw L N D × ℕ :=
  let t := (z.1.map (fun rs => (c,F c,rs))).filter (FirstAccepting.keep (idx) (cmp))
  ((Trace.recover c (F c),t.map (algOut V)),z.2)

noncomputable def branch : ProbComp (Raw L N D × ℕ) :=
  if accRun V c (F c) then pack p n hash F c <$> attempts p n hash F c
  else pure ((Trace.recover c (F c),none),1)

local notation "run" => attempts p n hash F c
local notation "saved" => pack p n hash F c
local notation "step" => branch p n hash F c

omit [DecidableEq (Address L N D)] in
theorem picked (z : Picks L N D) :
    (keep (saved z).1).2.isSome = true ↔ eligible F (idx) (cmp) c z := by
  rcases z with ⟨_ | rs,t⟩
  · simp [pack,keep,eligible]
  · by_cases hk : FirstAccepting.keep (idx) (cmp) (c,F c,rs) = true <;>
      simp [pack,keep,eligible,hk]

omit [DecidableEq (Address L N D)] in
private theorem bool_law (left right : ProbComp Bool)
    (yes : Pr{let b ← left}[b = true] = Pr{let b ← right}[b = true]) :
    left =ᵈ right := by
  classical
  have other (U : ProbComp Bool) :
      Pr{let b ← U}[b = false] = 1 - Pr{let b ← U}[b = true] := by
    rw [← prEvent_not_eq_one_sub]
    exact prEvent_congr _ _ _ (fun b => by cases b <;> simp)
  have both (t : Bool) : Pr{let b ← left}[b = t] = Pr{let b ← right}[b = t] := by
    cases t
    · rw [other,other,yes]
    · exact yes
  apply EvalDistEq.of_forall_prEvent_eq
  intro test
  rw [prEvent_eq_tsum_ite,prEvent_eq_tsum_ite]
  exact tsum_congr (fun t => by rw [both t])

omit [DecidableEq (Address L N D)] in
theorem fresh_branch (gate : accRun V c (F c) = true)
    (loc : Fin 3 → Fin 9)
    (positions : ∀ i, (F c).idx i = some (loc i))
    (good : ∀ i y, goodX F (idx) (ver) i c (loc i) y = true)
    (words : (F c).out.2 = c ∘ loc) :
    clipped <$> step =ᵈ (do
      let bit ← returnBit (F c).out.2
      pure ((F c).out,4,bit)) := by
  have card : 1 < Fintype.card FieldWord := by rw [Fintype.card_fin]; decide
  obtain ⟨cost,law,_⟩ := row_analysis F (idx) (ver) (cmp) scalarAnswer loc c
    card incompatible positions good
  have bit : (fun z => (keep (saved z).1).2.isSome) <$> run =ᵈ returnBit (F c).out.2 := by
    apply bool_law
    rw [prEvent_map,returnBit_rate,prEvent_congr _ _ _ (picked p n hash F c),words]
    exact law
  rw [branch,ite_eq_left gate,Functor.map_map]
  refine EvalDistEq.trans ?_ (bit.bind_left (fun b => pure ((F c).out,(4 : ℕ),b)))
  rw [bind_map_left,map_eq_bind_pure_comp]
  refine OracleComp.EvalDistEq.bind_congr_of_support _ (fun z hz => ?_)
  have eq : (saved z).2 = 4 := cost z hz
  simp only [Function.comp_apply,clipped,keepOriginal,eq,lt_self_iff_false,ite_false]
  exact EvalDistEq.rfl

theorem hit_branch (x : BLSScalar) (ready : Honest.Ready p w x)
    (go : Honest.keep p w r.t r.rho = true) (hF : F ∈ support tab)
    (hit : ¬ ∀ i, prior (Q i) = none) :
    clipped <$> step =ᵈ (pure ((F c).out,if accRun V c (F c) then 4 else 1,false) : ProbComp (Marked L N D)) := by
  rw [branch]
  split
  next ok =>
    obtain ⟨j,hj⟩ := not_forall.mp hit
    let hits := Finset.univ.filter (fun i => prior (Q i) ≠ none)
    have ne : hits.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
    let pivot := hits.min' ne
    have occ := (Finset.mem_filter.mp (hits.min'_mem ne)).2
    have before (i : Fin 3) (lt : i < pivot) : prior (Q i) = none := by
      by_contra h
      exact (not_le_of_gt lt) (hits.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    rw [Functor.map_map,map_eq_bind_pure_comp]
    refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_const run _)
    refine OracleComp.EvalDistEq.bind_congr_of_support _ (fun z hz => ?_)
    have long : (saved z).2 = Fintype.card FieldWord + pivot.val :=
      occupied_count p n hash cyclic w r prior x ready go pivot occ before hF c ok hz
    have big : 4 < Fintype.card FieldWord := by rw [Fintype.card_fin]; decide
    have over : 4 < (saved z).2 := by rw [long]; omega
    simp only [Function.comp_apply,clipped,keepOriginal,ite_eq_left over]
    exact EvalDistEq.rfl
  next _ =>
    rw [map_pure]
    exact EvalDistEq.rfl

end DeviceBinding.SharpVec.Replay.HonestRun
