-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayOccupiedLaw
import DeviceBinding.SharpReplayPriorCap

/-! Four executions are allowed, including the original. The extra words
here are private positional checks. They do not overwrite any old reply. -/

namespace DeviceBinding.SharpDate.Replay.HonestRun
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec Rewinding
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def capCost (old : Fin 3 → Option FieldWord) (extra : Words) : ℕ :=
  if ∀ i, (old i).getD (extra i) = extra i then 4 else 1

theorem capCost_fresh (old : Fin 3 → Option FieldWord)
    (fresh : ∀ i, old i = none) (extra : Words) :
    capCost old extra = 4 := by
  simp [capCost,fresh]

theorem capCost_four (old : Fin 3 → Option FieldWord) (extra : Words) :
    capCost old extra = 4 ↔ ∀ i a, old i = some a → extra i = a := by
  unfold capCost
  split
  next ok =>
    refine iff_of_true rfl fun i a h => ?_
    have eq := ok i
    rw [h,Option.getD_some] at eq
    exact eq.symm
  next no =>
    refine iff_of_false (by decide) fun all => no ?_
    intro i
    cases h : old i with
    | none => rfl
    | some a => exact (all i a h).symm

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

/-- At each occupied role the stored reply appears in the original.
The separate centre check uses the positional word at the same role. -/
theorem cap_rows (x : BLSScalar) (ready : Eligible p d w r.t r.rho x)
    {F : Row → Run} (hF : F ∈ support tab) (pivot : Fin 3) :
    ∃ loc : Fin 3 → Fin 9, Function.Injective loc ∧ ∀ c : Row,
      let a := fun i => (prior (Q i)).getD (c (loc i))
      (F c).out = (A a,a) ∧ min
        (if accRun V c (F c) then Fintype.card FieldWord + pivot.val else 1) 4 =
          capCost (old) (c ∘ loc) := by
  obtain ⟨loc,inj,checked⟩ := occupied_check p d n hash cyclic w r prior x ready hF
  obtain ⟨loc',_,rows⟩ := occupied_rows p d n hash cyclic w r prior hF
  have same : loc' = loc := funext fun i => Option.some.inj
    (((rows 0).2 i).1.symm.trans (((checked 0).2 i).1))
  subst loc'
  refine ⟨loc,inj,fun c => ?_⟩
  let a := fun i => (prior (Q i)).getD (c (loc i))
  have eq : (F c).out.2 = a := funext fun i => ((rows c).2 i).2
  refine ⟨Prod.ext ((rows c).1.trans (congrArg A eq)) eq,?_⟩
  have card : 4 ≤ Fintype.card FieldWord := by rw [Fintype.card_fin]; decide
  simp only [capCost,Function.comp_apply]
  by_cases ok : accRun V c (F c) = true
  · rw [ite_eq_left ok,ite_eq_left ((checked c).1.mp ok),min_eq_right]
    exact card.trans (Nat.le_add_right _ _)
  · rw [ite_eq_right ok,ite_eq_right (mt (checked c).1.mpr ok)]
    rfl

end DeviceBinding.SharpDate.Replay.HonestRun
