-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecReplayTally

/-! The precise sibling and complete-run laws on a fixed eligible draw.
An occupied address excludes siblings. Four executions on contact can
still occur when the padded positional words equal the previous answers. -/

namespace DeviceBinding.SharpVec.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
open SharpDate.Replay.HonestRun (Row atSlot hitRate rate returnBit returnBit_rate)
open SharpDate.Replay.HonestRun.Pad (visible accept price price_words)
open Replay.HonestRun (generated word_price)
open SharpDate.Bridge (bitAt wordsAt)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem bit_rate : Pr{let b ← ($ᵗ Replay.Words) >>= returnBit}[b = true] = hitRate := by
  let empty : Fin 3 → Option FieldWord := fun _ => none
  have inj : Function.Injective atSlot := fun _ _ h => Fin.ext (congrArg (fun y : Fin 9 => y.val) h)
  have projection : (fun c : Row => c ∘ atSlot) <$> ($ᵗ Row) =ᵈ ($ᵗ Replay.Words) := by
    have split := (SharpDate.Replay.HonestRun.Pad.split empty atSlot inj).map Prod.fst
    simp only [Functor.map_map,map_bind,map_pure] at split
    refine split.trans ?_
    have id : (($ᵗ Replay.Words) >>= pure) =ᵈ ($ᵗ Replay.Words) := by rw [bind_pure]
    refine EvalDistEq.trans ?_ id
    exact EvalDistEq.bind_right _ fun _ => OracleComp.EvalDistEq.bind_const _ _
  rw [← (projection.bind_left returnBit).prEvent_eq,bind_map_left,
    prEvent_bind_eq_sum_fintype,hitRate]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [SampleableType.prEvent_uniformSample_eq_singleton,returnBit_rate]
  rfl

variable {L N D : ℕ}

theorem bit_projection (stored : Fin 3 → Option FieldWord) (o : Replay.Decor L N D) :
    (fun z => z.2.2) <$> tallyAt stored o =ᵈ bitAt (some 3) stored o.2 := by
  simp only [tallyAt,map_bind,map_pure,bind_pure]
  exact OracleComp.EvalDistEq.bind_const _ _

theorem count_projection (stored : Fin 3 → Option FieldWord) (o : Replay.Decor L N D) :
    (fun z => z.2.1) <$> tallyAt stored o =ᵈ
      (wordsAt (some 3) stored <$> ($ᵗ Replay.Words)) := by
  rw [tallyAt,map_bind,map_eq_bind_pure_comp]
  refine EvalDistEq.bind_right _ fun extra => ?_
  rw [map_bind]
  simp only [map_pure]
  exact OracleComp.EvalDistEq.bind_const _ _

variable (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Honest.Credential L) (r : Honest.Draw p) [DecidableEq (Address L N D)]
    (prior : Honest.Table L N D) (x : BLSScalar)
    (ready : Honest.Ready p w x) (go : Honest.keep p w r.t r.rho = true)

local notation "Q" => Honest.queries p n hash cyclic w r
local notation "P" => Replay.threeCalls p n hash cyclic w r
local notation "U" => Replay.cappedTrial p n hash prior P 3 3
local notation "old" => prior ∘ Q

include ready go

theorem return_rate :
    Pr{let z ← U}[z.1.2.isSome = true] =
      if ∀ i, prior (Q i) = none then hitRate else 0 := by
  have projected := (marked_law p n hash cyclic w r prior x ready go).map (fun z => z.2.2)
  rw [Functor.map_map,map_bind] at projected
  have law := projected.trans (EvalDistEq.bind_right _ (fun o => bit_projection (old) o))
  by_cases fresh : ∀ i, prior (Q i) = none
  · have eq : ∀ a, visible (old) a = a := by
      intro a
      funext i
      simp only [visible,Function.comp_apply,fresh,Option.getD_none]
    have on : (∀ i, (old) i = none) ∧ 3 ≤ (some 3 : Option ℕ).getD 3 := ⟨fresh,le_rfl⟩
    simp only [generated,bind_map_left,bitAt,ite_eq_left on,eq] at law
    rw [ite_eq_left fresh,← bit_rate,← law.prEvent_eq,prEvent_map]
  · have off : ¬ ((∀ i, (old) i = none) ∧ 3 ≤ (some 3 : Option ℕ).getD 3) :=
      fun h => fresh h.1
    simp only [bitAt,ite_eq_right off] at law
    have none := law.trans (OracleComp.EvalDistEq.bind_const _ _)
    have h := none.prEvent_eq (· = true)
    simpa [fresh] using h

theorem count_law :
    Prod.snd <$> U =ᵈ (wordsAt (some 3) (old) <$> ($ᵗ Replay.Words)) := by
  have h := (eligible_tally p n hash cyclic w r prior x ready go).map (fun z => z.2.1)
  rw [Functor.map_map,map_bind] at h
  exact h.trans ((EvalDistEq.bind_right _ (fun o =>
    count_projection (old) o)).trans (OracleComp.EvalDistEq.bind_const _ _))

theorem count_rate : Pr{let z ← U}[z.2 = 4] = price (old) := by
  have h := (count_law p n hash cyclic w r prior x ready go).prEvent_eq (· = 4)
  simp only [prEvent_map,word_price,ite_eq_left_iff,OfNat.one_ne_ofNat,
    imp_false,not_not,price_words] at h
  exact h

theorem count_support {z} (hz : z ∈ support U) :
    (z.2 = 1 ∨ z.2 = 4) ∧
    (z.1.2.isSome = true → z.2 = 4 ∧ ∀ i, prior (Q i) = none) := by
  have inMarked : (z.1.1,z.2,z.1.2.isSome) ∈ support
      ((fun y => (y.1.1,y.2,y.1.2.isSome)) <$> U) := by
    rw [support_map]
    exact ⟨z,hz,rfl⟩
  rw [support_eq_of_evalDistEq (eligible_tally p n hash cyclic w r prior x ready go)] at inMarked
  simp only [mem_support_bind_iff,tallyAt,support_pure,Set.mem_singleton_iff,
    Prod.mk.injEq] at inMarked
  obtain ⟨o,_,extra,_,b,hb,_,hcount,hbit⟩ := inMarked
  rw [word_price] at hcount
  constructor
  · split at hcount
    · exact .inr hcount
    · exact .inl hcount
  intro hit
  have fresh : ∀ i, (old) i = none := by
    by_contra clash
    have off : ¬ ((∀ i, (old) i = none) ∧ 3 ≤ (some 3 : Option ℕ).getD 3) :=
      fun h => clash h.1
    rw [bitAt,ite_eq_right off,support_pure,Set.mem_singleton_iff] at hb
    exact Bool.false_ne_true (hb.symm.trans (hbit.symm.trans hit))
  exact ⟨hcount.trans (ite_eq_left (show accept (old) extra from
    fun i => by rw [fresh i]; rfl)),fresh⟩

end DeviceBinding.SharpVec.Bridge
