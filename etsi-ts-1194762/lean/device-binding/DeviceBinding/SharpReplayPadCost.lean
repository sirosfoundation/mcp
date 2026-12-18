-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayPad
import DeviceBinding.SharpReplayOccupiedLaw
import DeviceBinding.SharpPrivacyHits

/-! Exact probability of the long branch of the uncapped replay
on a fixed eligible honest tape. All returns of that experiment are
included, without conditioning on positional acceptance or extraction. -/

namespace DeviceBinding.SharpDate.Replay.HonestRun.Pad
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec Rewinding ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem price_bound (old : Fin 3 → Option FieldWord) (hit : ∃ i, (old i).isSome) :
    price old ≤ 1 / Fintype.card FieldWord := by
  obtain ⟨i,hi⟩ := hit
  have pos : 1 ≤ (occupied old).card :=
    Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  rw [price,one_div,ENNReal.inv_le_inv]
  have base : (1 : ℝ≥0∞) ≤ Fintype.card FieldWord := by
    exact_mod_cast Fintype.card_pos (α := FieldWord)
  exact (pow_one _).symm.le.trans (pow_le_pow_right₀ base pos)

private theorem constant_mass {X Y : Type} (src : ProbComp X) (next : X → ProbComp Y)
    (test : Y → Prop) (a : ℝ≥0∞)
    (same : ∀ x ∈ support src, Pr{let z ← next x}[test z] = a) :
    Pr{let z ← src >>= next}[test z] = a := by
  rw [prEvent_bind_eq_tsum]
  calc
    _ = ∑' x, Pr{let y ← src}[y = x] * a := by
      refine tsum_congr fun x => ?_
      by_cases hx : x ∈ support src
      · rw [same x hx]
      · have zero : Pr{let y ← src}[y = x] = 0 :=
          (prEvent_eq_zero_iff _ _).mpr (fun y hy eq => hx (eq ▸ hy))
        rw [zero,zero_mul,zero_mul]
    _ = a := by rw [ENNReal.tsum_mul_right,tsum_prEvent_eq_one,one_mul]

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) (r : Honest.Draw d) [DecidableEq Address] (prior : Honest.Table)
    (x : BLSScalar) (ready : Eligible p d w r.t r.rho x)

local notation "P" => threeCalls p d n hash cyclic w r
local notation "Q" => Honest.queries p d n hash cyclic w r
local notation "V" => setting p d n hash
local notation "T" => trial p d n hash prior P 3
local notation "Old" => (fun i => prior (Q i))

include ready

theorem count_event (pivot : Fin 3) (hit : prior (Q pivot) ≠ none)
    (before : ∀ i, i < pivot → prior (Q i) = none)
    (event : ℕ → Prop) (long : event (Fintype.card FieldWord + pivot.val)) (short : ¬ event 1) :
    Pr{let z ← T}[event z.2] = price Old := by
  have law := (counter_law p d n hash cyclic w r prior x ready pivot hit before).prEvent_eq event
  rw [prEvent_map] at law
  refine law.trans ?_
  apply constant_mass
  intro F hF
  obtain ⟨loc,inj,checked⟩ := occupied_check p d n hash cyclic w r prior x ready hF
  rw [← map_eq_pure_bind,prEvent_map]
  refine Eq.trans ?_ (accepted Old loc inj)
  refine prEvent_congr _ _ _ (fun c => ?_)
  rw [← (checked c).1]
  by_cases ok : accRun V c (F c) = true
  · rw [ite_eq_left ok]
    exact iff_of_true long ok
  · rw [ite_eq_right ok]
    exact iff_of_false short ok

theorem large_count (pivot : Fin 3) (hit : prior (Q pivot) ≠ none)
    (before : ∀ i, i < pivot → prior (Q i) = none) :
    Pr{let z ← T}[z.2 = Fintype.card FieldWord + pivot.val] = price Old := by
  have size : 1 < Fintype.card FieldWord := by rw [Fintype.card_fin]; decide
  exact count_event p d n hash cyclic w r prior x ready pivot hit before
    (fun count => count = Fintype.card FieldWord + pivot.val) rfl (by omega)

theorem tail (hit : Privacy.Occupied prior Q) :
    Pr{let z ← T}[4 < z.2] = price Old ∧ price Old ≤ 1 / Fintype.card FieldWord := by
  refine ⟨?_,price_bound Old hit⟩
  obtain ⟨i,hi⟩ := hit
  let S := occupied Old
  have some : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let pivot := S.min' some
  have first : prior (Q pivot) ≠ none := Option.isSome_iff_ne_none.mp
    (Finset.mem_filter.mp (S.min'_mem some)).2
  have before : ∀ j, j < pivot → prior (Q j) = none := by
    intro j lt
    by_contra active
    exact (not_le_of_gt lt) (S.min'_le j (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,Option.isSome_iff_ne_none.mpr active⟩))
  have size : 4 < Fintype.card FieldWord := by rw [Fintype.card_fin]; decide
  exact count_event p d n hash cyclic w r prior x ready pivot first before
    (fun count => 4 < count) (by omega) (by decide)

end DeviceBinding.SharpDate.Replay.HonestRun.Pad
