-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBridgeExact

/-! A four-run threshold for this first-accepting procedure. The event is
joint acceptance and recovery of the frame of the original record.
No assertion concerns the minimum work of any other extractor. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


variable {Raw : Type} (R : Registration Raw) (r : Profile.Rules) (i : Inputs Raw)
    (dummy : Packet) (path : Profile.Lookups.ListAt)

variable [DecidableEq Address]
local notation "Regs" => (fun _ : Unit => R)
local notation "Draw" => (pure () : ProbComp Unit)
local notation "V" => strategy R r i dummy path
local notation "Read" => Profile.Lookups.read path
local notation "Runs" => Profile.AfterKey.runs Draw Regs Read r i
local notation "Exp" => Sample.Recorded.reference Draw Regs V
local notation "Init" => Profile.Prefix.scope r (fun _ => none)

local notation "Hit" => Sample.Recorded.hits Draw Regs V
variable (ok : Profile.admitted (fun _ : Unit => R) (Profile.Prefix.scope r (fun _ => none)) i)

local notation "Active" => Sample.Recorded.trials Draw Regs V 3 (some 3)
local notation "ReplayAll" => Sample.Setup.trial Draw Regs V 3 (some 3)

local notation "A" => (1 - Honest.fee)^3
local notation "E" => Replay.HonestRun.hitRate
local notation "D" => tv (view R r i dummy path) (Profile.AfterKey.publicView Draw Regs Read r)
local notation "Simple" => Sample.Setup.trial Draw Regs V 3
local notation "Whole" => Sample.Recorded.trials Draw Regs V 3
local notation "Fee" => (fun lim => Sample.Setup.charge Draw Regs (Sample.reporterAt V 3 lim))
variable (q : ℕ) (bound : ∀ p, (path p).length ≤ q)

local notation "Yes" => verified r (Raw := Raw)
local notation "Got" => returnedFrame r (Raw := Raw)

omit [DecidableEq Address] in
theorem small_charge (m : ℕ) (sm : 8 * m < 2^256 * blsOrder^3) :
    NonceContact.fee32 m < A := by
  have large : (2 : ℝ≥0∞) ≤ blsOrder :=
    by exact_mod_cast (show 2 ≤ blsOrder by decide)
  have lower : (2 : ℝ≥0∞)⁻¹ ≤ 1 - Honest.fee :=
    ENNReal.one_sub_inv_two.symm.le.trans (tsub_le_tsub_left (ENNReal.inv_le_inv.mpr large) _)
  refine lt_of_lt_of_le ?_ (ENNReal.pow_le_pow_left lower)
  have pos : 2^256 * (blsOrder : ℝ≥0∞)^3 ≠ 0 := by
    exact_mod_cast (show (2 : ℕ)^256 * blsOrder^3 ≠ 0 by decide)
  rw [NonceContact.fee32,← ENNReal.inv_pow,← one_div,
    ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl (by finiteness)),
    mul_comm,← mul_div_assoc,
    ENNReal.div_lt_iff (Or.inl pos) (Or.inl (by finiteness)),one_mul]
  norm_num
  exact_mod_cast sm

include ok bound
theorem threshold (m : ℕ) (size : ∀ p, (path p).toFinset.card ≤ m)
    (sm : 8 * m < 2^256 * blsOrder^3) (t : ℕ) :
    0 < Pr{let z ← Simple (some t)}[Yes z ∧ Got z] ↔ 3 ≤ t := by
  have upper := (installed R r i dummy path ok q m (some t) bound size).prior
  have pos : 0 < (A - D) * E :=
    ENNReal.mul_pos (tsub_pos_of_lt (lt_of_le_of_lt upper (small_charge m sm))).ne'
      Replay.HonestRun.hitRate_pos.ne'
  rw [(at_cap R r i dummy path ok q bound t).1]
  split
  · exact iff_of_true pos ‹_›
  · simp [*]

theorem exact_at (t : ℕ) :
    let gain := if 3 ≤ t then (A - D) * E else 0
    Pr{let z ← Simple (some t)}[Yes z] = A ∧
    Pr{let z ← Simple (some t)}[Yes z ∧ Got z] = gain ∧
    Pr{let z ← Simple (some t)}[Sample.FrameMiss z.1 V z.2] = A - gain ∧
    Fee (some t) = 0 := by
  have accept := acceptance R r i dummy path ok q bound (some t)
  obtain ⟨hit,fee⟩ := at_cap R r i dummy path ok q bound t
  refine ⟨accept,hit,?_,fee⟩
  have part := prEvent_eq_prEvent_and_add_prEvent_and_not (Simple (some t)) (Yes) (Got)
  rw [← hit,← accept,part,ENNReal.add_sub_cancel_left (prEvent_ne_top _)]
  rfl

end DeviceBinding.SharpDate.Bridge
