-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpBridgeOnePrice

/-! A repeated lookup of one distinct address leaves at most one
occupied role on the subsequent ordered three-role packet. This makes
the generic tail bound an equality even with arbitrary read multiplicity. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Honest.Online Privacy.Sampled Keyed OracleComp OracleSpec
open Replay.HonestRun MeasureTheory ENNReal

set_option Elab.async false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 130000
set_option maxRecDepth 4000

variable {Raw : Type}

private theorem single_average (hash : Digest) (P : ProbComp (Ordinary Raw))
    (thin : ∀ v ∈ support P, ∀ a b, (v.1.2 a).isSome → (v.1.2 b).isSome → a = b) :
    Session.average P (tailCharge hash) =
      Pr{let v ← P}[contactBit hash v] / Fintype.card FieldWord := by
  let : MeasurableSpace (Ordinary Raw) := ⊤
  rw [Session.average,div_eq_mul_inv,prEvent_eq_evalDist_of_discrete,
    mul_comm,← lintegral_indicator_const MeasurableSet.of_discrete]
  apply lintegral_congr_ae
  apply ae_evalDist_of_forall_mem_support
  exact fun v hv => one_charge hash v (thin v hv)

variable [DecidableEq Address] (R : Registration Raw) (r : Profile.Rules)
    (i : Inputs Raw) (dummy : Packet) (path : Profile.Lookups.ListAt)

local notation "Regs" => (fun _ : Unit => R)
local notation "Draw" => (pure () : ProbComp Unit)
local notation "V" => strategy R r i dummy path
local notation "View" => view R r i dummy path
local notation "Hit" => Sample.Recorded.hits Draw Regs V

variable (ok : Profile.admitted (fun _ : Unit => R) (Profile.Prefix.scope r (fun _ => none)) i)
    (size : ∀ p, R.Installed p → (path p).toFinset.card ≤ 1)
include ok size

theorem single_prior {v} (hv : v ∈ support View) :
    ∀ a b, (v.1.2 a).isSome → (v.1.2 b).isSome → a = b := by
  rw [support_eq_of_evalDistEq (view_law R r i dummy path ok),
      Profile.AfterKey.realView,support_map] at hv
  obtain ⟨z,hz,rfl⟩ := hv
  rw [Profile.AfterKey.runs,Profile.AfterKey.after,pure_bind,mem_support_bind_iff] at hz
  obtain ⟨k,_,ha⟩ := hz
  rw [mem_support_bind_iff] at ha
  obtain ⟨u,hu,rest⟩ := ha
  rw [support_map] at rest
  obtain ⟨_,_,rfl⟩ := rest
  have inputs := (Profile.Lookups.supported path (R.parameters k) hu).2.2
  intro a b ha hb
  exact Finset.card_le_one.mp (size _ (R.installed k))
    a (List.mem_toFinset.mpr ((inputs a).mp ha)) b (List.mem_toFinset.mpr ((inputs b).mp hb))

theorem one_tail :
    Session.average View (tailCharge r.hash) = Hit / Fintype.card FieldWord := by
  have h := (forget_count R r i dummy path).prEvent_eq (fun v => contactBit r.hash v = true)
  rw [prEvent_map] at h
  have E := h.symm.trans (counted_hit R r i dummy path ok)
  exact (single_average r.hash View (fun _ hv => single_prior R r i dummy path ok size hv)).trans
    (congrArg (fun m => m / (Fintype.card FieldWord : ℝ≥0∞)) E)

end DeviceBinding.SharpDate.Bridge
