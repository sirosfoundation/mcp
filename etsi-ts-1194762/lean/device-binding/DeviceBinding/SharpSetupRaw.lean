-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpSetupRow

/-! No change in the recovery experiment. If every reachable holder
has an unambiguous admitted encoding, the identified raw record
costs no extra loss. The more general inequality isolates ambiguity
on the successful log, with no global injectivity assumption. -/

namespace DeviceBinding.SharpDate.Keyed
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

namespace Sample.Setup
open Honest.Online OracleComp OracleSpec ENNReal

variable {I Msg St N : Type} (draw : ProbComp I) (reg : I → Registration Msg)

def Uncertain (R : Registration Msg) (r : Trial Msg N) : Prop :=
  ¬ HolderEncoding (R.policy (R.parameters r.1.1)) r.1.2.1

def RawMiss (R : Registration Msg) (V : Strategy Msg St N) (r : Trial Msg N) : Prop :=
  let p := R.parameters r.1.1
  let n := V.nonce p r.1.2.2.1
  let d := V.request p
  let saved := r.1.2.2.2
  Replay.Accepted p d n V.hash r.1.1 saved.1 ∧
  ¬ UniqueRaw p d n V.hash r.1.1 (R.policy p) r.1.2.1 saved


variable (V : Strategy Msg St N) [DecidableEq Address] [SampleableType N]
    (q₂ : ℕ) (limit : Option ℕ)
local notation "T" => trial draw reg V q₂ limit
local notation "A" => reporterAt V q₂ limit
local notation "O" => reference draw reg V

variable [Fintype N] (q₁ s : ℕ)
    (h : ∀ i, Budgets (reg i) V q₁ q₂ s)
local notation "B" => allowance draw reg V q₂ limit q₁

include h

theorem raw_or_uncertain :
    Pr{let z ← T}[RawMiss z.1 V z.2] ≤
      B + Pr{let z ← T}[Uncertain z.1 z.2] := by
  refine le_trans (prEvent_mono_of_support _ _ _ ?_)
    ((prEvent_or_le _ _ _).trans (add_le_add (bad_event draw reg V q₂ limit q₁ s h) le_rfl))
  intro z hz miss
  apply or_iff_not_imp_right.mpr
  intro determined
  have hist := ledger draw reg V q₂ limit q₁ s h z hz
  exact ⟨miss.1,fun fr => miss.2
    ((raw_iff _ _ _ _ _ _ _ _ hist.1 (not_not.mp determined)).mpr fr)⟩

theorem raw_recovery
    (inj : ∀ i p, (reg i).Installed p →
      ∀ pk, RawAt.InjectiveAt ((reg i).policy p) pk) :
    Pr{let z ← T}[RawMiss z.1 V z.2] ≤ B := by
  have zero : Pr{let z ← T}[Uncertain z.1 z.2] = 0 := by
    refine (prEvent_eq_zero_iff _ _).mpr ?_
    intro z hz bad
    rw [trial,joint,mem_support_bind_iff] at hz
    obtain ⟨i,_,hz⟩ := hz
    rw [support_map] at hz
    obtain ⟨r,_,rfl⟩ := hz
    exact bad (fun a _ => inj i _ ((reg i).installed r.1.1) a.input.1)
  exact (raw_or_uncertain draw reg V q₂ limit q₁ s h).trans_eq (by rw [zero,add_zero])

end Sample.Setup
end DeviceBinding.SharpDate.Keyed
