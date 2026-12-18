-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyCharge

/-! Exact distance to this public simulator for the real one-request
signing client. Count all issuer and wallet outcomes. No independence
from previous replies or bound on the table size is required. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session

open Honest (Trial Table Setup Admissible)

namespace Exact

variable {Raw : Type} (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Honest.Policy Raw) (m : Raw) (pk : BlsG1)
    (h v : BLSScalar) (nonce : ProbComp PluginNonce) (start : Table)
    [DecidableEq Address]

local notation "Event" => contact p d hash start
local notation "View" => view (Raw := Raw) p d hash x
local notation "Step" => attempt p d hash cyclic x policy m pk h nonce start
local notation "Sim" => (fun n => priorFull p d n hash cyclic start)
local notation "Real" => Honest.trial p d hash cyclic x policy m pk h nonce start

theorem at_draw (setup : Setup p x) (ok : Admissible p d policy m pk h v)
    (e : BLSScalar) :
    Charge Event (View <$> Step e) (onCoin nonce start Sim (x + e)) := by
  have E := refusal_iff p d x policy m pk h v setup ok e
  unfold attempt onCoin
  cases hs : Honest.issue p x policy m pk e with
  | none =>
    rw [ite_eq_left (E.mp hs),map_pure]
    refine ⟨(same _).trans_le zero_le,?_⟩
    rw [prEvent_eq_zero_iff]
    intro z hz
    rw [support_pure,Set.mem_singleton_iff] at hz
    subst z
    exact id
  | some a =>
    have ready := (Honest.ready_of_issue p d x policy m pk h v setup ok e hs).2
    have H : x + e ≠ 0 := fun u => Option.some_ne_none a (hs.symm.trans (E.mpr u))
    rw [ite_eq_right H,after_eq]
    exact Charge.bind nonce _ _ (fun n => wallet p d n hash cyclic _ x start ready)

theorem signed (setup : Setup p x) (ok : Admissible p d policy m pk h v) :
    Charge Event (View <$> Real) (publicAfter p d hash cyclic nonce start) := by
  rw [trial_eq,map_bind]
  have shift := PS.uniform_bind (Equiv.addLeft x) (onCoin nonce start Sim)
  refine Charge.right_law ?_ shift
  exact Charge.bind ($ᵗ BLSScalar) _ _ (fun e =>
    at_draw p d hash cyclic x policy m pk h v nonce start setup ok e)

theorem exact_trial (setup : Setup p x) (ok : Admissible p d policy m pk h v) :
    tv (View <$> Real) (publicAfter p d hash cyclic nonce start) =
      Pr{let z ← Real}[Event (View z)] := by
  rw [(signed p d hash cyclic x policy m pk h v nonce start setup ok).exact_tv,prEvent_map]

open Sampled
open Honest.Online (Registration)

def detected (s : Scope) (z : Published) : Prop :=
  contact z.params z.request s.hash z.initial z.outcome

variable (s : Scope) (R : Registration Raw) (i : Inputs Raw)

theorem at_key (k : BLSScalarˣ) (ok : good s R i (R.parameters k)) :
    Charge (detected s) (realAt s R i k) (simulateAt s R (R.parameters k).issuer) := by
  obtain ⟨v,hv⟩ := ok
  let p := R.parameters k
  have H := signed p (s.range p) s.hash R.cyclic k (R.policy p) (i.raw p)
    (i.point p) (i.holder p) v (s.nonce p) (s.prior p) (R.setup k) hv
  have E := H.post (publish s p) (detected s) (fun _ => Iff.rfl)
  rw [Functor.map_map] at E
  exact E

theorem one_show (ok : ∀ p, R.Installed p → good s R i p) :
    Charge (detected s) (real s R i) (simulated s R) := by
  rw [real_law,simulated_law]
  exact Charge.bind Honest.Online.keys _ _ (fun k => at_key s R i k (ok _ (R.installed k)))

/-- The probability uses the actual sampled client before the public
projection. The test only needs the outcome exposed by that projection. -/
theorem exact_sampled (ok : ∀ p, R.Installed p → good s R i p) :
    tv (real s R i) (simulated s R) =
      Pr{let z ← R.sampled (R.holderClient (plan s i))}[detected s (fromClient s R z)] := by
  rw [(one_show s R i ok).exact_tv,real,prEvent_map]

end Exact

end DeviceBinding.SharpDate.Privacy
