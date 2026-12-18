-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPrefixHistory
import DeviceBinding.SharpPrivacyReadList
import DeviceBinding.SharpPrivacyIssued

/-! A bounded, public simulation with the same prior query program.
All replies stay visible in their original order. Deduplication is
only for the internal sampler's list of candidates. -/

namespace DeviceBinding.SharpDate.Profile
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


namespace Lookups

variable [DecidableEq Address]

variable {Raw I : Type} (draw : ProbComp I) (reg : I → Registration Raw)
    (r : Rules) (i j : Inputs Raw) (path : ListAt)
local notation "Init" => Prefix.scope r (fun _ => none)
local notation "Real" => AfterKey.realView draw reg (read path) r i
local notation "Sim" => AfterKey.publicView draw reg (read path) r
local notation "Runs" => AfterKey.runs draw reg (read path) r i
local notation "Prep" => prepare path

variable (index : Cover.Metadata)
local notation "K" => Privacy.ReadList.kernel index path
local notation "U" => Prefix.scope r

noncomputable def simulate (t : ℕ) :=
  AfterKey.after draw reg (read path) (fun R k prior =>
    Timeout.atIssuer (U prior) K t (R.parameters k) R.cyclic)

variable (q m : ℕ) (bound : ∀ p, (path p).length ≤ q)
include bound

theorem ordered (t : ℕ) :
    simulate draw reg r path index t =ᵈ (tape q >>= fun ws =>
      AfterKey.retain Prep ws <$> Sample.Setup.joint draw reg
        (fun R => Timeout.retained (AfterKey.scope r Prep ws) R K t)) := by
  refine (AfterKey.order draw reg (read path) (tape q) Prep (read_law path q bound) _).trans ?_
  apply EvalDistEq.bind_right
  intro ws
  apply EvalDistEq.map
  unfold Sample.Setup.joint
  apply EvalDistEq.bind_right
  intro u
  apply EvalDistEq.map
  apply EvalDistEq.bind_right
  intro k
  dsimp only
  rw [Privacy.ReadList.at_key r index path ws (reg u) k t]

variable (size : ∀ p, (path p).toFinset.card ≤ m)
    (ok : admitted reg (Prefix.scope r (fun _ => none)) i)
include size ok

theorem timeout (sound : Cover.Sound index) (t : ℕ) :
    tv (Privacy.ReadList.embed <$> Real) (simulate draw reg r path index t) ≤
      Supplied.timeoutFee m t := by
  let : MeasurableSpace (Privacy.ReadList.Output Raw) := ⊤
  have law := AfterKey.real_law draw reg (read path) (tape q) Prep r i (read_law path q bound) ok
  rw [tv,measureETVDist_congr (law.map Privacy.ReadList.embed)
    (ordered draw reg r path index q bound t),map_bind]
  refine (weighted (tape q) (tape q) _ _ (fun _ => Supplied.timeoutFee m t) ?_).trans ?_
  · intro ws _
    exact Privacy.ReadList.one_step draw reg r i index path ws m t sound
      (prepared_listed path ws) size ok
  · rw [same,zero_add]
    exact average_le _ _ (fun _ _ => le_rfl)

theorem bounded (k : ℕ) :
    tv (Privacy.ReadList.embed <$> Real)
      (simulate draw reg r path (fun _ => none) ((m+1)^3*k)) ≤ ((2 : ℝ≥0∞)^k)⁻¹ :=
  (timeout draw reg r i path _ q m bound size ok Cover.unclassified _).trans
    (Supplied.timeout_dyadic m k)

end Lookups

end DeviceBinding.SharpDate.Profile
