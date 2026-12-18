-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpBridgeOriginal
import DeviceBinding.SharpBridgeComparison

/-! Privacy on the unfiltered original of the actual registered strategies.
Both presentations use the same public rules and lookup list. The
fallback packets can differ. The projected observation uses the original
wallet cache and includes every earlier reply and all honest stops. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest.Online Privacy.Sampled Keyed ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {Raw : Type} (R : Registration Raw) (r : Profile.Rules) (i : Inputs Raw)
    (dummy : Packet) (path : Profile.Lookups.ListAt) [DecidableEq Address]

local notation "Regs" => (fun _ : Unit => R)
local notation "Draw" => (pure () : ProbComp Unit)
local notation "Read" => Profile.Lookups.read path
local notation "Exp" => Sample.Recorded.reference Draw Regs (strategy R r i dummy path)
local notation "Sim" => Profile.AfterKey.publicView Draw Regs Read r

noncomputable def view :=
  (fun z => observe r (inspect r z)) <$> Exp

local notation "L" => view R r i dummy path

variable (q : ℕ) (bound : ∀ p, (path p).length ≤ q)
    (left : Profile.admitted (fun _ : Unit => R) (Profile.Prefix.scope r (fun _ => none)) i)

include left

theorem view_law : L =ᵈ Profile.AfterKey.realView Draw Regs Read r i :=
  transport_view Draw Regs Read r i Exp (inspect r) (one_original R r i dummy path left)

include bound

theorem view_loss :
    tv L Sim = Pr{let z ← Exp}[contact r (inspect r z)] :=
  suppressed Draw Regs r path i Exp (inspect r) q bound left
    (one_original R r i dummy path left)

variable (j : Inputs Raw) (otherDummy : Packet)
    (right : Profile.admitted (fun _ : Unit => R) (Profile.Prefix.scope r (fun _ => none)) j)

local notation "Other" => Sample.Recorded.reference Draw Regs (strategy R r j otherDummy path)
local notation "Y" => view R r j otherDummy path
local notation "Lift" => Privacy.ReadList.embed
local notation "Capped" => Profile.Lookups.simulate Draw Regs r path (fun _ => none)

include right

theorem privacy (m : ℕ) (size : ∀ p, (path p).toFinset.card ≤ m) (k : ℕ) :
    (L =ᵈ Y) ∧ tv L Sim = Pr{let z ← Exp}[contact r (inspect r z)] ∧
    tv Y Sim = Pr{let z ← Other}[contact r (inspect r z)] ∧
    tv (Lift <$> L) (Capped ((m+1)^3*k)) ≤ ((2 : ℝ≥0∞)^k)⁻¹ ∧
    tv (Lift <$> Y) (Capped ((m+1)^3*k)) ≤ ((2 : ℝ≥0∞)^k)⁻¹ :=
  comparison Draw Regs r path i Exp (inspect r) q bound left
    (one_original R r i dummy path left) j Other (inspect r) right
    (one_original R r j otherDummy path right) m size k

end DeviceBinding.SharpDate.Bridge
