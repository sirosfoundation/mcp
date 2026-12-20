-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpBridgeView

/-! Transport on the unconditioned original, at the same registration
draw and prelude. The original law includes failures and every old
reply. No sampling or extra nonce is introduced by this transport. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest.Online Privacy.Sampled Socket.Credential.Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {H Raw I X : Type} [DecidableEq Address]
variable (draw : ProbComp I) (reg : I → Registration Raw)
    (read : Parameters → ProbComp (H × Honest.Table))
    (r : Profile.Rules) (i : Inputs Raw)
    (exp : ProbComp X) (original : X → Original H Raw)

local notation "Trial" => Profile.AfterKey.runs draw reg read r i
local notation "Real" => Profile.AfterKey.realView draw reg read r i

variable (law : strip <$> Profile.AfterKey.runs draw reg read r i =ᵈ original <$> exp)
include law

theorem transport_view :
    (fun x => observe r (original x)) <$> exp =ᵈ Real := by
  have E := law.symm.map (observe r)
  rw [Functor.map_map,Functor.map_map] at E
  exact E

theorem transport_tv {Y : Type}
    (post : (H × Honest.Table) × Registration Raw × Profile.Visible → Y)
    (sim : ProbComp Y) :
    tv ((fun x => post (observe r (original x))) <$> exp) sim = tv (post <$> Real) sim := by
  let : MeasurableSpace Y := ⊤
  have E := (transport_view draw reg read r i exp original law).map post
  rw [Functor.map_map] at E
  exact measureETVDist_congr E EvalDistEq.rfl

theorem transport_accepts :
    Pr{let x ← exp}[accepts r i (original x)] =
      Pr{let z ← Trial}[Profile.Prefix.accepts r i z] := by
  have E := law.symm.prEvent_eq (accepts r i)
  rw [prEvent_map,prEvent_map] at E
  exact E

theorem transport_contact :
    Pr{let x ← exp}[contact r (original x)] =
      Pr{let z ← Trial}[Profile.Prefix.contact r i z] := by
  have E := law.symm.prEvent_eq (contact r)
  rw [prEvent_map,prEvent_map] at E
  exact E.trans (prEvent_congr _ _ _ (contact_strip r i))

end DeviceBinding.SharpDate.Bridge
