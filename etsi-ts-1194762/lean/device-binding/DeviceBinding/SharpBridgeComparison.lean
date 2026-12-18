-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpBridgeTransport

/-! Privacy of two experiment projections with the same public rules
and prior lookup program. Each projection retains the entire original
law, including failures. No replay report or private execution counter
is given to either observer. The two simulators have different outputs
and different error statements. -/

namespace DeviceBinding.SharpDate.Bridge
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest.Online Privacy.Sampled Socket.Credential.Session ENNReal
open _root_.DeviceBinding.SharpDate.Profile
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {Raw I X Y : Type} [DecidableEq Address]
variable (draw : ProbComp I) (reg : I → Registration Raw)
    (r : Rules) (path : Lookups.ListAt) (i : Inputs Raw)
    (expX : ProbComp X) (fx : X → Original (List FieldWord) Raw)
    (q : ℕ) (bound : ∀ p, (path p).length ≤ q)
    (left : admitted reg (Prefix.scope r (fun _ => none)) i)
    (lawX : strip <$> AfterKey.runs draw reg (Lookups.read path) r i =ᵈ fx <$> expX)

local notation "Read" => Lookups.read path
local notation "L" => ((fun x => observe r (fx x)) <$> expX)
local notation "Sim" => AfterKey.publicView draw reg Read r
local notation "Lift" => Privacy.ReadList.embed
local notation "Capped" => Lookups.simulate draw reg r path (fun _ => none)

include bound left lawX

theorem suppressed : tv L Sim = Pr{let x ← expX}[contact r (fx x)] := by
  let : MeasurableSpace
      ((List FieldWord × Honest.Table) × Registration Raw × Profile.Visible) := ⊤
  have E := transport_view draw reg Read r i expX fx lawX
  rw [tv,measureETVDist_congr E EvalDistEq.rfl,
    transport_contact draw reg Read r i expX fx lawX]
  exact AfterKey.exact_loss draw reg Read (Lookups.tape q) (Lookups.prepare path)
    r i (Lookups.read_law path q bound) left

theorem bounded (m : ℕ) (size : ∀ p, (path p).toFinset.card ≤ m) (k : ℕ) :
    tv (Lift <$> L) (Capped ((m+1)^3*k)) ≤ ((2 : ℝ≥0∞)^k)⁻¹ := by
  have E := transport_tv draw reg Read r i expX fx lawX Lift (Capped ((m+1)^3*k))
  rw [Functor.map_map]
  exact E.trans_le (Lookups.bounded draw reg r i path q m bound size left k)

variable (j : Inputs Raw)
    (expY : ProbComp Y) (fy : Y → Original (List FieldWord) Raw)
    (right : admitted reg (Prefix.scope r (fun _ => none)) j)
    (lawY : strip <$> AfterKey.runs draw reg (Lookups.read path) r j =ᵈ fy <$> expY)

local notation "R" => ((fun y => observe r (fy y)) <$> expY)
include right lawY

theorem equal_views : L =ᵈ R :=
  (transport_view draw reg Read r i expX fx lawX).trans
    ((AfterKey.same draw reg Read (Lookups.tape q) (Lookups.prepare path) r i j
      (Lookups.read_law path q bound) left right).trans
        (transport_view draw reg Read r j expY fy lawY).symm)

theorem comparison (m : ℕ) (size : ∀ p, (path p).toFinset.card ≤ m) (k : ℕ) :
    (L =ᵈ R) ∧ tv L Sim = Pr{let x ← expX}[contact r (fx x)] ∧ tv R Sim = Pr{let y ← expY}[contact r (fy y)] ∧
    tv (Lift <$> L) (Capped ((m+1)^3*k)) ≤ ((2 : ℝ≥0∞)^k)⁻¹ ∧
    tv (Lift <$> R) (Capped ((m+1)^3*k)) ≤ ((2 : ℝ≥0∞)^k)⁻¹ :=
  ⟨equal_views draw reg r path i expX fx q bound left lawX j expY fy right lawY,
   suppressed draw reg r path i expX fx q bound left lawX,
   suppressed draw reg r path j expY fy q bound right lawY,
   bounded draw reg r path i expX fx q bound left lawX m size k,
   bounded draw reg r path j expY fy q bound right lawY m size k⟩

end DeviceBinding.SharpDate.Bridge
