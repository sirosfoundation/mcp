-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMergeOffEvent
import DeviceBinding.SharpMergeBlock
import DeviceBinding.SharpMergeClear
import DeviceBinding.SharpMergePublic

/-! Charge contact once on the true preparation. The empty-table simulation is used only with empty tables. Both cache components and the actual verifier decision are retained. -/

namespace DeviceBinding.SharpVec.WithPm.OnePass
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Show DeviceBinding.DatePm
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {L N D k : ℕ} (p : Config L N D) (i : PluginNonce) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Honest.Credential L) (r : Draw p)
variable [DecidableEq (Address L N D)] (t : Exposure.Tbl L N D)
local notation "T" => (fun j => t (Sum.inr j))
local notation "U" => (fun j => t (Sum.inl j))
open MeasureTheory
local notation "name" => nym p pm w
local notation "Y" => Privacy.revealed p w
local notation "F" => restore p i hash pm T U name
local notation "Z" => Show.Record L N D k
local notation "E" => (fun _ : Address L N D => (none : Option FieldWord))
local notation "V" => (fun _ : ByteArray => (none : Option FieldWord))

theorem recordBound (x : BLSScalar) (ok : Valid p pm w x) :
    Session.tv (display p i hash pm cyclic w T U)
      (F <$> simulator p i hash pm cyclic E V Y name) ≤
    Pr{let z ← draws p}[contact p i hash pm cyclic w z t] := by
  let : MeasurableSpace Z := ⊤
  have E₁ := displayLaw p i hash pm cyclic w T U
  have E₂ := ((fresh p i hash pm cyclic w x ok).trans
    (displayLaw p i hash pm cyclic w E V)).map F
  rw [Session.tv,measureETVDist_congr E₁ E₂,map_bind]
  refine offEvent _ _ _ _ fun d avoid => ?_
  obtain ⟨early,late⟩ := free p i hash pm cyclic w d t avoid
  exact blockLaw p i hash pm cyclic w d T U x ok early late

theorem single (x : BLSScalar) (ok : Valid p pm w x) (n : ℕ) (size : CacheSize t n) :
    Session.tv (Exposure.actual p hash pm cyclic x w i t)
      (simulate p i hash pm cyclic t Y name) ≤ (n : ℝ≥0∞) / blsOrder := by
  let : MeasurableSpace Z := ⊤
  let : MeasurableSpace (Exposure.Reading L N D k) := ⊤
  rw [measured p i hash pm cyclic w t x ok,simulate]
  exact (Independent.distance_map (emit p i hash pm name) _ _).trans
    ((recordBound p i hash pm cyclic w t x ok).trans
      (charge p i hash pm cyclic w t ok.count n size))

end DeviceBinding.SharpVec.WithPm.OnePass
