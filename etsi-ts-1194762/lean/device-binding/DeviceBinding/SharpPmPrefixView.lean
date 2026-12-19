-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPmReport
import Socket.Credential.FamilyPaidView

/-! Forget the earlier score, retaining the entire prefix and table. -/
namespace DeviceBinding.SharpVec.WithPm.Show
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {L N D k : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)

open Honest OracleComp OracleSpec ENNReal
variable (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Honest.Credential L) (r : Draw p) (mask : Pseudonym.Openings BLSScalar k)

open DatePm
variable [DecidableEq (Address L N D)] (σ : Honest.Table L N D) (τ : Last.Table)
local notation "G" => p.bases.pg
local notation "F" => (prepared p n hash w r)
local notation "S" => (statement p n hash pm w r)
local notation "M" => (openings p pm w r)
local notation "Y" => Privacy.Observation L N D
local notation "Z" => Record L N D k

local notation "ny" => (nym p pm w)
local notation "E" => (display p n hash pm cyclic w σ τ)
variable (x : BLSScalar)

open Socket.Credential
open SharpDate.Privacy.Alphabet (price)
variable (before after : Finset FieldWord)
local notation "seen" => (Privacy.revealed p w)
local notation "old" => (Privacy.withFront p n hash cyclic w σ)

noncomputable def prefixTry (values : Fin D → BLSScalar) : ProbComp (Option Y) :=
  Option.map Prod.fst <$> Privacy.attempt p n hash cyclic σ before values

theorem prefix_exact (ok : Valid p pm w x) (cover : Privacy.Covers σ before) :
    Screen.Paid old (prefixTry p n hash cyclic σ before seen) (price before) := by
  have H := Screen.map (Privacy.observed p n hash cyclic w x σ)
    (Privacy.attempt p n hash cyclic σ before seen) (price before) Prod.fst
    (Privacy.attempt_exact p n hash cyclic σ before w x ok.original cover)
  rw [Privacy.observed,Functor.map_map] at H
  change Screen.Paid (id <$> old) _ _ at H
  rw [id_map] at H
  exact H

end DeviceBinding.SharpVec.WithPm.Show
