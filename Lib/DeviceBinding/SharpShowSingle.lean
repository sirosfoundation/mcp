-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpShowCover
import Socket.Credential.ExposureRounds

/-! A timeout keeps the previous state. Its probability is charged separately
from every genuine wallet refusal. Both table restrictions survive release. -/

namespace DeviceBinding.SharpVec.WithPm.Exposure
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open Show SignatureRetry
open DeviceBinding.DatePm
variable {L N D k : ℕ} (p : Config L N D) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    [DecidableEq (Address L N D)]
abbrev Tbl (L N D : ℕ) := Cache (Hash L N D) FieldWord
abbrev Reading (L N D k : ℕ) :=
  Socket.Credential.Exposure.Result (Hash L N D) FieldWord (Out L N D k)

def project (y : Full L N D k) : Reading L N D k :=
  ((y.2.2.1,cache y.1),y.2.2.2,cache y.1)

def ended (t : Tbl L N D) : Option (Full L N D k) → Reading L N D k
  | none => ((none,t),none,t)
  | some y => project y

variable (x : BLSScalar) (w : Honest.Credential L) (i : PluginNonce) (t : Tbl L N D)
local notation "T" => (fun j => t (Sum.inr j))
local notation "U" => (fun j => t (Sum.inl j))
local notation "prior" => book t
local notation "R" => observed p i hash pm cyclic w T U x

noncomputable def actual : ProbComp (Reading L N D k) := project <$> R

noncomputable def simulate (seen : Fin D → BLSScalar) (ny : BlsG1) (cap : ℕ) :
    ProbComp (Reading L N D k) :=
  ended t <$> cappedDeviceSignature (tryOnce p i hash pm cyclic T U prior prior seen ny) cap

noncomputable def loss (cap n : ℕ) : ℝ≥0∞ :=
  (1 - ((((n + 1 : ℕ) : ℝ≥0∞)^3)⁻¹ * (((n+1 : ℕ) : ℝ≥0∞))⁻¹)) ^ cap

theorem single (ok : Valid p pm w x) (cap n : ℕ) (size : CacheSize t n) :
    Session.tv (actual p hash pm cyclic x w i t)
      (simulate p hash pm cyclic i t (Privacy.revealed p w) (nym p pm w) cap) ≤ loss cap n := by
  let : MeasurableSpace (Reading L N D k) := ⊤
  have cmp := (prior_cost p i hash pm cyclic w T U x prior prior ok
    (fun j v h => saved t (Sum.inr j) v h) (fun j v h => saved t (Sum.inl j) v h)).2.2 cap
  have E : actual p hash pm cyclic x w i t = ended t <$> (some <$> R) := by
    rw [Functor.map_map]; rfl
  rw [E]
  refine (measureETVDist_comm _ _).trans_le
    ((Independent.distance_map (ended t) _ _).trans (cmp.2.le.trans ?_))
  unfold loss payment DeviceBinding.SharpDate.Privacy.Alphabet.price Screen.price
  have le : (((book t).card+1 : ℕ) : ℝ≥0∞) ≤ ((n+1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.succ_le_succ (card t n size)
  exact pow_le_pow_left' (tsub_le_tsub_left
    (mul_le_mul' (ENNReal.inv_le_inv.mpr (pow_le_pow_left' le _))
      (ENNReal.inv_le_inv.mpr le)) _) _

end DeviceBinding.SharpVec.WithPm.Exposure
