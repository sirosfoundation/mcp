-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPmPrefixView
import DeviceBinding.SharpPmSuffixView
import DeviceBinding.FamilyRetry

/-! A bounded public simulator for the whole report at a prior table.
The nonce and digest rules are the real ones. Only the two public
reply sets and the visible credential data are added as inputs.
No signature, issuer exponent or hidden openings enter the simulator. -/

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

open SignatureRetry MeasureTheory Session
local notation "R" => (observed p n hash pm cyclic w σ τ x)

noncomputable def tryOnce (values : Fin D → BLSScalar) (name : BlsG1) :
    ProbComp (Option (Full L N D k)) :=
  Option.map (visible p n hash pm name) <$>
    (prefixTry p n hash cyclic σ before values >>=
      Screen.forward (suffixTry p n pm τ after name))

noncomputable def payment : ℝ≥0∞ := price before * Screen.price after

local notation "Q" => (tryOnce p n hash pm cyclic σ τ before after seen ny)

theorem prior_law (ok : Valid p pm w x) (early : Privacy.Covers σ before)
    (last : Last.Covers τ after) :
    Screen.Paid R Q (payment before after) := by
  have E₁ := Screen.chain old _ _ (append n pm τ ny (common p pm τ)) _ _
    (prefix_exact p n hash pm cyclic w σ x before ok early)
    (suffix_exact p n hash pm cyclic w σ τ x after ok last)
  have E₂ := Screen.transport _ _ _ E₁ (comparison p n hash pm cyclic w σ τ x ok).symm
  have law : R = visible p n hash pm ny <$> E := by
    rw [observed,map_eq_bind_pure_comp,map_eq_bind_pure_comp]
    exact bind_congr_of_forall_mem_support _ fun z hz =>
      congrArg pure (score_law p n hash pm cyclic w σ τ x ok hz)
  rw [law]
  exact Screen.map _ _ _ _ E₂

local instance : MeasurableSpace (Option (Full L N D k)) := ⊤

noncomputable def budget : ℝ≥0∞ :=
  ((before.card + 1 : ℕ) : ℝ≥0∞)^3 * ((after.card + 1 : ℕ) : ℝ≥0∞)

theorem prior_cost (ok : Valid p pm w x) (early : Privacy.Covers σ before)
    (last : Last.Covers τ after) :
    eventual Q = 𝒟[some <$> R] ∧
    (∑' t : ℕ, Pr{let z ← cappedDeviceSignature Q t}[z = none]) = budget before after ∧
    ∀ t, Pr{let z ← cappedDeviceSignature Q t}[z = none] = (1 - payment before after)^t ∧
      tv (cappedDeviceSignature Q t) (some <$> R) = (1 - payment before after)^t := by
  have law := prior_law p n hash pm cyclic w σ τ x before after ok early last
  have pos : payment before after ≠ 0 :=
    mul_ne_zero (SharpDate.Privacy.Alphabet.positive_price before)
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  have small : payment before after ≤ 1 :=
    (mul_le_mul' (SharpDate.Privacy.Alphabet.bounded_price before)
      (show Screen.price after ≤ 1 from ENNReal.inv_le_one.mpr
        (by exact_mod_cast Nat.succ_pos after.card))).trans (one_mul _).le
  have fin : payment before after ≠ ∞ := ne_of_lt (lt_of_le_of_lt small ENNReal.one_lt_top)
  refine ⟨FamilyRetry.first_success _ _ _ law pos small fin,?_,fun t =>
    ⟨FamilyRetry.timeout _ _ _ law t,FamilyRetry.capped_tv _ _ _ law pos small fin t⟩⟩
  rw [FamilyRetry.expected _ _ _ law small,payment,price,Screen.price,budget,
    ENNReal.mul_inv,inv_inv,inv_inv]
  · exact Or.inl (SharpDate.Privacy.Alphabet.positive_price before)
  · exact Or.inl (SharpDate.Privacy.Alphabet.finite_price before)

end DeviceBinding.SharpVec.WithPm.Show
