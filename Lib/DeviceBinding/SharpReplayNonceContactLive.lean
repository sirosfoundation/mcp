-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayNonceContact
import DeviceBinding.SharpLiveEndpoint

/-! A one-show bound for the actual contact event and the suppressing
simulator. The installed issuer can determine the initial table. That
table is fixed before sampling the independent nonce. The list bound is
global at this issuer, not a separate allowance for each fresh nonce. -/

namespace DeviceBinding.SharpDate.Privacy.NonceContact
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
open ENNReal Session

open Sampled Honest.Online

noncomputable def fee32 (m : ℕ) : ℝ≥0∞ :=
  (m : ℝ≥0∞) / (2^256 * (blsOrder : ℝ≥0∞)^3)

theorem covered32 (p : Parameters) (d : Request) (hash : Digest)
    (start : Honest.Table) (nonce : ProbComp PluginNonce) (m : ℕ)
    (size : CacheSize start m) (law : nonce =ᵈ (Replay.nonce32 <$> ($ᵗ Replay.Nonce32))) :
    ∃ prior, Covered p d hash nonce start prior ∧ cubicAllowance nonce prior ≤ fee32 m := by
  classical
  obtain ⟨l,len,listed⟩ := size
  refine ⟨atNonce p d hash l.toFinset,
    covered p d hash l.toFinset start (fun a ha => List.mem_toFinset.mpr (listed a ha)) nonce,?_⟩
  refine (cubic_average p d hash l.toFinset Replay.nonce32 nonce law Replay.nonce_inj).trans ?_
  simp only [fee32,Replay.Nonce32,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  exact ENNReal.div_le_div_right (by exact_mod_cast (List.toFinset_card_le l).trans len) _

variable {Raw : Type} (s : Scope) (R : Registration Raw) (i : Inputs Raw)
    [DecidableEq Address] (m : ℕ)
    (size : ∀ p, R.Installed p → CacheSize (s.prior p) m)
    (law : ∀ p, R.Installed p → s.nonce p =ᵈ (Replay.nonce32 <$> ($ᵗ Replay.Nonce32)))

include size law in
theorem per_key32 (k : BLSScalarˣ) (ok : good s R i (R.parameters k)) :
    tv (realAt s R i k) (simulateAt s R (R.parameters k).issuer) ≤ fee32 m := by
  obtain ⟨v,hv⟩ := ok
  let p := R.parameters k
  obtain ⟨prior,cover,cap⟩ := covered32 p (s.range p) s.hash (s.prior p) (s.nonce p) m
    (size _ (R.installed k)) (law _ (R.installed k))
  have h := cubic_public p (s.range p) s.hash R.cyclic k (R.policy p) (i.raw p)
    (i.point p) (i.holder p) v (s.nonce p) (s.prior p) prior (R.setup k) hv cover
  have K := (Independent.distance_map (publish s p) _ _).trans (h.trans cap)
  simp only [Functor.map_map] at K
  exact K

include size law in
theorem sampled32 (cov : ∀ p, R.Installed p → good s R i p) :
    tv (real s R i) (simulated s R) ≤ fee32 m := by
  rw [real_law,simulated_law]
  refine (weighted _ _ _ _ (fun _ => fee32 m)
    (fun k _ => per_key32 s R i m size law k (cov _ (R.installed k)))).trans ?_
  rw [same,zero_add]
  exact average_le _ _ fun _ _ => le_rfl

end DeviceBinding.SharpDate.Privacy.NonceContact

namespace DeviceBinding.SharpDate.Keyed.Live
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec ENNReal Session
open Honest Honest.Online Privacy Privacy.Sampled

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable {Raw : Type} (s : Scope) (R : Registration Raw) (i : Inputs Raw)
    [DecidableEq Address] (cov : ∀ p, R.Installed p → good s R i p) (m : ℕ)
    (size : ∀ p, R.Installed p → CacheSize (s.prior p) m)
    (law : ∀ p, R.Installed p → s.nonce p =ᵈ (Replay.nonce32 <$> ($ᵗ Replay.Nonce32)))

local notation "I" => plan s i
local notation "T" => R.sampled (R.replayHolder I)
local notation "D" => tv (verifier s R <$> T) (coinSimulated s R)

include cov size law

/-- The nonce is fully uniform after issuer installation. The public
observation retains the exact signer coin and all original outcomes. -/
theorem nonce32_contact :
    D = Pr{let z ← T}[Touched R I z] ∧
    Pr{let z ← T}[Touched R I z] ≤ (m : ℝ≥0∞) / (2^256 * (blsOrder : ℝ≥0∞)^3) := by
  have exact := (one_show s R i cov).2.2.2.1
  refine ⟨exact,?_⟩
  rw [← exact,price_eq s R i cov]
  exact NonceContact.sampled32 s R i m size law cov

end DeviceBinding.SharpDate.Keyed.Live
