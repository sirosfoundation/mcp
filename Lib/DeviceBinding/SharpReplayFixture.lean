-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayWallet
import DeviceBinding.SharpReplayFibre
import DeviceBinding.SharpReplayNonce
import DeviceBinding.SharpDateFixture

/-! Functional regression on the one-hidden-value DOB request [0,3]
with an arbitrary 32-octet nonce. This deliberately uses related bases.
The existence claim is about native pairs, not about binding or the
absence of exceptional extraction cases. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential

variable (b : Fixture.Basis) (hash : Digest) (n : Nonce32) (t : Tape Fixture.request)
local notation "p₀" => Fixture.sharp b
local notation "d₀" => Fixture.request
local notation "n₀" => nonce32 n
local notation "w₀" => Fixture.tag b
local notation "r₀" => Honest.Draw.mk Fixture.draws 1 t

def fixtureProver : Prover := threeCalls p₀ d₀ n₀ hash b.cyclic w₀ r₀

local notation "P" => fixtureProver b hash n t

theorem fixture_calls : IsQueryBoundP P (fun t => t.isRight = true) 3 :=
  three_budget p₀ d₀ n₀ hash b.cyclic w₀ r₀

variable [DecidableEq Address]

theorem fixture_pass (σ : Table) :
    ∀ z ∈ support (trial p₀ d₀ n₀ hash σ P 3), Accepted p₀ d₀ n₀ hash 1 z.1.1 :=
  three_pass p₀ d₀ n₀ hash b.cyclic w₀ r₀ σ 1 (Fixture.ready b)

local notation "R" => trial p₀ d₀ n₀ hash (fun _ => none) P 3

theorem fixture_budget :
    Pr{let z ← R}[¬ Found p₀ d₀ n₀ hash z.1.1 z.1.2] ≤ 9 * scalarFee ∧
    expRuns R ≤ 10 := by
  constructor
  · have h := empty_missing p₀ d₀ n₀ hash P 3 1 (fixture_calls b hash n t)
    rw [factor_loss] at h
    norm_num only [Nat.cast_ofNat,show (3:ℝ≥0∞) + 6 = 9 by norm_num] at h
    exact (prEvent_mono_of_support _ _ _
      (fun z hz hmiss => ⟨fixture_pass b hash n t _ z hz,hmiss⟩)).trans h
  · simpa only [Nat.cast_ofNat,show (3:ℝ≥0∞) + 7 = 10 by norm_num] using cost p₀ d₀ n₀ hash (fun _ => none) P 3

theorem fixture_pairs :
    ∃ z ∈ support R, Accepted p₀ d₀ n₀ hash 1 z.1.1 ∧ Found p₀ d₀ n₀ hash z.1.1 z.1.2 := by
  have small : 9 * scalarFee < 1 := by
    rw [scalarFee,← mul_div_assoc,ENNReal.div_lt_iff (Or.inr (by norm_num [ell_exact]))
      (Or.inl (ENNReal.natCast_ne_top _)),one_mul]
    exact_mod_cast (show 9 * BbsDate.ell < Fintype.card FieldWord by
      rw [Fintype.card_fin]; decide)
  by_contra no
  have all : Pr{let z ← R}[¬ Found p₀ d₀ n₀ hash z.1.1 z.1.2] = 1 :=
    (prEvent_eq_one_iff _ _).mpr fun z hz hf =>
      no ⟨z,hz,fixture_pass b hash n t _ z hz,hf⟩
  exact small.not_ge (all ▸ (fixture_budget b hash n t).1)

end DeviceBinding.SharpDate.Replay
