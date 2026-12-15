-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSDatePmStopped
import DeviceBinding.PSDatePmPrivacy

/-! # The real PS issuer and a uniformly masked wallet

The only obstruction to acceptance with the exact singleton record
is the test on the last mask, even after averaging over the complete
wallet tape and the fresh signing draw. -/

namespace DeviceBinding.PSDatePm.Config
open PSDate (Holder)
open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {L N D k : ℕ} {Msg GT Nonce : Type} (C : Config L N D k Msg)
    [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))
    (M : Fin L → Msg) (pack : Nonce → PluginNonce)
    (digest : BindingDigest) (tape : C.Tape)

local notation "H" => Address GT L N D
local notation "Out" => Family.Decorated 2 (Packet L N D k Msg)
local notation "X" => C.pair e
local notation "J" => C.toConfig.signer e base


open ENNReal
variable [DecidableEq (Address GT L N D)] [SampleableType Nonce]
local notation "Trial" => fun t => Pair.onlineOriginal X J (C.issueAndPresent e cyclic M pack digest t)
local notation "Good" => fun z => Pair.Accepted X (C.binds (fun n => Subtype.val (pack n))) z ∧ Prod.fst (Prod.snd z) = [M]
variable (ok : C.Ready M)
include ok

theorem fixedTape :
    Pr{let z ← (Trial) tape}[¬ (Good) z] =
      Pr{let u ← (pure tape : ProbComp C.Tape)}[C.keep u.mask ≠ true] := by
  classical
  by_cases kept : C.keep tape.mask = true
  · rw [prEvent_not_eq_one_sub,C.honestAccepts e base cyclic M pack digest tape ok kept]
    simp [kept]
  · have never := C.stopped_not_accepted e base cyclic M pack digest tape ok kept
    have none : Pr{let z ← (Trial) tape}[(Good) z] = 0 :=
      nonpos_iff_eq_zero.mp ((prEvent_mono _ _ _ (fun z hz => hz.1)).trans never.le)
    rw [prEvent_not_eq_one_sub,none]
    simp [kept]

theorem liveFailure :
    Pr{let z ← C.tapes >>= (Trial)}[¬ (Good) z] =
    Pr{let m ← $ᵗ Pseudonym.Openings BLSScalar k}[C.keep m ≠ true] := by
  have eq := prEvent_bind_congr C.tapes (Trial) pure (fun z => ¬ (Good) z)
    (fun t => C.keep t.mask ≠ true) (fun t => C.fixedTape e base cyclic M pack digest t ok)
  rw [eq,bind_pure]
  have re : (fun t : C.Tape => t.mask) <$> C.tapes =ᵈ ($ᵗ Pseudonym.Openings BLSScalar k) := by
    simp only [tapes,map_bind,map_pure,bind_pure]
    exact EvalDistEq.bind_const _ _
  rw [← re.prEvent_eq,prEvent_map]

theorem liveCompleteness :
    Pr{let z ← C.tapes >>= (Trial)}[¬ (Good) z] ≤ (blsOrder : ℝ≥0∞)⁻¹ := by
  rw [C.liveFailure e base cyclic M pack digest ok]
  exact C.abort_le e _ (C.issuedValid e base M ok (0,0) 1)

end DeviceBinding.PSDatePm.Config
