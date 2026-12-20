-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMixClaims
import DeviceBinding.SharpMixEnrollment
import DeviceBinding.SharpMixExample

/-! A six-field instance with overlapping DATE and pseudonym positions. The holder secret is generated inside the actual service, even on a failed new request. -/
namespace DeviceBinding.DateComparison.Six.Sharp
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket SharpVec SharpVec.Honest SharpVec.Honest.Online SharpVec.WithPm
open Socket.Credential OracleComp OracleSpec ENNReal SharpVec.WithPm.Mixed
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable (p : Parameters) (u : BLSScalarˣ)
local notation "C" => install p u
local notation "F" => DatePm.Example.pmPort p
local notation "H" => withFamily p
variable [DecidableEq (SharpVec.Address 6 2 1)]
    {n : ℕ} {S : Type} (a : Mixed.Schedule 6 2 1 2 n BLSScalar S)
    (P : Config 6 2 1 → S → Challenge →
      OracleComp (ProverSpec (Hash 6 2 1) FieldWord) (Submission 6 2 1 2))
    (q : ℕ)
local notation "K" => Mixed.retained C H F p.cyclic u policy a packed P q
local notation "O" => Mixed.original C H F p.cyclic u policy a packed P
local notation "price" => Mixed.bound C H F p.cyclic u policy a packed P q
local notation "publicR" => Mixed.reporter C H F p.cyclic policy a packed P q

theorem afterInterleavedSix
    (limited : ∀ st j, IsQueryBoundP (P C st j) (· matches .inr _) q) :
    (Blocks.project <$> K =ᵈ O) ∧
    (∀ z ∈ support O, z.1.2 = Mixed.rows C policy z.1.1.2 ∧
      MultiUser.Proven (Mixed.sign C u policy) z.1.1.2 ∧
      ∀ r ∈ z.1.2, Logged C u policy r.raw r.input.1 r) ∧
    Pr{let z ← K}[Miss C H F u packed (Exposure.erase z)] ≤ price ∧
    Pr{let z ← O}[Unsupported C H F u packed (z.1.2,z.2)] ≤ price ∧
    Pr{let z ← O}[Mixed.freshFinal packed z.1.1 z.2.1 z.2.2 ∧
      Unsupported C H F u packed (z.1.2,z.2)] ≤ price ∧
    IsQueryBoundP publicR (fun w => w.isRight = true) (a.cap.issues + a.cap.corruptions) ∧
    before C H F p.cyclic u policy a ≤ maximum a ∧
    expRuns K ≤ (q : ℝ≥0∞) + 9 ∧
    (∀ st t j, expRuns (Blocks.attempts (setting C (packed j) H F) slots
      (key C (packed j) H F) t (P C st j) q) ≤ (q : ℝ≥0∞) + 9) :=
  Mixed.afterInterleaved C H F p.cyclic u policy a packed P q
    (key_context p u).1 (seeds p u) (fun _ _ h => packed_injective (congrArg Subtype.val h))
    (fun st j => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (limited st j))
end DeviceBinding.DateComparison.Six.Sharp
