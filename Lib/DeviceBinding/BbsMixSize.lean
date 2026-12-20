-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsMixLive

/-! The real run and prices are independent of any auxiliary reply. A proof-only valid pair witnesses the table and journal invariants. -/
namespace DeviceBinding.BbsShows.Mixed
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal BbsVectorPrivacy
open TripleProfile TripleReplay BbsDatePm.Config
open DateComparison.Six (Record Challenge packed packed_injective)
open AnonymousEnrollment MultiUser Pair.Service
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (p : Parameters)

variable {n : ℕ} {S : Type} (a : Schedule (good p) n S)
def space := a.cap.reads + 3 * a.cap.shows
noncomputable def maximum :=
  ((a.cap.shows * a.cap.reads + 3 * a.cap.shows.choose 2 : ℕ) : ℝ≥0∞) / blsOrder
theorem resources :
    before e p a ≤ maximum p a ∧
    ∀ z ∈ support (execute e p a), CacheSize z.1.2.1 (space p a) ∧
      MultiUser.Proven (sign p) z.2 ∧
      ∀ m ∈ MultiUser.entitled z.2, DatePm.Example.policyOK m ∧ ∃ r, some r ∈ support (sign p m) := by
  let pair : Sample := ⟨⟨p.op,p.op_ne⟩,p.x • p.op⟩
  have E := (world e p pair rfl).resources (game (good p) a) 0
    ⟨[],le_rfl,fun _ h => by contradiction⟩
  unfold Port.World.peak at E
  simp only [Nat.zero_add] at E
  exact E

end DeviceBinding.BbsShows.Mixed
