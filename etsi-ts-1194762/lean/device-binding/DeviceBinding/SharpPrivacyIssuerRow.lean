-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyRowNoncePrefix

/-! A single earlier DATE lookup indexed by the installed public
parameters. The previous word is fixed here. The old row, its metadata
and the public candidate list use the digest at the current issuer.
The public simulator receives no secret scalar. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session

open Honest (Table)

open Sampled Honest.Online
namespace IssuerRow
open Keyed.Live

variable (b : Fixture.Basis) (hash : Digest) (old : Replay.Nonce32) (word : FieldWord)
variable [DecidableEq Address]

noncomputable def scope : Scope :=
  PairTest.common hash Row.nonce (fun p => Row.initial b (fun _ => hash p) old word)

noncomputable def kernel : Timeout.Kernel :=
  fun cap p d n h cyclic start =>
    Supplied.Anchored.kernel (Row.index b (fun _ => h p) old)
      (Row.listing b (fun _ => h p) old) cap p d n h cyclic start

noncomputable def charge (t : ℕ) : Timeout.Price :=
  fun p => Row.nonceCharge b (fun _ => hash p) old word t p

local notation "R" => PairTest.registration b
local notation "I" => PairTest.first b
local notation "J" => PairTest.second b
local notation "S" => scope b hash old word
local notation "K" => kernel b old

theorem nonce_local (t : ℕ) (k : BLSScalarˣ) :
    Timeout.LocalAt S R K (t+1) k := by
  let p := (R).parameters k
  let h : Digest := fun _ => hash p
  let σ := Row.initial b h old word
  let M := Row.index b h old
  let keys := [Row.cell b h old]
  let : MeasurableSpace (Option Full) := ⊤
  intro n _ w ready
  rw [tv,measureETVDist_comm]
  exact (Supplied.Anchored.tv_timeout p Fixture.request n hash (R).cyclic σ
    (Cover.Prepared.book M Fixture.request n σ keys) w k ready
    (Supplied.Anchored.fits p Fixture.request n hash (R).cyclic σ M keys
      (Row.sound b h old) (Row.listed b h old word p Fixture.request n)) (t+1)).le

theorem nonce_rate (t : ℕ) (k : BLSScalarˣ) :
    Timeout.RateAt S R K (t+1) (charge b hash old word t) k := by
  let p := (R).parameters k
  let h : Digest := fun _ => hash p
  let σ := Row.initial b h old word
  let M := Row.index b h old
  let keys := [Row.cell b h old]
  intro n _
  obtain ⟨w,hw⟩ := Supplied.ready S R I k
    (PairTest.covered b hash Row.nonce (S).prior p ((R).installed k)).1
  exact Supplied.Anchored.timeout p Fixture.request n hash (R).cyclic σ
    (Cover.Prepared.book M Fixture.request n σ keys) w k hw
    (Supplied.Anchored.fits p Fixture.request n hash (R).cyclic σ M keys
      (Row.sound b h old) (Row.listed b h old word p Fixture.request n)) (t+1)

theorem nonce_fee_bound (t : ℕ) :
    Timeout.fee S R (charge b hash old word t) ≤ Row.nonceFee t := by
  unfold Timeout.fee
  refine (mul_le_of_le_one_left' tsub_le_self).trans ?_
  exact average_le _ _ (fun k _ =>
    Row.nonce_mean b (fun _ => hash ((R).parameters k)) old word t ((R).parameters k) (R).cyclic)

theorem nonce_live (i : Inputs ℕ) (which : i = I ∨ i = J) (t : ℕ) :
    tv ((fun z => Timeout.includeReal (verifier S R z)) <$>
        (R).sampled ((R).replayHolder (plan S i))) (Timeout.retained S R K (t+1)) ≤
      Row.nonceFee t := by
  have ok : ∀ p, (R).Installed p → good S R i p := by
    intro p hp
    obtain ⟨left,right⟩ := PairTest.covered b hash Row.nonce (S).prior p hp
    rcases which with rfl | rfl
    · exact left
    · exact right
  let : MeasurableSpace Timeout.Retained := ⊤
  have E := (projected S R i).map Timeout.includeReal
  rw [Functor.map_map] at E
  rw [tv,measureETVDist_congr E EvalDistEq.rfl]
  exact (Timeout.joint_price S R i K (t+1) _ ok (nonce_local b hash old word t)
    (nonce_rate b hash old word t)).trans_le (nonce_fee_bound b hash old word t)

end IssuerRow

end DeviceBinding.SharpDate.Privacy
