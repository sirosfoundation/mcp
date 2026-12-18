-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyRowCost
import DeviceBinding.SharpPrivacyLivePrice

/-! Timeout on the one indexed DATE row. A different nonce excludes
the old reply from the guesses without changing the table. The price
is for the exact public kernel, including genuine wallet stops. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session

open Honest (Table)

open Sampled Honest.Online
namespace Row

variable (b : Fixture.Basis) (hash : Digest) (m : Replay.Nonce32) (word : FieldWord)

local notation "P" => Fixture.sharp b
local notation "D" => Fixture.request
local notation "N" => Replay.nonce32 m
local notation "W" => Fixture.tag b

open Keyed.Live

variable [DecidableEq Address]
local notation "A" => cell b hash m
local notation "T" => initial b hash m word
local notation "M" => index b hash m
local notation "L" => listing b hash m
local notation "R" => PairTest.registration b
local notation "I" => PairTest.first b
local notation "J" => PairTest.second b
local notation "S" => scope b hash m word
local notation "K" => Supplied.Anchored.kernel M L

omit [DecidableEq Address] in
theorem nonce_out (n : PluginNonce) (hne : n ≠ N) :
    Cover.keep (Cover.Prepared.scope M) D n A = false := by
  rw [encoded,Cover.keep,Cover.Prepared.scope,indexed]
  change decide ((D).context.index = (D).context.index ∧
    (D).context.attributeName = (D).context.attributeName ∧
    (D).context.params = (D).context.params ∧ (D).lo = (D).lo ∧
    (D).hi = (D).hi ∧ n = N) = false
  exact decide_eq_false (fun h => hne h.2.2.2.2.2)

local notation "Books" => (fun n => Cover.Prepared.book M D n T [A])

theorem nonce_book (n : PluginNonce) (hne : n ≠ N) (j : BlsG1) :
    Books n j = ∅ := by
  simp [Cover.Prepared.book,Cover.Prepared.relevant,nonce_out b hash m n hne,Cover.book]

noncomputable def nonceCharge (t : ℕ) : Timeout.Price :=
  fun p n => average (samplePoints p)
    (Supplied.Anchored.timeoutAt (Books n) (t+1))

theorem out_zero (n : PluginNonce) (hne : n ≠ N) (t : ℕ) (p : Parameters) :
    nonceCharge b hash m word t p n = 0 := by
  refine le_antisymm (average_le _ _ ?_) zero_le
  intro v _
  simp [Supplied.Anchored.timeoutAt,Supplied.Anchored.active,
    nonce_book b hash m word n hne,Alphabet.price]

theorem per_nonce_bound (n : PluginNonce) (t : ℕ) (p : Parameters)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1)) :
    nonceCharge b hash m word t p n ≤ Supplied.timeoutFee 1 (t+1) / blsOrder := by
  rw [← fee_one]
  exact Cover.Prepared.mean_timeout M D n T [A] p cyclic
    (Supplied.Anchored.count (Books n)) (Supplied.Anchored.count_le _)
    (known b hash m word n) (show [A].length ≤ 1 from le_rfl) t

theorem nonce_local (t : ℕ) (k : BLSScalarˣ) :
    Timeout.LocalAt S R K (t+1) k := by
  let : MeasurableSpace (Option Full) := ⊤
  intro n _ w ready
  let p := (R).parameters k
  rw [tv,measureETVDist_comm]
  exact (Supplied.Anchored.tv_timeout p D n hash (R).cyclic T (Books n) w k ready
    (Supplied.Anchored.fits p D n hash (R).cyclic T M [A] (sound b hash m)
      (listed b hash m word p D n)) (t+1)).le

theorem nonce_rate (t : ℕ) (k : BLSScalarˣ) :
    Timeout.RateAt S R K (t+1) (nonceCharge b hash m word t) k := by
  intro n _
  let p := (R).parameters k
  obtain ⟨w,hw⟩ := Supplied.ready S R I k (plans b hash m word p ((R).installed k)).1
  exact Supplied.Anchored.timeout p D n hash (R).cyclic T (Books n) w k hw
    (Supplied.Anchored.fits p D n hash (R).cyclic T M [A] (sound b hash m)
      (listed b hash m word p D n)) (t+1)

end Row

end DeviceBinding.SharpDate.Privacy
