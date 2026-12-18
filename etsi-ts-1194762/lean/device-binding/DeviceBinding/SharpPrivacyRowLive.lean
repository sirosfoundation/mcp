-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyRowScope
import DeviceBinding.SharpPrivacyLivePrice
import DeviceBinding.SharpHonestCommonTimeout

/-! Apply the real one-request observation and the common two-request
bound to this public one-cell prior. With no DATE metadata the reply
set is always a singleton. The exact price below is for that simulator,
not an assertion about the probability of hitting the old cell. -/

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

local notation "R" => PairTest.registration b
local notation "I" => PairTest.first b
local notation "J" => PairTest.second b
local notation "L" => listing b hash m
local notation "S" => scope b hash m word
local notation "Find" => Supplied.replies (fun _ => none) L
local notation "K" => Supplied.kernel Find

theorem sufficient : Supplied.Sufficient S R Find 1 :=
  Supplied.sufficient _ L S R 1 Cover.unclassified (enum_all b hash m word _)

theorem price (t : ℕ) :
    Timeout.fee S R (Supplied.chargeAt S Find t) =
      (1 - Honest.fee) * Supplied.timeoutFee 1 t := by
  have E : Supplied.chargeAt S Find t = fun _ _ => Supplied.timeoutFee 1 t := by
    funext p n
    change Supplied.timeoutFee (Find p D n (initial b hash m word)).card t = _
    rw [one_word,Finset.card_singleton]
  rw [E,Timeout.fee]
  simp [Session.average]

/-- Retain issuer challenge and signing coin in the live comparison.
The issuer inputs and tag are not exposed across different issuances. -/
theorem live (i : Inputs ℕ) (which : i = I ∨ i = J) (t : ℕ) :
    tv ((fun z => Timeout.includeReal (verifier S R z)) <$>
        (R).sampled ((R).replayHolder (plan S i))) (Timeout.retained S R K t) =
      (1 - Honest.fee) * Supplied.timeoutFee 1 t ∧
    tv (some <$> coinReal S R i) (Timeout.simulate S R K t) =
      (1 - Honest.fee) * Supplied.timeoutFee 1 t ∧
    Pr{let z ← Timeout.retained S R K t}[z.2.2 = none] =
      (1 - Honest.fee) * Supplied.timeoutFee 1 t := by
  have ok : ∀ p, (R).Installed p → good S R i p := by
    intro p hp
    obtain ⟨left,right⟩ := plans b hash m word p hp
    rcases which with rfl | rfl
    · exact left
    · exact right
  rw [← price b hash m word t]
  exact Supplied.live_exact S R i Find 1 t ok (sufficient b hash m word)

/-- Here both issuance requests and replies are common. Only the choice
of which successful credential presents varies. -/
theorem common (side : Bool) (t : ℕ) :
    tv (Common.Capped.embed <$> Common.sampled S R I J side)
      (Common.Capped.simulate S R I J K t) ≤ Supplied.timeoutFee 1 t :=
  Common.Capped.bound S R I J side K t _ (plans b hash m word)
    (Supplied.close S R Find 1 t (sufficient b hash m word))

end Row

end DeviceBinding.SharpDate.Privacy
