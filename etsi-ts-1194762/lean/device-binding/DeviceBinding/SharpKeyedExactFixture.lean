-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpKeyedExactBound

/-! Functional regression with deliberately related bases. The public
program gets the replay output, never the successful row. The same row
was signed on the raw input by the typed one-call issuer. -/

namespace DeviceBinding.SharpDate.Keyed
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Honest OracleComp ENNReal
variable (b : Fixture.Basis) (hash : Digest) (n : Replay.Nonce32) (t : Tape Fixture.request)
    [DecidableEq Address]
local notation "p₀" => Fixture.sharp b
local notation "d₀" => Fixture.request
local notation "n₀" => Replay.nonce32 n
local notation "w₀" => Fixture.tag b
local notation "r₀" => Draw.mk Fixture.draws 1 t
local notation "T" => Replay.trial p₀ d₀ n₀ hash (fun _ => none)
  (Replay.fixtureProver b hash n t) 3

theorem fixture_delivery :
    ∃ a : Entry ℕ, issue p₀ 1 fixturePolicy 1 b.g 1 = some a ∧
      credential 1 a.input a.reply = w₀ ∧
      (∃ z ∈ support T, Replay.Accepted p₀ d₀ n₀ hash 1 z.1.1 ∧
         ExactDelivery p₀ d₀ n₀ hash w₀ r₀ 1 fixturePolicy [a] z.1) ∧
      Pr{let z ← T}[¬ ExactDelivery p₀ d₀ n₀ hash w₀ r₀ 1 fixturePolicy [a] z.1]
        ≤ 9 * Replay.scalarFee := by
  obtain ⟨a,step,eq⟩ := (fixture_calls b).1
  have input := (ready_of_issue p₀ d₀ 1 fixturePolicy 1 b.g 1 1
    (fixture_setup b) (fixture_admissible b) 1 step).1
  have ident : a.input = subject p₀ w₀ := by
    rw [input]
    change (b.g,(1 : BLSScalar)) = ((1 : BLSScalar) • b.g,1)
    rw [one_smul]
  obtain ⟨logged,mem⟩ := single_row p₀ w₀ 1 fixturePolicy
    (exact_entry p₀ 1 fixturePolicy 1 b.g 1 step).2 ident
  obtain ⟨z,hz,ok,pairs⟩ := Replay.fixture_pairs b hash n t
  exact ⟨a,step,eq,⟨z,hz,ok,(exact_iff p₀ d₀ n₀ hash b.cyclic w₀ r₀ 1 fixturePolicy
    [a] (Fixture.ready b) logged mem hz).mpr pairs⟩,exact_bound p₀ d₀ n₀ hash b.cyclic w₀ r₀ 1
      fixturePolicy [a] (Fixture.ready b) logged mem⟩

end DeviceBinding.SharpDate.Keyed
