-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSShowReaderGate

/-! # C1 checkpoint: score the reader output at the ordinary PS interface

Only the candidate goes to the challenger. This test does not identify
the event of accepting a presentation that lacks an entitled row.
-/

namespace DeviceBinding.HonestShowGate
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal
open TripleProfile TripleProfile.Swap
open DateComparison.Six (Record VectorKey config contextPs)

set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {GT N : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq (Address GT)]
    [SampleableType N]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})
    (A : Adv GT N) (q₂ : ℕ)
    (ask : VectorKey → A.St → Nonce)
    (update : VectorKey → A.St → Nonce → Notice → A.St)

    (p : Parameters) (M : Record)
local notation "P" => DatePm.Ordered.ps p
local notation "R" => (fun pk => contextPs pk ++ scope p)
local notation "J" => PSDate.Config.signer (config p) e base

/-- Only the public configuration, disclosed value, pseudonym and
issuer key are supplied to this specialized client. -/
noncomputable def submit (C : Installed) (ctx : VectorKey → Octets)
    (pub : Public) (shown : BLSScalar) (nym : BlsG1) (pk : VectorKey) :=
  client e base A q₂ ask update candidate C ctx pub shown nym pk

variable (s : ℕ) (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
include hs

theorem submit_calls (pk : VectorKey) :
    IsQueryBoundP (submit e base A q₂ ask update P R (published p) (M 0) (visibleNym p M) pk)
      (fun q => q.isRight = true) s :=
  client_calls e base A q₂ ask update candidate _ _ _ _ _ s hs pk

theorem score (ready : (P).Ready M)
    (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (q₁ : ℕ) (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁) :
    Pr{let z ← game e base A q₂ ask update candidate p M}[
      Pair.IsForgery (PS.scheme e p.bp₂ 6) z.1 z.2.1 z.2.2] ≤
    Pair.onlineForge J (submit e base A q₂ ask update P R (published p) (M 0) (visibleNym p M)) +
      allowance e base A ask p := by
  let : MeasurableSpace (Key × Candidate × List Record) := ⊤
  exact (prEvent_le_prEvent_add_measureETVDist
    (game e base A q₂ ask update candidate p M)
    (Pair.onlineTrial J (submit e base A q₂ ask update P R (published p) (M 0) (visibleNym p M)))
    (fun z => Pair.IsForgery (PS.scheme e p.bp₂ 6) z.1 z.2.1 z.2.2) Measurable.of_discrete).trans
    (add_le_add le_rfl (checkpoint e base A q₂ ask update candidate s hs p M ready gen q₁ hq₁))

end DeviceBinding.HonestShowGate
