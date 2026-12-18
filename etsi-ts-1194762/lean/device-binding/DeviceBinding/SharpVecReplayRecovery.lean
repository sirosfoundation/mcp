-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecLog
import DeviceBinding.SharpVecReplayClients

/-! A same-run attribution bound for the holder, entire signed vector
and DATE opening, and its consequence on the original experiment. -/

namespace DeviceBinding.SharpVec.Keyed
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
open Honest.Online
set_option exponentiation.threshold 1024
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

variable {L N D : ℕ} {Msg St Nonce : Type} (p : Config L N D) (hash : Digest L N D)
  (x : BLSScalar) (policy : Honest.Policy L Msg) (encode : Nonce → PluginNonce)

def missing (r : Run L N D Msg Nonce) : Prop :=
  Replay.Accepted p (encode r.1.2.1) hash x r.1.2.2.1 ∧
  ¬ Replay.Found p (encode r.1.2.1) hash r.1.2.2.1 r.1.2.2.2

def missed (r : Run L N D Msg Nonce) : Prop :=
  Replay.Accepted p (encode r.1.2.1) hash x r.1.2.2.1 ∧
  ¬ Delivered p (encode r.1.2.1) hash x policy r.1.1 r.1.2.2

def unsupported (z : Original L N D Msg Nonce) : Prop :=
  Replay.Accepted p (encode z.2.1) hash x z.2.2 ∧
  ¬ Supported p x policy z.1 z.2.2.1

theorem scored (nonzero : p.bases.pg.Y1 ≠ 0)
    (r : Run L N D Msg Nonce)
    (logged : ∀ a ∈ r.1.1, Honest.Logged p x policy a.raw a.input.1 a)
    (bad : missed p hash x policy encode r) :
    missing p hash x encode r ∨
      Wins p x r.1.1 (submit p (encode r.1.2.1) hash r.1.2.2) := by
  by_cases found : Replay.Found p (encode r.1.2.1) hash r.1.2.2.1 r.1.2.2.2
  · exact .inr ((classify p (encode r.1.2.1) hash x policy r.1.1 r.1.2.2 nonzero
      logged bad.1 found).resolve_left bad.2)
  · exact .inl ⟨bad.1,found⟩

theorem unsupported_missed (r : Run L N D Msg Nonce)
    (bad : unsupported p hash x policy encode (Replay.project r)) :
    missed p hash x policy encode r :=
  ⟨bad.1,fun yes => bad.2 (supports p (encode r.1.2.1) hash x policy r.1.1 r.1.2.2 yes)⟩

variable [DecidableEq (Address L N D)] (client : Client L N D Msg St)
  [SampleableType Nonce] (P : Config L N D → St → Nonce → Replay.Prover L N D)
  (q₂ : ℕ) (limit : Option ℕ)

local notation "I" => start p x policy client
local notation "R" => Replay.play p hash I encode (P p) q₂ limit
local notation "O" => Replay.prefixOriginal p hash I encode (P p)

theorem recovery [Fintype Nonce]
    (nonzero : p.bases.pg.Y1 ≠ 0) (inj : Function.Injective encode) (q₁ : ℕ)
    (hq : IsQueryBoundP (client p) (· matches .inl (.inr _)) q₁)
    (bound : ∀ st n, IsQueryBoundP (P p st n) (fun u => u.isRight = true) q₂)
    (s : ℕ) (hs : IsQueryBoundP (client p) (fun u => u.isRight = true) s) :
    (Replay.project <$> R =ᵈ O) ∧
    (∀ r ∈ support R, Replay.History p x policy client s r.1.1 ∧
      ∀ a, r.1.2.2.2 = some a → Native p (encode r.1.2.1) hash r.1.2.2.1.1 a) ∧
    Pr{let r ← R}[missed p hash x policy encode r] ≤ Replay.price Nonce q₁ q₂ limit +
      reductions p hash x policy client encode P q₂ limit ∧
    Pr{let z ← O}[unsupported p hash x policy encode z] ≤
      Pr{let r ← R}[missed p hash x policy encode r] ∧
    (∀ {A : Type} (select : Option (Report L N) → Option A),
      IsQueryBoundP (reporter hash client encode P q₂ limit select p) (fun u => u.isRight = true) s) ∧
    Replay.Costs q₁ q₂ limit R := by
  obtain ⟨law,history,fee,cost⟩ :=
    Replay.online_replay p hash x policy client encode P q₂ limit inj q₁ hq bound s hs
  refine ⟨law,history,?_,?_,fun {_} select =>
    reporter_calls p hash client encode P q₂ limit s hs select,cost⟩
  · rw [← reductions_eq]
    refine le_trans (prEvent_mono_of_support _ _ _ ?_)
      ((prEvent_or_le _ _ _).trans (add_le_add fee le_rfl))
    exact fun r hr => scored p hash x policy encode nonzero r (history r hr).1.1
  · rw [← law.prEvent_eq,prEvent_map]
    exact prEvent_mono _ _ _ fun r => unsupported_missed p hash x policy encode r

end DeviceBinding.SharpVec.Keyed
