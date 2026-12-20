-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayEndpoint
import DeviceBinding.SharpHonestBounds

/-! Instantiation with actual adaptive pre-nonce signing and logical
oracle calls. The successful log is the chronological filter of the
private attempt ledger, with no assertion that a particular extracted
credential belongs to that log. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential
open Honest.Online
variable (p : Parameters) (d : Request) (hash : Digest)
  {Msg St N : Type} (x : BLSScalar) (policy : Honest.Policy Msg) [DecidableEq Address]
  (client : Client Msg St) [SampleableType N] (encode : N → PluginNonce)
  (P : St → N → Prover) (q₂ : ℕ)

local notation "I" => start p x policy client
local notation "PT" => prefixTrial p d hash (I) encode P q₂
local notation "PO" => prefixOriginal p d hash (I) encode P

/-- The actual number of attempts includes every refused signing call. -/
def History (s : ℕ) (log : Log Msg) : Prop :=
  (∀ a ∈ log, Honest.Logged p x policy a.raw a.input.1 a) ∧ log.length ≤ s ∧
  ∃ (st : St) (σ : Table) (calls : Ledger Msg), (st,σ,calls) ∈ support (attempts p x policy client) ∧
    calls.length ≤ s ∧ log = successful p x policy calls

theorem online_history
    (s : ℕ) (hs : IsQueryBoundP (client p) (fun t => t.isRight = true) s)
    {r} (mem : r ∈ support PT) : History p x policy client s r.1.1 := by
  simp only [prefixTrial,mem_support_bind_iff,support_map] at mem
  obtain ⟨⟨st,σ,log⟩,h,_,_,_,_,rfl⟩ := mem
  obtain ⟨len,ledger,walk,budget,exactLog⟩ := start_calls p x policy client s hs h
  exact ⟨start_logged p x policy client h,len,st,σ,ledger,walk,budget,exactLog⟩

/-- Fixed issuer. Only verification uses x after the prefix. The replay
runs the public verifier checks and keeps the original regardless of its
decision. The first loss term covers all three tags, and the second
term uses the scalar fibre ceiling on the raw logical answer words. -/
theorem online_replay [Fintype N]
    (inj : Function.Injective encode) (q₁ : ℕ)
    (hq : IsQueryBoundP (client p) (· matches .inl (.inr _)) q₁)
    (bound : ∀ st n, IsQueryBoundP (P st n) (fun t => t.isRight = true) q₂)
    (s : ℕ) (hs : IsQueryBoundP (client p) (fun t => t.isRight = true) s) :
    (project <$> PT =ᵈ PO) ∧
    (∀ r ∈ support PT, History p x policy client s r.1.1 ∧
      ∀ a, r.1.2.2.2 = some a → Native p d (encode r.1.2.1) hash r.1.2.2.1.1 a) ∧
    Pr{let r ← PT}[
      Accepted p d (encode r.1.2.1) hash x r.1.2.2.1 ∧
        ¬ Found p d (encode r.1.2.1) hash r.1.2.2.1 r.1.2.2.2] ≤
      (q₁ : ℝ≥0∞) / Fintype.card N + loss q₂ ∧
    expRuns PT ≤ (q₂ : ℝ≥0∞) + 7 := by
  have law := prefix_replay p d hash (I) encode P q₂ x inj q₁
    (fun _ hz => start_size p x policy client q₁
      ((isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp hq) hz)
    bound
  exact ⟨law.1,fun r h =>
    ⟨online_history p d hash x policy client encode P q₂ s hs h,law.2.1 r h⟩, law.2.2⟩

end DeviceBinding.SharpDate.Replay
