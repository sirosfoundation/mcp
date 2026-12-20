-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayOnline
import DeviceBinding.SharpHonestForward

/-! Any public report from the replay is an actual signing-oracle client.
The client receives the public parameters. Its continuation runs on the
returned state, simulated logical cache and fresh nonce. Only the issuer
can score the result against the private successful log. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 450000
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

variable {Out : Type} (out : Parameters → N → Saved → Out)

noncomputable def afterClient (st : St) (σ : Table) : ProbComp Out := do
  let n ← $ᵗ N
  (fun r => out p n r.1) <$> trial p d (encode n) hash σ (P st n) q₂

noncomputable def attack (params : Parameters) : OracleComp (SignerSpec Msg) Out :=
  report client (afterClient params d hash encode P q₂ out) params

omit [DecidableEq Address] [SampleableType N] in
theorem challenge_at (a b : Parameters → OracleComp (SignerSpec Msg) Out)
    (e : a p = b p) : challenge p x policy a = challenge p x policy b := by
  unfold challenge
  rw [e]

theorem attack_law :
    challenge p x policy (attack d hash client encode P q₂ out) =
      (fun r => (out p r.1.2.1 r.1.2.2,r.1.1)) <$> PT := by
  rw [challenge_at p x policy (attack d hash client encode P q₂ out)
      (report client (afterClient p d hash encode P q₂ out)) rfl,
      report_law, prefixTrial, map_bind]
  refine bind_congr ?_
  rintro ⟨st,σ,log⟩
  simp only [afterClient,map_bind,Functor.map_map,bind_assoc,bind_map_left]
  refine bind_congr ?_
  intro n
  rw [map_eq_bind_pure_comp]
  rfl

theorem attack_calls (s : ℕ) (hs : IsQueryBoundP (client p) (fun t => t.isRight = true) s) :
    IsQueryBoundP (attack d hash client encode P q₂ out p) (fun t => t.isRight = true) s :=
  report_calls p client (afterClient p d hash encode P q₂ out) s hs

end DeviceBinding.SharpDate.Replay
