-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayCappedPrefix
import DeviceBinding.SharpReplayForward

/-! The stopped joint trial and its matching public signing client.
Signing always precedes the nonce and is never rerun. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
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

variable (t : ℕ)
local notation "PC" => cappedPrefix p d hash (I) encode P q₂ t

theorem online_capped [Fintype N]
    (inj : Function.Injective encode) (q₁ : ℕ)
    (hq : IsQueryBoundP (client p) (· matches .inl (.inr _)) q₁)
    (bound : ∀ st n, IsQueryBoundP (P st n) (fun t => t.isRight = true) q₂)
    (s : ℕ) (hs : IsQueryBoundP (client p) (fun t => t.isRight = true) s) :
    (project <$> PC =ᵈ PO) ∧
    (∀ r ∈ support PC, History p x policy client s r.1.1 ∧
      ∀ a, r.1.2.2.2 = some a → Native p d (encode r.1.2.1) hash r.1.2.2.1.1 a) ∧
    Pr{let r ← PC}[
      Accepted p d (encode r.1.2.1) hash x r.1.2.2.1 ∧
        ¬ Found p d (encode r.1.2.1) hash r.1.2.2.1 r.1.2.2.2] ≤
      (q₁ : ℝ≥0∞) / Fintype.card N + loss q₂ + tail q₂ t ∧
    ∀ r ∈ support PC, r.2 ≤ t+1 := by
  have law := online_replay p d hash x policy client encode P q₂ inj q₁ hq bound s hs
  refine ⟨capped_prefix_law p d hash (I) encode P q₂ t bound,?_,?_,fun _ h =>
    (capped_prefix_support p d hash (I) encode P q₂ t h).1⟩
  · intro r hr
    refine ⟨?_,(capped_prefix_support p d hash (I) encode P q₂ t hr).2⟩
    rw [support_eq_of_evalDistEq (clip_law p d hash (I) encode P q₂ t),support_map] at hr
    obtain ⟨z,hz,rfl⟩ := hr
    have saved := (law.2.1 z hz).1
    unfold trim
    split <;> exact saved
  · exact (clipped_event p d hash (I) encode P q₂ t _).trans (add_le_add law.2.2.1 le_rfl)

variable {Out : Type} (out : Parameters → N → Saved → Out)

noncomputable def afterCapped (st : St) (σ : Table) : ProbComp Out := do
  let n ← $ᵗ N
  (fun r => out p n r.1) <$> cappedTrial p d (encode n) hash σ (P st n) q₂ t

noncomputable def cappedAttack (params : Parameters) : OracleComp (SignerSpec Msg) Out :=
  report client (afterCapped params d hash encode P q₂ t out) params

theorem cappedAttack_law :
    challenge p x policy (cappedAttack d hash client encode P q₂ t out) =
      (fun r => (out p r.1.2.1 r.1.2.2,r.1.1)) <$> PC := by
  rw [challenge_at p x policy (cappedAttack d hash client encode P q₂ t out)
      (report client (afterCapped p d hash encode P q₂ t out)) rfl,
      report_law, cappedPrefix, map_bind]
  refine bind_congr ?_
  rintro ⟨st,σ,log⟩
  simp only [afterCapped,map_bind,Functor.map_map,bind_assoc,bind_map_left]
  refine bind_congr ?_
  intro n
  rw [map_eq_bind_pure_comp]
  rfl

theorem cappedAttack_calls (s : ℕ) (hs : IsQueryBoundP (client p) (fun t => t.isRight = true) s) :
    IsQueryBoundP (cappedAttack d hash client encode P q₂ t out p) (fun u => u.isRight = true) s :=
  report_calls p client (afterCapped p d hash encode P q₂ t out) s hs

end DeviceBinding.SharpDate.Replay
