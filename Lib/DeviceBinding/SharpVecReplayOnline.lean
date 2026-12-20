-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecReplayBudget
import DeviceBinding.SharpVecForward

/-! The holder keeps the state returned by the signing phase. All
replayed executions come later. The oracle client receives neither
the signing ledger nor the issuer exponent. -/

namespace DeviceBinding.SharpVec.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
open Honest.Online
set_option exponentiation.threshold 1024
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

variable {L N D : ℕ} {Msg St Nonce : Type} (p : Config L N D) (hash : Digest L N D)
  (x : BLSScalar) (policy : Honest.Policy L Msg) [DecidableEq (Address L N D)]
  (client : Client L N D Msg St) [SampleableType Nonce] (encode : Nonce → PluginNonce)
  (P : Config L N D → St → Nonce → Prover L N D) (q₂ : ℕ) (limit : Option ℕ)

local notation "I" => start p x policy client
local notation "R" => play p hash I encode (P p) q₂ limit
local notation "O" => prefixOriginal p hash I encode (P p)

def History (s : ℕ) (log : Log L Msg) : Prop :=
  (∀ a ∈ log, Honest.Logged p x policy a.raw a.input.1 a) ∧ log.length ≤ s ∧
  ∃ (st : St) (σ : Table L N D) (calls : Ledger L Msg),
    (st,σ,calls) ∈ support (attempts p x policy client) ∧
    calls.length ≤ s ∧ log = successful p x policy calls

theorem online_history
    (s : ℕ) (hs : IsQueryBoundP (client p) (fun u => u.isRight = true) s)
    {r} (mem : r ∈ support R) : History p x policy client s r.1.1 := by
  obtain ⟨st,σ,h⟩ := (play_saved p hash I encode (P p) q₂ limit mem).1
  obtain ⟨len,ledger,walk,budget,exactLog⟩ := start_calls p x policy client s hs h
  exact ⟨start_logged p x policy client h,len,st,σ,ledger,walk,budget,exactLog⟩

theorem online_replay [Fintype Nonce]
    (inj : Function.Injective encode) (q₁ : ℕ)
    (hq : IsQueryBoundP (client p) (· matches .inl (.inr _)) q₁)
    (bound : ∀ st n, IsQueryBoundP (P p st n) (fun u => u.isRight = true) q₂)
    (s : ℕ) (hs : IsQueryBoundP (client p) (fun u => u.isRight = true) s) :
    (project <$> R =ᵈ O) ∧
    (∀ r ∈ support R, History p x policy client s r.1.1 ∧
      ∀ a, r.1.2.2.2 = some a → Native p (encode r.1.2.1) hash r.1.2.2.1.1 a) ∧
    Pr{let r ← R}[
      Accepted p (encode r.1.2.1) hash x r.1.2.2.1 ∧
        ¬ Found p (encode r.1.2.1) hash r.1.2.2.1 r.1.2.2.2] ≤
      price Nonce q₁ q₂ limit ∧ Costs q₁ q₂ limit R :=
  ⟨play_law p hash I encode (P p) q₂ limit bound,
    fun r hr => ⟨online_history p hash x policy client encode P q₂ limit s hs hr,
      (play_saved p hash I encode (P p) q₂ limit hr).2⟩,
    play_missing p hash I encode (P p) q₂ limit x inj q₁
      (fun _ hz => start_size p x policy client q₁
        ((isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp hq) hz)
      bound,
    play_cost p hash I encode (P p) q₂ limit q₁⟩

variable {Out : Type} (out : Config L N D → Nonce → Saved L N D → Out)

noncomputable def afterClient (st : St) (σ : Table L N D) : ProbComp Out := do
  let n ← $ᵗ Nonce
  let run := match limit with
    | none => trial p (encode n) hash σ (P p st n) q₂
    | some t => cappedTrial p (encode n) hash σ (P p st n) q₂ t
  (fun r => out p n r.1) <$> run

noncomputable def reporting (params : Config L N D) : OracleComp (SignerSpec L Msg) Out :=
  report client (afterClient params hash encode P q₂ limit out) params

omit [DecidableEq (Address L N D)] [SampleableType Nonce] in
theorem challenge_at (a b : Config L N D → OracleComp (SignerSpec L Msg) Out)
    (e : a p = b p) : challenge p x policy a = challenge p x policy b := by
  unfold challenge
  rw [e]

theorem reporting_law :
    challenge p x policy (reporting hash client encode P q₂ limit out) =
      (fun r => (out p r.1.2.1 r.1.2.2,r.1.1)) <$> R := by
  rw [challenge_at p x policy (reporting hash client encode P q₂ limit out)
      (report client (afterClient p hash encode P q₂ limit out)) rfl, report_law]
  cases limit <;> simp only [play,prefixTrial,cappedPrefix,map_bind]
  all_goals
    refine bind_congr ?_
    rintro ⟨st,σ,log⟩
    simp only [afterClient,Functor.map_map,bind_assoc,bind_map_left]
    refine bind_congr ?_
    intro n
    rw [map_eq_bind_pure_comp]
    rfl

theorem reporting_calls (s : ℕ)
    (hs : IsQueryBoundP (client p) (fun u => u.isRight = true) s) :
    IsQueryBoundP (reporting hash client encode P q₂ limit out p)
      (fun u => u.isRight = true) s :=
  report_calls p client (afterClient p hash encode P q₂ limit out) s hs

end DeviceBinding.SharpVec.Replay
