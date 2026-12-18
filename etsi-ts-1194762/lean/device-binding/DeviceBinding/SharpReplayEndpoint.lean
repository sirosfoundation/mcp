-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayPrefix

/-! A same-original pair result with an arbitrary bounded prefix and
a uniform nonce. No cost or security claim for signing, for opening
agreement, or for nonzero factors of the validity reader. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential

private theorem charge {α β : Type} (draw : ProbComp α) (next : α → ProbComp β)
    (test : β → Prop) (bad : α → Prop) (c : ℝ≥0∞)
    (small : ∀ a ∈ support draw, ¬ bad a → Pr{let z ← next a}[test z] ≤ c) :
    Pr{let z ← draw >>= next}[test z] ≤ Pr{let a ← draw}[bad a] + c := by
  let visit := fun a : α => (pure a : ProbComp α)
  have check (a : α) (ha : a ∈ support draw) :
      Pr{let z ← next a}[test z] ≤ Pr{let b ← visit a}[bad b] + c +
        Pr{let _ ← visit a}[False] := by
    by_cases h : bad a
    · exact (prEvent_le_one _).trans (by simp [visit,h])
    · simpa [visit,h] using small a ha h
  simpa [visit] using prEvent_bind_le_add3 draw next visit visit test bad (fun _ => False) c check

variable (p : Parameters) (d : Request) (hash : Digest)
  {St Log N : Type} [DecidableEq Address] [SampleableType N]
  (start : ProbComp (St × Table × Log)) (encode : N → PluginNonce) (P : St → N → Prover)
  (q₂ : ℕ)

local notation "PT" => prefixTrial p d hash start encode P q₂
local notation "PO" => prefixOriginal p d hash start encode P

variable [Fintype N]

theorem prefix_missing (x : BLSScalar)
    (inj : Function.Injective encode) (q₁ : ℕ)
    (size : ∀ z ∈ support start, CacheSize z.2.1 q₁)
    (bound : ∀ st n, IsQueryBoundP (P st n) (fun t => t.isRight = true) q₂) :
    Pr{let r ← PT}[
      Accepted p d (encode r.1.2.1) hash x r.1.2.2.1 ∧
        ¬ Found p d (encode r.1.2.1) hash r.1.2.2.1 r.1.2.2.2] ≤
      (q₁ : ℝ≥0∞) / Fintype.card N + loss q₂ := by
  unfold prefixTrial
  refine prEvent_bind_le_of_support _ _ _ ?_
  rintro ⟨st,σ,log⟩ h
  refine le_trans ?_ (add_le_add (prior_fee p d hash σ encode inj q₁ (size _ h)) le_rfl)
  refine charge _ _ _ _ _ ?_
  intro n _ skip
  rw [prEvent_map]
  refine le_trans ?_ (fresh_missing p d (encode n) hash σ (P st n) q₂ x (bound st n))
  exact prEvent_mono _ _ _ fun r bad =>
    ⟨⟨bad.1,untouched p d hash σ (encode n) skip r.1.1.1⟩,bad.2⟩

/-- A single experiment, including rejection. The original, the verifier
answers used in its keyed test and the replayed siblings are related on
that same run. The prefix is sampled just once before all replays. -/
theorem prefix_replay (x : BLSScalar)
    (inj : Function.Injective encode) (q₁ : ℕ)
    (size : ∀ z ∈ support start, CacheSize z.2.1 q₁)
    (bound : ∀ st n, IsQueryBoundP (P st n) (fun t => t.isRight = true) q₂) :
    (project <$> PT =ᵈ PO) ∧
    (∀ r ∈ support PT, ∀ s, r.1.2.2.2 = some s →
      Native p d (encode r.1.2.1) hash r.1.2.2.1.1 s) ∧
    Pr{let r ← PT}[
      Accepted p d (encode r.1.2.1) hash x r.1.2.2.1 ∧
        ¬ Found p d (encode r.1.2.1) hash r.1.2.2.1 r.1.2.2.2] ≤
      (q₁ : ℝ≥0∞) / Fintype.card N + loss q₂ ∧
    expRuns PT ≤ (q₂ : ℝ≥0∞) + 7 :=
  ⟨prefix_law p d hash start encode P q₂ bound,
    fun _ h _ e => prefix_supported p d hash start encode P q₂ h e,
    prefix_missing p d hash start encode P q₂ x inj q₁ size bound,
    prefix_cost p d hash start encode P q₂⟩

end DeviceBinding.SharpDate.Replay
