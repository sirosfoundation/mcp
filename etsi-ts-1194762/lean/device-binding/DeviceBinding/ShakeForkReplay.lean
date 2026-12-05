-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaPublicSigningGame
import DeviceBinding.SharedShaShakeProjection

/-! # A scalar-multiplication bit fork with one physical signing challenger

The replay coordinator can replace the SHAKE answer at the selected bit
address even when a wallet queries that address directly. The resulting
open program still runs against the original unrestricted byte signer and
public SHA-256 port. The oracle identity below applies to arbitrary callers,
including callers whose next signing message depends on the replacement.

The loss of reaching a compatible accepting replay is a separate obligation.
-/
namespace DeviceBinding.SharedShaReplay.ShakeFork
open OracleComp OracleSpec ENNReal SharedShaXmd
private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

def step (target : ByteArray) (word : Prefix128) : QueryImpl Client (OracleComp Client)
  | .inl t => Client.query (.inl t)
  | .inr (.inl t) => Client.query (.inr (.inl t))
  | .inr (.inr k) => if k = target then pure word else shake128 k

def replace {A : Type} (target : ByteArray) (word : Prefix128) (P : OracleComp Client A) :=
  simulateQ (step target word) P

private theorem lower_step (shake : ByteArray → Prefix128) (target : ByteArray) (word : Prefix128)
    (t : Client.Domain) :
    lowerExternal shake (step target word t) =
      lowerExternal (Function.update shake target word) (Client.query t) := by
  rcases t with p | (other | k)
  · rfl
  · rcases other with k | ⟨dst, msg⟩ <;> rfl
  · by_cases eq : k = target
    · subst k
      simp only [step, lowerExternal, simulateQ_spec_query]
      change pure word = pure ((Function.update shake target word) target)
      rw [Function.update_self]
    · simp only [step, ite_eq_right eq, lowerExternal, shake128, simulateQ_spec_query]
      change pure (shake k) = pure ((Function.update shake target word) k)
      rw [Function.update_of_ne eq]

/-- Equality as programs with open physical ports, before either signing or SHA
is interpreted. Both programs therefore have the same physical signing log. -/
theorem lower_replace {A : Type} (shake : ByteArray → Prefix128) (target : ByteArray)
    (word : Prefix128) (P : OracleComp Client A) :
    lowerExternal shake (replace target word P) =
      lowerExternal (Function.update shake target word) P := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind t next ih =>
    simp only [replace, simulateQ_bind, simulateQ_spec_query, lowerExternal] at ih ⊢
    have h := lower_step shake target word t
    simp only [lowerExternal, simulateQ_spec_query] at h
    rw [h]
    exact bind_congr ih

theorem signBudget {A : Type} (target : ByteArray) (word : Prefix128) (P : OracleComp Client A) (q : Nat)
    (h : IsQueryBoundP P (fun t => physicalSignCost t = true) q) :
    IsQueryBoundP (replace target word P) (fun t => physicalSignCost t = true) q := by
  refine h.simulateQ_of_step (impl := step target word) ?_ ?_
  · intro t ht
    rcases t with (n | m) | (other | k) <;> simp [physicalSignCost] at ht
    exact (isQueryBoundP_query_iff _ _ _).2 (fun _ => Nat.one_pos)
  · intro t ht
    rcases t with p | (other | k)
    · exact (isQueryBoundP_query_iff _ _ _).2 (fun hc => (ht hc).elim)
    · exact (isQueryBoundP_query_iff _ _ _).2 (fun hc => (ht hc).elim)
    · simp only [step]
      split
      · exact isQueryBoundP_pure _ _ _
      · exact (isQueryBoundP_query_iff _ _ _).2 (fun hc => (ht hc).elim)

def atDevice (c : ReplayClient) (choice : c.State → BindingDigest × Prefix128) : ReplayClient where
  State := c.State
  original := c.original
  replays Q st := replace (ShakeProjection.address (choice st).1) (choice st).2 (c.replays Q st)

/-- A state-selected SHAKE fork pays the existing chronological signing loss.
The candidate must still have been recovered on the exact fresh message. -/
theorem recovered_le_byteTrial (secret : P256Scalar) (hSecret : secret ≠ 0)
    (shake : ByteArray → Prefix128) (c : ReplayClient) (choice : c.State → BindingDigest × Prefix128)
    (fallback : ByteArray) (initial : Cache) (q : Nat)
    (budget : ∀ st, IsQueryBoundP (c.replays (secret • p256Generator) st)
      (fun t => physicalSignCost t = true) q) :
    let fork := atDevice c choice
    Pr{let z ← Signing.Table.run (fun _ => $ᵗ BindingDigest) (lateProgram secret shake fork fallback) initial}[observedOriginalWin secret z] ≤
      Pr{let b ← PublicSigning.trial (externalLateAdversary shake fork fallback) secret initial}[b = true] +
        q * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) := by
  exact PublicSigning.recovered_le_byteTrial secret hSecret shake (atDevice c choice) fallback initial q
    (fun st => signBudget _ _ _ _ (budget st))

end DeviceBinding.SharedShaReplay.ShakeFork
