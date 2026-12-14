-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1AdaptiveComposition
import Socket.Proofs.Priv.OracleReadback
import Socket.Proofs.S3.Cache

/-! # Realizing an adaptive observer by interleaved logical oracle calls -/

namespace DeviceBinding.AcceptedTranscript.G1.Adaptive

open G2 CanonicalFourSlot Socket OracleComp OracleSpec

set_option maxHeartbeats 1300000
variable {S R Device : Type}

private def Fits (start : PriorAddresses) (finish : Table Device) (n : Nat) : Prop :=
  ∃ next : PriorAddresses, next.Covers finish ∧ scalarCount next ≤ scalarCount start + n ∧
    next.device.length ≤ start.device.length + n

private theorem update_fits (x : Key) {before after : Table Device}
    (prior : PriorAddresses) (cover : prior.Covers before)
    (changed : ∀ k, (after k).isSome → k = x ∨ (before k).isSome) :
    Fits prior after 1 := by
  have keep {i : Fin 3} {p : Finset ByteArray} (old : CoversScalarSlot i p before)
      (other : ∀ t, scalarKey i t ≠ x) : CoversScalarSlot i p after :=
    fun t h => old t ((changed _ h).resolve_left (other t))
  by_cases scalar : ∃ i t, scalarKey i t = x
  · obtain ⟨i, t, rfl⟩ := scalar
    have same {p : Finset ByteArray} (old : CoversScalarSlot i p before) :
        CoversScalarSlot i (insert t p) after :=
      fun q hit => Finset.mem_insert.mpr ((changed _ hit).imp (fun eq => scalarKey_inj i eq) (old q))
    have device : ∀ k, (after (.inr k)).isSome → k ∈ prior.device :=
      fun k hit => cover.device k ((changed _ hit).resolve_left (scalarKey_ne_device i t k).symm)
    fin_cases i
    · refine ⟨{prior with bbs := insert t prior.bbs},
        ⟨same cover.bbs, keep cover.date (fun q => scalarKey_ne_of_slot_ne (by decide) q t),
        keep cover.nym (fun q => scalarKey_ne_of_slot_ne (by decide) q t), device⟩, ?_, Nat.le_succ _⟩
      simp only [scalarCount]
      have := Finset.card_insert_le t prior.bbs
      omega
    · refine ⟨{prior with date := insert t prior.date},
        ⟨keep cover.bbs (fun q => scalarKey_ne_of_slot_ne (by decide) q t), same cover.date,
        keep cover.nym (fun q => scalarKey_ne_of_slot_ne (by decide) q t), device⟩, ?_, Nat.le_succ _⟩
      simp only [scalarCount]
      have := Finset.card_insert_le t prior.date
      omega
    · refine ⟨{prior with nym := insert t prior.nym},
        ⟨keep cover.bbs (fun q => scalarKey_ne_of_slot_ne (by decide) q t),
        keep cover.date (fun q => scalarKey_ne_of_slot_ne (by decide) q t), same cover.nym, device⟩,
        ?_, Nat.le_succ _⟩
      simp only [scalarCount]
      have := Finset.card_insert_le t prior.nym
      omega
  · have kept {i : Fin 3} {p : Finset ByteArray} (old : CoversScalarSlot i p before) :=
      keep old (fun t h => scalar ⟨i,t,h⟩)
    cases x with
    | inl pair =>
      exact ⟨prior, ⟨kept cover.bbs, kept cover.date, kept cover.nym,
        fun k h => cover.device k ((changed _ h).resolve_left Sum.inr_ne_inl)⟩,
        Nat.le_succ _, Nat.le_succ _⟩
    | inr key =>
      exact ⟨{prior with device := key :: prior.device},
        ⟨kept cover.bbs, kept cover.date, kept cover.nym, fun k h =>
          List.mem_cons.mpr ((changed _ h).imp Sum.inr.inj (cover.device k))⟩, Nat.le_succ _, le_rfl⟩

abbrev Observer (Device R : Type) := OracleComp (unifSpec + (Key →ₒ FieldWord × Device)) R

variable [SampleableType (FieldWord × Device)]

private theorem query_fits {A : Type} : ∀ (ask : Observer Device A) (q : Nat) (table : Table Device),
    IsQueryBoundP ask (· matches .inr _) q →
    ∀ prior : PriorAddresses, prior.Covers table →
    ∀ z ∈ support ((simulateQ roImpl ask).run table), Fits prior z.2 q := by
  intro ask
  induction ask using OracleComp.inductionOn with
  | pure a =>
    intro q table _ prior cover z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst z
    exact ⟨prior, cover, Nat.le_add_right _ _, Nat.le_add_right _ _⟩
  | query_bind t f ih =>
    intro q table b prior cover z hz
    rw [isQueryBoundP_query_bind_iff] at b
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨y, hy, hz⟩ := hz
    rcases t with k | x
    · have eq := roImpl_coin_support k table y hy
      exact ih y.1 q y.2 (by simpa using b.2 y.1) prior (eq ▸ cover) z hz
    · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by have := b.1; simp at this; omega⟩
      obtain ⟨mid, ok, sc, dc⟩ := update_fits x prior cover (roStep_support x table y hy)
      obtain ⟨out, saved, sc', dc'⟩ := ih y.1 q' y.2 (by simpa using b.2 y.1) mid ok z hz
      exact ⟨out, saved, by omega, by omega⟩

/-- Run a state-dependent observer with fresh coins and lazy sampling of
the same mixed oracle used by both adjacent presentations. -/
noncomputable def interleave (ask : S → Observer Device (R × S)) (s : S) (table : Table Device) :
    ProbComp (R × S × Table Device) :=
  (fun z => (z.1.1,z.1.2,z.2)) <$> (simulateQ roImpl (ask s)).run table

/-- The budget counts mixed queries only. Repeated reads preserve all earlier
answers and need no freshness assumption about the incoming table. -/
theorem interleave_bounded (ask : S → Observer Device (R × S)) (q : Nat)
    (budget : ∀ s, IsQueryBoundP (ask s) (· matches .inr _) q) :
    BoundedQueries (interleave ask) q := by
  constructor
  · intro s table z hz
    rw [interleave, support_map] at hz
    obtain ⟨⟨a,t⟩, hit, rfl⟩ := hz
    exact (OracleObservation.supported_fixed (ask s) table t a hit).1
  · intro s table prior cover z hz
    rw [interleave, support_map] at hz
    obtain ⟨out, hit, rfl⟩ := hz
    exact query_fits (ask s) q table (budget s) prior cover out hit

end DeviceBinding.AcceptedTranscript.G1.Adaptive
