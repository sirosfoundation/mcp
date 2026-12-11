-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPhysicalPoolExecution

namespace DeviceBinding.AnonymousEnrollment.ReplayTable
open OracleComp OracleSpec Signing.Table
open scoped Classical
variable {Key Physical Word A : Type}

/-- Private coins are unrestricted. A public query is outside the domain
exactly when no modeled address encodes to its physical input. -/
def outsideImage (e : Key ↪ Physical) : Nat ⊕ Physical → Prop
  | .inl _ => False
  | .inr m => m ∉ Set.range e

/-- Any adaptive physical client confined to the image is exactly an encoded
client. The witness program is used for analysis of the given executable. -/
theorem exists_embedded_client (e : Key ↪ Physical) (P : OracleComp (Spec Physical Word) A)
    (bounded : IsQueryBoundP P (outsideImage e) 0) :
    ∃ client : OracleComp (Spec Key Word) A, embedProgram e client = P := by
  classical
  induction P using OracleComp.inductionOn with
  | pure a => exact ⟨pure a, rfl⟩
  | query_bind q cont ih =>
    rw [isQueryBoundP_query_bind_iff] at bounded
    have children := fun r => ih r (by simpa only [Nat.zero_sub, ite_self] using bounded.2 r)
    choose programs laws using children
    cases q with
    | inl n =>
      refine ⟨(Spec Key Word).query (.inl n) >>= programs, ?_⟩
      simp only [embedProgram,simulateQ_bind,simulateQ_spec_query,embedStep]
      exact bind_congr laws
    | inr k =>
      have inside : k ∈ Set.range e := by
        by_contra missing
        exact (bounded.1.resolve_right (by omega)) missing
      obtain ⟨i,rfl⟩ := inside
      refine ⟨(Spec Key Word).query (.inr i) >>= programs, ?_⟩
      simp only [embedProgram,simulateQ_bind,simulateQ_spec_query,embedStep]
      exact bind_congr laws

theorem embedded_fixed (e : Key ↪ Physical) (H : Physical → Word) (P : OracleComp (Spec Key Word) A) :
    simulateQ (fixed H) (embedProgram e P) = simulateQ (fixed (H ∘ e)) P := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q cont ih =>
    cases q <;> simp only [embedProgram,simulateQ_bind,simulateQ_spec_query,embedStep] at ih ⊢ <;>
      exact bind_congr ih

end DeviceBinding.AnonymousEnrollment.ReplayTable

namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open Signing.Table (Spec fixed run)
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {A : Type} {n reps T U V : Nat}

/-- The selected base-byte support is finite even when the wallet chooses
its next message using arbitrary prior public replies and private coins. -/
theorem finiteRegisteredClient (P : OracleComp Raw A)
    (bounded : IsQueryBoundP P (ReplayTable.outsideImage (basePoolEmbedding reps T U V)) 0) :
    ∃ (keys : Finset ByteArray) (Q : OracleComp (Spec (↥keys ⊕ PoolIndex reps T U V) BindingDigest) A),
      ReplayTable.embedProgram (registeredEmbedding keys reps T U V) Q = P := by
  classical
  obtain ⟨client,rfl⟩ := ReplayTable.exists_embedded_client _ P bounded
  obtain ⟨foot,law⟩ := Signing.Table.finiteKeys client
  let keys := (foot.filterMap Sum.getLeft?).toFinset
  let narrow : (↥keys ⊕ PoolIndex reps T U V) ↪ (ByteArray ⊕ PoolIndex reps T U V) :=
    ⟨Sum.map Subtype.val id, by intro i j h; cases i <;> cases j <;> simp_all⟩
  have inRange : IsQueryBoundP client (ReplayTable.outsideImage narrow) 0 := by
    apply IsQueryBoundP.of_imp _ law
    rintro (coin | k) bad
    · exact False.elim bad
    · change k ∉ Set.range narrow at bad
      simp only [Signing.Table.outside, decide_eq_true_eq]
      intro mem
      apply bad
      cases k with
      | inl m =>
        have hit : m ∈ keys := List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,mem,rfl⟩)
        exact ⟨.inl ⟨m,hit⟩,rfl⟩
      | inr i => exact ⟨.inr i,rfl⟩
  obtain ⟨Q,h⟩ := ReplayTable.exists_embedded_client narrow client inRange
  refine ⟨keys,Q,?_⟩
  rw [← h,ReplayTable.embedProgram_comp]
  rfl

/-- The modeled execution is the *given* adaptive physical program, with its
ordinary public table and earlier replies. Only its finite base support is
chosen for the proof, and no new loss or guessing term is incurred. -/
theorem conditionalPhysicalClient (fits : n*reps ≤ 65536) (initial c : Cache) (P : OracleComp Raw A)
    (bounded : IsQueryBoundP P (ReplayTable.outsideImage (basePoolEmbedding reps T U V)) 0)
    (base : ∀ k, initial (replayAddress 0 k) = c k)
    (pools : ∀ i : PoolIndex reps T U V, initial (poolByte i) = none) :
    ∃ keys : Finset ByteArray,
      (do let values ← $ᵗ (SearchCoins reps T U × (Fin V → BindingDigest))
          let z ← $ᵗ (BbsWorldDraw n reps keys)
          let ext := fun k => if h : k ∈ keys then z.2 ⟨k,h⟩ else 0
          simulateQ (fixed (partnerSHA c ext (z.1.2,z.1.1,values.1,values.2))) P) =ᵈ
        run (fun _ => $ᵗ BindingDigest) P initial := by
  obtain ⟨keys,Q,rfl⟩ := finiteRegisteredClient P bounded
  refine ⟨keys, ?_⟩
  simp_rw [ReplayTable.embedded_fixed]
  have addr : ⇑(registeredEmbedding keys reps T U V) = registeredByte keys reps T U V := by
    funext j
    cases j <;> rfl
  simp_rw [addr]
  exact conditionalPhysicalPoolExecution fits keys initial c Q (fun k => base k.val) pools

end DeviceBinding.AnonymousEnrollment
