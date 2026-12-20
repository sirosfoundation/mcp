-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.OrderedWallet
import Socket.Credential.LocalCacheTag

/-! # The next provider's table after a sequence of other providers

Previous roles may read adaptively, repeat addresses and reject. Only
separation from the selected role matters. The equality retains empty
cells as well as previous replies, on every supported private state. -/

namespace Socket.Credential.Ordered
open OracleComp OracleSpec OracleObservation

variable {ι W F H R : Type} {A D E : ι → Type}

abbrev Providers (W F : Type) (A D : ι → Type) (R : Type) :=
  (i : ι) → W → Packet F A → Program (D i) R (Option (A i))

variable (tags : ∀ i, OracleImage.Partition (D i) (E i) H) (L : Providers W F A D R)

def taggedProver : Prover W F A H R :=
  fun i w x => simulateQ (OracleImage.translate (tags i).left) (L i w x)

variable [DecidableEq H] [SampleableType R]

theorem isolated_step (j i : ι) (sep : ∀ x y, (tags j).left x ≠ (tags i).left y)
    (t : Private W F A H R) (z : Private W F A H R)
    (hz : z ∈ support (realStep (taggedProver tags L) j t)) :
    OracleImage.project (tags i).left z.2 = OracleImage.project (tags i).left t.2 := by
  classical
  rcases t with ⟨_ | ⟨x,w⟩,τ⟩
  · simp only [realStep,support_pure,Set.mem_singleton_iff] at hz
    rw [hz]
  · simp only [realStep,taggedProver,LocalCache.run_tag (tags j),support_map] at hz
    obtain ⟨_,⟨u,_,rfl⟩,rfl⟩ := hz
    funext y
    change (tags j).merge u.2 (OracleImage.project (tags j).right τ) ((tags i).left y) =
      τ ((tags i).left y)
    have cover := (tags j).cover ((tags i).left y)
    cases e : (tags j).read ((tags i).left y) with
    | inl a =>
      rw [e] at cover
      exact (sep a y cover).elim
    | inr b =>
      rw [e] at cover
      simp only [OracleImage.Partition.merge,e,Sum.elim_inr]
      exact congrArg τ cover

theorem isolation (p : ProbComp (Private W F A H R)) (σ : Cache H R) (past : List ι) (i : ι)
    (init : ∀ t ∈ support p, t.2 = σ)
    (sep : ∀ j ∈ past, ∀ x y, (tags j).left x ≠ (tags i).left y)
    (z : Private W F A H R) (hz : z ∈ support (process (taggedProver tags L) p past)) :
    OracleImage.project (tags i).left z.2 = OracleImage.project (tags i).left σ := by
  induction past using List.reverseRecOn generalizing z with
  | nil => rw [init z hz]
  | append_singleton before j ih =>
    rw [process_next,mem_support_bind_iff] at hz
    obtain ⟨t,ht,step⟩ := hz
    exact (isolated_step tags L j i (sep j (by simp)) t z step).trans
      (ih (fun k hk => sep k (List.mem_append_left _ hk)) t ht)

end Socket.Credential.Ordered
