-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestNoContact

/-! A prior cell at a queried address can be detected in the support
of the retained original reply. Each extension of the prior is a
possible source of the three replies. This distinguishes the full
replay laws without considering the outcome of extraction. -/

namespace DeviceBinding.SharpDate.Honest
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 350000
set_option maxRecDepth 8192

open OracleComp OracleSpec Socket.Credential

variable [DecidableEq Address]

private theorem step_extension (σ : Table) (H : Address → FieldWord)
    (ext : Extends σ H) (q : Address) :
    ∃ τ, (H q,τ) ∈ support ((roStep q).run σ) ∧ Extends τ H := by
  cases hc : σ q with
  | none =>
    refine ⟨Function.update σ q (some (H q)),?_,?_⟩
    · rw [roStep_run_fresh _ _ hc,support_map]
      exact ⟨H q,mem_support_uniformSample _,rfl⟩
    · intro k a ha
      by_cases h : k = q
      · subst k
        rw [Function.update_self] at ha
        exact Option.some.inj ha
      rw [Function.update_of_ne h] at ha
      exact ext _ _ ha
  | some a =>
    refine ⟨σ,?_,ext⟩
    rw [Derived.roStep_run_cached _ _ hc,ext q a hc]
    simp

theorem three_extension (q : Fin 3 → Address) (σ : Table) (H : Address → FieldWord)
    (ext : Extends σ H) :
    ∃ τ, (H ∘ q,τ) ∈ support ((simulateQ roImpl (WordReader.collect q)).run σ) := by
  obtain ⟨t₀,ha,h₀⟩ := step_extension σ H ext (q 0)
  obtain ⟨t₁,hb,h₁⟩ := step_extension t₀ H h₀ (q 1)
  obtain ⟨t₂,hc,_⟩ := step_extension t₁ H h₁ (q 2)
  refine ⟨t₂,?_⟩
  rw [WordReader.steps]
  simp only [Star.seqFin,StateT.run_bind,StateT.run_pure,bind_assoc,pure_bind,
    mem_support_bind_iff,support_pure,Set.mem_singleton_iff]
  refine ⟨_,ha,_,hb,_,hc,Prod.ext ?_ rfl⟩
  funext i
  fin_cases i <;> rfl

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (w : Credential) (r : Draw d)
    (start prior : Table)

local notation "Q" => queries p d n hash cyclic w r
local notation "P" => Replay.threeCalls p d n hash cyclic w r
local notation "T" => Replay.trial p d n hash start P 3
local notation "R" => Replay.trial p d n hash prior P 3

theorem forced_reply (i : Fin 3) (a : FieldWord) :
    (∀ y ∈ support T, y.1.1.2 i = a) ↔ start (Q i) = some a := by
  have law := Replay.original_law p d n hash start P 3
    (Replay.three_budget p d n hash cyclic w r)
  have supp := support_eq_of_evalDistEq law
  rw [Replay.three_law,support_map] at supp
  constructor
  · intro forced
    obtain ⟨b,hb⟩ := exists_ne a
    let H : Address → FieldWord := fun j => (start j).getD b
    have ext : Extends start H := by intro j v hj; simp [H,hj]
    obtain ⟨τ,hτ⟩ := three_extension Q start H ext
    have pos : (Replay.respond p d n hash cyclic w r (H ∘ Q),H ∘ Q) ∈
        (fun y => y.1.1) '' support T := by
      rw [supp,mem_support_bind_iff]
      exact ⟨_,hτ,by simp⟩
    obtain ⟨y,hy,eq⟩ := pos
    have hx : H (Q i) = a := (congrArg (fun u : Replay.Decor => u.2 i) eq).symm.trans (forced y hy)
    cases hc : start (Q i) with
    | none => exact (hb (by simpa [H,hc] using hx)).elim
    | some c => exact congrArg some (by simpa [H,hc] using hx)
  · intro cached y hy
    have pos : y.1.1 ∈ (fun u => u.1.1) '' support T := ⟨y,hy,rfl⟩
    rw [supp,mem_support_bind_iff] at pos
    obtain ⟨z,hz,hout⟩ := pos
    rw [support_pure,Set.mem_singleton_iff] at hout
    obtain ⟨cells,old⟩ := WordReader.collect_run_support Q start hz
    rw [hout]
    exact Option.some.inj ((cells i).symm.trans (old _ _ cached))

theorem trial_iff :
    T =ᵈ R ↔ ∀ i, start (Q i) = prior (Q i) := by
  constructor
  · intro law i
    have eq (a : FieldWord) : start (Q i) = some a ↔ prior (Q i) = some a := by
      rw [← forced_reply p d n hash cyclic w r start i a,
        ← forced_reply p d n hash cyclic w r prior i a,support_eq_of_evalDistEq law]
    cases hs : start (Q i) with
    | some a => exact ((eq a).mp hs).symm
    | none =>
      cases ht : prior (Q i) with
      | none => rfl
      | some a => exact (hs.symm.trans ((eq a).mpr ht))
  · intro same
    rw [trial_agree p d n hash cyclic w r start prior same]

theorem trial_fresh_iff :
    T =ᵈ Replay.trial p d n hash (fun _ => none) P 3 ↔
      ∀ i, start (Q i) = none :=
  trial_iff p d n hash cyclic w r start (fun _ => none)


end DeviceBinding.SharpDate.Honest
