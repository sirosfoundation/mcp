-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPmReadback

/-! No success conditioning. Early abort makes no queries. A late stop
retains the packet prefix in the internal view and all its writes. -/

namespace DeviceBinding.SharpVec.WithPm.Show
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {L N D k : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)

open Honest OracleComp OracleSpec ENNReal
variable (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Honest.Credential L) (r : Draw p) (mask : Pseudonym.Openings BLSScalar k)

open DatePm
variable [DecidableEq (Address L N D)] (σ : Honest.Table L N D) (τ : Last.Table)
local notation "G" => p.bases.pg
local notation "F" => (prepared p n hash w r)
local notation "S" => (statement p n hash pm w r)
local notation "M" => (openings p pm w r)
local notation "Y" => Privacy.Observation L N D
local notation "Z" => Record L N D k

local notation "ny" => (nym p pm w)
local notation "E" => (display p n hash pm cyclic w σ τ)
variable (x : BLSScalar)

theorem display_support (ok : Valid p pm w x) {z : Z} (hz : z ∈ support E) :
    Preserved σ τ z ∧
    (z.1.2.1 = none → z.1.2.2 = σ) ∧
    (release ny z = none → z.2 = (none,τ)) ∧
    (release ny z ≠ none ↔ Success p n hash pm x ny z) := by
  have back : ∀ a : Z, Success p n hash pm x ny a → release ny a ≠ none := by
    rintro a ⟨o,eq,_⟩ h
    rw [packet,h,Option.map_none] at eq
    cases eq
  simp only [display,mem_support_bind_iff] at hz
  obtain ⟨t,_,y,hy,hz⟩ := hz
  obtain ⟨prior,_,act⟩ := Honest.read_support p n hash cyclic w t σ hy
  by_cases go : keep p w t.t t.rho = true
  · rw [ite_eq_left go] at act
    have old := act.2 _ (Honest.total_extends _)
    rw [next,ite_eq_left (show y.1.isSome = true by rw [old]; rfl)] at hz
    simp only [Last.real,map_eq_bind_pure_comp,mem_support_bind_iff,support_pure,Set.mem_singleton_iff,Function.comp_apply] at hz
    obtain ⟨b,⟨m,_,hb⟩,rfl⟩ := hz
    obtain ⟨saved,_,law⟩ := Last.support_step _ _ _ _ _ _ hb
    refine ⟨?_,fun h => (Option.some_ne_none _ (old.symm.trans h)).elim,?_,⟨?_,back _⟩⟩
    · intro j
      cases j with
      | inl a => exact saved a
      | inr i => exact prior i
    · intro stop
      split at law
      · obtain ⟨_,_,give⟩ := law
        simp [release,old,give] at stop
      · exact law
    · intro out
      split at law
      · rename_i h
        exact on_release p n hash pm cyclic w t m σ τ x ok y hy go b hb (decide_eq_true h)
      · subst b
        exact (out (by simp [release,old])).elim
  · rw [ite_eq_right go] at act
    subst y
    change z ∈ support (pure ((prepared p n hash w t,none,σ),none,τ) : ProbComp Z) at hz
    rw [support_pure,Set.mem_singleton_iff] at hz
    subst z
    refine ⟨?_,fun _ => rfl,fun _ => rfl,⟨fun h => (h rfl).elim,back _⟩⟩
    intro j
    cases j <;> exact fun _ h => h

end DeviceBinding.SharpVec.WithPm.Show
