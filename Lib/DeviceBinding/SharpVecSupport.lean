-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecComplete

/-! Completeness against an arbitrary initial cache. All old entries
survive. A guard stop leaves the cache unchanged. Every release records
the three queries reconstructed from the packet and verifies against
every total extension of the returned cache. -/

namespace DeviceBinding.SharpVec.Honest
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec
open PSDate.Config (step_data)

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {L N D : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Credential L) (x : BLSScalar) (r : Draw p)

def Extends (final : Table L N D) (H : Address L N D → FieldWord) : Prop :=
  ∀ j a, final j = some a → H j = a

def total (final : Table L N D) (j : Address L N D) : FieldWord := (final j).getD 0

theorem total_extends (final : Table L N D) : Extends final (total final) := by
  intro j a h
  simp only [total,h,Option.getD_some]

def Accepted (z : Result L N D) : Prop :=
  ∃ o, z.1 = some o ∧
    (∀ i, ∃ a, z.2 (readQueries p n hash o i) = some a) ∧
    ∀ H, Extends z.2 H → verify p n hash H x o = true

def Preserves (start final : Table L N D) : Prop :=
  ∀ j a, start j = some a → final j = some a

local notation "Q" => queries p n hash cyclic w r
local notation "A" => answer p n hash cyclic w r
local notation "W" => wallet p n hash cyclic w r

variable [DecidableEq (Address L N D)] (start : Table L N D)

theorem read_support {z : Result L N D}
    (hz : z ∈ support (readPacket p n hash cyclic w start r)) :
    Preserves start z.2 ∧
    (∀ j, j ≠ Q 0 → j ≠ Q 1 → j ≠ Q 2 → z.2 j = start j) ∧
    (if keep p w r.t r.rho then
      (∀ i, ∃ a, z.2 (Q i) = some a) ∧
      ∀ H, Extends z.2 H → z.1 = some (W H)
    else z = (none,start)) := by
  unfold readPacket at hz
  split at hz
  · rename_i h
    rw [ite_eq_left h]
    simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
    obtain ⟨⟨a,u⟩,ha,⟨b,v⟩,hb,⟨c,y⟩,hc,rfl⟩ := hz
    obtain ⟨ac,hac,hau⟩ := step_data _ _ ha
    obtain ⟨bc,hbc,hbu⟩ := step_data _ _ hb
    obtain ⟨cc,hcc,hcu⟩ := step_data _ _ hc
    have q₀ : y (Q 0) = some a := hcc _ _ (hbc _ _ ac)
    have q₁ : y (Q 1) = some b := hcc _ _ bc
    refine ⟨fun j t ht => hcc j t (hbc j t (hac j t ht)),
      fun j hn hm hk => (hcu j hk).trans ((hbu j hm).trans (hau j hn)),?_,?_⟩
    · intro i
      fin_cases i
      · exact ⟨a,q₀⟩
      · exact ⟨b,q₁⟩
      · exact ⟨c,cc⟩
    · intro H hh
      change some (A a b c) = some (W H)
      rw [wallet,hh _ _ q₀,hh _ _ q₁,hh _ _ cc]
  · rename_i h
    rw [support_pure,Set.mem_singleton_iff] at hz
    rw [ite_eq_right h,hz]
    exact ⟨fun _ _ ha => ha,fun _ _ _ _ => rfl,rfl⟩

theorem succeeds_iff (ok : Ready p w x) {z : Result L N D}
    (hz : z ∈ support (readPacket p n hash cyclic w start r)) :
    Accepted p n hash x z ↔ keep p w r.t r.rho = true := by
  have act := (read_support p n hash cyclic w r start hz).2.2
  split at act
  · rename_i h
    obtain ⟨cached,out⟩ := act
    refine ⟨fun _ => h,fun _ => ⟨_,out _ (total_extends z.2),?_,?_⟩⟩
    · rw [wallet,readback p n hash cyclic w r]
      exact cached
    · intro H hh
      have eq := Option.some.inj ((out _ (total_extends z.2)).symm.trans (out H hh))
      rw [eq]
      exact complete p n hash cyclic w r H x ok h
  · rename_i h
    rw [act]
    exact ⟨fun ⟨o,ho,_⟩ => False.elim (Option.some_ne_none o ho.symm),fun g => (h g).elim⟩

theorem release_iff (ok : Ready p w x) {z : Result L N D}
    (hz : z ∈ support (threeRead p n hash cyclic w start)) :
    Preserves start z.2 ∧ (z.1 ≠ none ↔ Accepted p n hash x z) ∧
      (z.1 = none → z.2 = start) := by
  rw [threeRead,mem_support_bind_iff] at hz
  obtain ⟨t,_,hz⟩ := hz
  obtain ⟨pre,_,act⟩ := read_support p n hash cyclic w t start hz
  rw [succeeds_iff p n hash cyclic w x t start ok hz]
  refine ⟨pre,?_⟩
  split at act
  · rename_i h
    rw [act.2 _ (total_extends z.2)]
    simp [h]
  · rename_i h
    rw [act]
    simp [h]

end DeviceBinding.SharpVec.Honest
