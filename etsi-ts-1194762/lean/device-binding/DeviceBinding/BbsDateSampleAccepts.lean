-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.BbsDateSampleRun
import DeviceBinding.BbsDateSampleLayout

/-! # The real BBS and DATE table observed by the simulated attempt

Every successful packet is verified at exactly its retained words.
The claim applies from every initial table. Freshness is used separately
for the probability of rejection and the exact simulation theorem. -/

namespace DeviceBinding.BbsDate.Config.Single
open AcceptedTranscript AcceptedTranscript.G2 Star Socket BbsVectorPrivacy
open OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {N L U : ℕ} {Msg : Type} {C : Config L N Msg} (p : C.Single U)
  (w : Witness BLSScalar BlsG1 U N)
local notation "Tape" => AttemptTape BLSScalar U N
local notation "Board" => PSDate.Privacy.Board C.date


variable (reg : p.Registered) {x : BLSScalar} (ok : p.Admitted w x)

theorem ordered (r : Nonzero BLSScalar × Nonzero BLSScalar) (m : Masks BLSScalar U N) (t : Board) :
    (p.prepare w reg ok r m t).queries 0 = p.scalarKey (first p.stmt w r m) ∧
    (p.prepare w reg ok r m t).queries 1 = p.dateAddress w t := ⟨rfl,rfl⟩

open Classical in
theorem prepared_output (r : Nonzero BLSScalar × Nonzero BLSScalar) (m : Masks BLSScalar U N)
    (t : Board) (b d : FieldWord) :
    (p.prepare w reg ok r m t).emit b d =
      (if ValidResponse p.stmt (first p.stmt w r m) (scalarAnswer b)
        (respond w r (scalarAnswer b) m) then
          some (p.pack (first p.stmt w r m) (respond w r (scalarAnswer b) m) b
            (p.dateAnswer w t d)) else none) := by
  rfl

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (pair : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
local notation "S" => setting (C.ports pair) C.check

include reg ok in
theorem run_support (σ : Table) {z : Output L N Msg × Table}
    (h : z ∈ support (p.run w σ)) :
    (∀ j a, σ j = some a → z.2 j = some a) ∧
    ∀ o, z.1 = some o →
      (S).accepts o o.2 = true ∧
      (∀ i, z.2 ((S).hashOf i o) = some (o.2 i)) ∧
      ∀ j, j ≠ (S).hashOf 0 o → j ≠ (S).hashOf 1 o → z.2 j = σ j := by
  classical
  simp only [run,mem_support_bind_iff] at h
  obtain ⟨u,_,t,_,h⟩ := h
  by_cases nz : u.1.1 ≠ 0 ∧ u.1.2 ≠ 0
  · let r : Nonzero BLSScalar × Nonzero BLSScalar := (⟨u.1.1,nz.1⟩,⟨u.1.2,nz.2⟩)
    let v := p.prepare w reg ok r u.2 t
    simp only [play,dite_eq_left nz,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
    obtain ⟨⟨b,t₁⟩,hb,⟨d,t₂⟩,hd,hz⟩ := h
    have out : z = (v.emit b d,t₂) := by
      unfold v
      rw [prepared_output]
      exact hz
    obtain ⟨bc,hbc,hbu⟩ := Prepared.readCell _ _ hb
    obtain ⟨dc,hdc,hdu⟩ := Prepared.readCell _ _ hd
    rw [out]
    refine ⟨fun j a ha => hdc j a (hbc j a ha),fun o ho => ?_⟩
    obtain ⟨acc,words,read⟩ := v.emit_ok pair b d ho
    refine ⟨acc,fun i => ?_,fun j h₁ h₂ => ?_⟩
    · rw [read i,words]
      fin_cases i
      · exact hdc _ _ bc
      · exact dc
    · rw [read] at h₁ h₂
      exact (hdu _ h₂).trans (hbu _ h₁)
  · simp only [play,dite_eq_right nz,support_pure,Set.mem_singleton_iff] at h
    subst z
    exact ⟨fun _ _ h => h,fun _ e => nomatch e⟩

end DeviceBinding.BbsDate.Config.Single
