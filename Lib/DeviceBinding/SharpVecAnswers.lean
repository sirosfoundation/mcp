-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecChecked
import DeviceBinding.SharpVecComplete
import DeviceBinding.SharpDateNativeTest
import DeviceBinding.SharpHonestReaders

/-! Exact public reading on compatible honest responses from the same
wallet tape. The vector position is resolved before the native DATE
reader sees a single commitment. No uniqueness of openings is needed. -/

namespace DeviceBinding.SharpVec.Honest
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
open Socket.Credential.BbsSharp (holderRead)

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable {L N D : ℕ}

theorem read_response (v m : Secrets BLSScalar L N) (c c' : BLSScalar)
    (diff : c ≠ c') :
    read (honestProof v m c) (honestProof v m c') = v := by
  change (c - c')⁻¹ • ((m + c • v) - (m + c' • v)) = v
  rw [add_sub_add_left_eq_sub,← sub_smul,inv_smul_smul₀ (sub_ne_zero.mpr diff)]

variable (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Credential L) (r : Draw p) (x : BLSScalar) (ready : Ready p w x)

local notation "F" => prepared p n hash w r
local notation "A" => answer p n hash cyclic w r

include ready

theorem exact_date (a b : Replay.Words)
    (compatible : (p.date.fs p.bases.pg).TranscriptPair (F).dateView
      (A (a 0) (a 1) (a 2)).date (A (b 0) (b 1) (b 2)).date) :
    p.date.extract p.bases.pg (F).dateView
      (A (a 0) (a 1) (a 2)).date (A (b 0) (b 1) (b 2)).date =
        .inl ([opening p w r],((opening p w r).1.val,(opening p w r).2)) := by
  have ne : scalarAnswer (a 2) ≠ scalarAnswer (b 2) := by
    intro eq
    exact compatible.2.2.2 (congrArg ZMod.val eq)
  let d : DateRangePortConfig 1 :=
    ⟨p.date.context,0,p.date.lo,p.date.hi,p.date.interval,p.date.bounds⟩
  exact (SharpDate.honest_reader d p.bases.pg (F).dateView cyclic (opening p w r) r.tape
    (a 2) (b 2) ne rfl ready.lower ready.upper).2

theorem exact_answers (go : keep p w r.t r.rho = true)
    (o : Packet L N D) (s : Siblings L N) (a b : Replay.Words)
    (ho : o = A (a 0) (a 1) (a 2))
    (hh : s.holder = (A (b 0) (b 1) (b 2)).holder)
    (hv : s.validity = (A (b 0) (b 1) (b 2)).validity)
    (hd : s.date = (A (b 0) (b 1) (b 2)).date)
    (pairs : Native p n hash o s) :
    Keyed.Valid p n hash o s x w r.rho ∧
      Keyed.report p n hash o s = .credential w r.rho := by
  have accepted : Replay.Accepted p n hash x (o,a) := by
    subst o
    exact complete p n hash cyclic w r (Replay.oracle (A (a 0) (a 1) (a 2),a)) x ready go
  have nz : p.bases.pg.Y1 ≠ 0 := by
    intro eq
    apply (one_ne_zero : (1 : BLSScalar) ≠ 0)
    apply cyclic.injective
    simp [eq]
  have holds := Keyed.report_checked p n hash o s x a accepted pairs nz
  have v : read o.validity s.validity = secrets w r.t r.rho := by
    have pair := pairs.validity
    rw [ho,hv] at pair ⊢
    exact read_response _ r.t.mask (scalarAnswer (a 1)) (scalarAnswer (b 1)) pair.2.2.2
  have h : holderRead o.holder s.holder = w.holder + r.t.shift := by
    have pair := pairs.holder
    rw [ho,hh] at pair ⊢
    exact SharpDate.Honest.read_holder _ r.t.holderMask (scalarAnswer (a 0))
      (scalarAnswer (b 0)) pair.2.2.2
  have date : p.date.extract p.bases.pg (front p n hash o.points o.disclosed).dateView
      o.date s.date = .inl ([opening p w r],((opening p w r).1.val,(opening p w r).2)) := by
    have pair := pairs.datePair
    rw [ho,hd] at pair ⊢
    exact exact_date p n hash cyclic w r x ready a b pair
  have tag : ((r.t.r₂ : BLSScalar)⁻¹ / (r.t.r₁ : BLSScalar)) • o.points.A = w.tag := by
    rw [ho]
    change ((r.t.r₂ : BLSScalar)⁻¹ / (r.t.r₁ : BLSScalar)) •
      (((r.t.r₁ : BLSScalar) * (r.t.r₂ : BLSScalar)) • w.tag) = w.tag
    rw [← mul_smul,← mul_assoc,div_mul_cancel₀ _ r.t.r₁.ne_zero,
      inv_mul_cancel₀ r.t.r₂.ne_zero,one_smul]
  have back : Keyed.recovered p n hash o s = w := by
    unfold Keyed.recovered vector authentication
    rw [v,h]
    change Credential.mk (((r.t.r₂ : BLSScalar)⁻¹ / (r.t.r₁ : BLSScalar)) • o.points.A)
      w.exponent (w.holder + r.t.shift - r.t.shift) w.value = w
    rw [tag,add_sub_cancel_right]
  have result : Keyed.report p n hash o s = .credential w r.rho := by
    have h₁ : (read o.validity s.validity).2.1 ≠ 0 := by
      rw [v]
      exact r.t.r₁.ne_zero
    have h₃ : (read o.validity s.validity).2.2.1 ≠ 0 := by
      rw [v]
      exact inv_ne_zero r.t.r₂.ne_zero
    unfold Keyed.report core reader
    rw [ite_eq_right h₁,ite_eq_right h₃,v,date,back]
    change Keyed.compareOpenings p w r.rho (opening p w r) = _
    rw [Keyed.compareOpenings,opening,ite_eq_left rfl]
  rw [result] at holds
  exact ⟨holds,result⟩

end DeviceBinding.SharpVec.Honest
