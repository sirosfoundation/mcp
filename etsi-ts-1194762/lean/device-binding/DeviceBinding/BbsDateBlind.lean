-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.BbsDateSampleAccepts

/-! # Preparing every commitment from fresh independent blindings

The public vector can be sampled using only the second generator.
The issuer-signed point does not change when commitments change.
The disposition of identity commitments is a separate public check. -/

namespace DeviceBinding.BbsDate.Config.Single
open AcceptedTranscript AcceptedTranscript.G2 Star Socket BbsVectorPrivacy
open OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {N L U : ℕ} {Msg : Type} {C : Config L N Msg} (p : C.Single U)
    (w : Witness BLSScalar BlsG1 U N)
abbrev Coins (N : ℕ) := Fin N → BLSScalar
abbrev Points (N : ℕ) := Fin N → BlsG1

def install (v : Points N) : C.Single U :=
  {p with stmt := {p.stmt with commitments := v}}

def actual (r : Coins N) : Points N := fun i =>
  w.messages (p.stmt.indices i) • C.pg.Y0 + r i • C.pg.Y1

def dummy (r : Coins N) : Points N := fun i => r i • C.pg.Y1

def opened (r : Coins N) : Witness BLSScalar BlsG1 U N :=
  {w with openings := r}

structure Eligible (x : BLSScalar) : Prop where
  issued : Issued p.stmt x w
  pedersen : C.pg = p.stmt.pedersen
  lo : C.date.lo ≤ (p.op w).1.val
  hi : (p.op w).1.val ≤ C.date.hi

theorem reblind (x : BLSScalar) (ok : p.Eligible w x) (r : Coins N) :
    (p.install (p.actual w r)).Admitted (opened w r) x := by
  refine ⟨⟨?_,?_⟩,ok.pedersen,ok.lo,ok.hi⟩
  · have h := ok.issued
    exact ⟨h.A_nonzero,h.e_nonzero,h.x_nonzero,h.signed_nonzero,h.signature,h.issuer⟩
  · intro j
    change Opens p.stmt.pedersen (p.actual w r j)
      (w.messages (p.stmt.indices j),r j)
    rw [← ok.pedersen]
    rfl

theorem commitment_hiding : (p.actual w <$> ($ᵗ (Coins N))) =ᵈ (dummy (C := C) <$> ($ᵗ (Coins N))) := by
  classical
  let T := Equiv.ofBijective (fun a : BLSScalar => a • C.pg.Y1) p.cyclic
  let shift : Coins N ≃ Coins N := Equiv.piCongrRight fun i =>
    Equiv.addLeft (T.symm (w.messages (p.stmt.indices i) • C.pg.Y0))
  have same : p.actual w = dummy (C := C) ∘ shift := by
    funext r i
    change w.messages (p.stmt.indices i) • C.pg.Y0 + r i • C.pg.Y1 =
      (T.symm (w.messages (p.stmt.indices i) • C.pg.Y0) + r i) • C.pg.Y1
    rw [add_smul]
    exact congrArg (· + r i • C.pg.Y1) (T.apply_symm_apply _).symm
  have law := (SampleableType.map_uniformSample_evalDistEq_of_bijective shift.bijective).map
    (dummy (C := C))
  rw [same]
  simpa only [Functor.map_map,Function.comp_def] using law

theorem actual_at (r t : Coins N) (i : Fin N)
    (h : p.actual w r i = p.actual w t i) : r i = t i :=
  p.cyclic.injective (add_left_cancel h)

end DeviceBinding.BbsDate.Config.Single
