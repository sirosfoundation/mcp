-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpDateWallet
import DeviceBinding.TaggedDate

/-! The public point distribution of the typed BBS# extension.
This is before the zero tests. In the proof only, change coordinates to
the issuer generator. The simulator samples the pair (a G, a X) with X
the public issuer point, and samples D independently. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable (p : Parameters) (n : PluginNonce) (w : Credential)
   (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
   {x : BLSScalar}

/-- The public transformation uses only the supplied points. -/
def publicPoints (rho shift : BLSScalar) (d a : BLSScalarˣ) : Points :=
  ⟨(a : BLSScalar) • p.issuerBase,(a : BLSScalar) • p.issuer,
   (d : BLSScalar) • p.issuerBase, shift • p.holderBase, rho • p.pg.Y1⟩

def blank (shift : BLSScalar) (r₁ r₂ : BLSScalarˣ) : Coins :=
  ⟨r₁,r₂,shift,0,0⟩

include cyclic in
theorem coordinates (h : Issued p w x) :
    ∃ (gamma : BLSScalar) (u v : BLSScalarˣ),
      gamma • p.pg.Y1 = w.value • p.pg.Y0 ∧
      (u : BLSScalar) • p.issuerBase = w.tag ∧
      (v : BLSScalar) • p.issuerBase = numerator p w := by
  obtain ⟨gamma, hg⟩ := cyclic.2 (w.value • p.pg.Y0)
  obtain ⟨i, hi⟩ := cyclic.2 p.issuerBase
  obtain ⟨t, ht⟩ := cyclic.2 w.tag
  change i • p.pg.Y1 = p.issuerBase at hi
  change t • p.pg.Y1 = w.tag at ht
  have ni : i ≠ 0 := by
    intro e
    exact h.issuerBase (by rw [← hi,e,zero_smul])
  have nt : t ≠ 0 := by
    intro e
    exact h.tag (by rw [← ht,e,zero_smul])
  let u := Units.mk0 (t * i⁻¹) (mul_ne_zero nt (inv_ne_zero ni))
  have U : (u : BLSScalar) • p.issuerBase = w.tag := by
    change (t * i⁻¹) • p.issuerBase = w.tag
    rw [← hi,mul_smul,inv_smul_smul₀ ni,ht]
  exact ⟨gamma,u,Units.mk0 (x + w.exponent) h.factor * u,hg,U,by
    rw [Units.val_mul,Units.val_mk0,mul_smul,U,h.signature]⟩

theorem point_identity (h : Issued p w x) (gamma : BLSScalar) (u v : BLSScalarˣ)
    (hg : gamma • p.pg.Y1 = w.value • p.pg.Y0)
    (hu : (u : BLSScalar) • p.issuerBase = w.tag)
    (hv : (v : BLSScalar) • p.issuerBase = numerator p w)
    (rho shift : BLSScalar) (r₁ r₂ : BLSScalarˣ) :
    walletPoints p n w (blank shift r₁ r₂) rho =
      publicPoints p (gamma + rho) (w.holder + shift) (r₂ * v) (r₁ * (r₂ * u)) := by
  let t := blank shift r₁ r₂
  let s := prepare p w t n rho
  have A : ((r₁ * (r₂ * u) : BLSScalarˣ) : BLSScalar) • p.issuerBase = s.A := by
    rw [Units.val_mul,Units.val_mul,← mul_assoc,mul_smul,hu]
    rfl
  have B : ((r₁ * (r₂ * u) : BLSScalarˣ) : BLSScalar) • p.issuer = s.B := by
    rw [h.key,smul_comm,A]
    exact (keyed p w t n rho x h).2.2.symm
  have D : ((r₂ * v : BLSScalarˣ) : BLSScalar) • p.issuerBase = s.D := by
    rw [Units.val_mul,mul_smul,hv]
    rfl
  unfold publicPoints
  rw [A,B,D,add_smul gamma,hg]
  rfl

noncomputable local instance : SampleableType BLSScalarˣ := SampleableType.ofFintype _

noncomputable def samplePoints : ProbComp Points := do
  let rho ← $ᵗ BLSScalar
  let shift ← $ᵗ BLSScalar
  let d ← $ᵗ BLSScalarˣ
  let a ← $ᵗ BLSScalarˣ
  pure (publicPoints p rho shift d a)

include cyclic in
theorem points_law {Ω : Type} (h : Issued p w x) (k : Points → ProbComp Ω) :
    (do
      let rho ← $ᵗ BLSScalar
      let shift ← $ᵗ BLSScalar
      let r₁ ← $ᵗ BLSScalarˣ
      let r₂ ← $ᵗ BLSScalarˣ
      k (walletPoints p n w (blank shift r₁ r₂) rho)) =ᵈ (samplePoints p >>= k) := by
  obtain ⟨gamma,u,v,hg,hu,hv⟩ := coordinates p w cyclic h
  simp only [samplePoints,bind_assoc,pure_bind]
  refine EvalDistEq.trans ?_ (PS.uniform_bind (Equiv.addLeft gamma) (fun rho => do
    let shift ← $ᵗ BLSScalar
    let d ← $ᵗ BLSScalarˣ
    let a ← $ᵗ BLSScalarˣ
    k (publicPoints p rho shift d a)))
  apply EvalDistEq.bind_right
  intro rho
  refine EvalDistEq.trans ?_ (PS.uniform_bind (Equiv.addLeft w.holder) (fun shift => do
    let d ← $ᵗ BLSScalarˣ
    let a ← $ᵗ BLSScalarˣ
    k (publicPoints p (gamma + rho) shift d a)))
  apply EvalDistEq.bind_right
  intro shift
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.trans ?_ (PS.uniform_bind (Equiv.mulRight v) (fun d => do
    let a ← $ᵗ BLSScalarˣ
    k (publicPoints p (gamma + rho) (w.holder + shift) d a)))
  apply EvalDistEq.bind_right
  intro r₂
  simp only [point_identity p n w h gamma u v hg hu hv]
  exact PS.uniform_bind (Equiv.mulRight (r₂ * u))
    (fun a => k (publicPoints p (gamma + rho) (w.holder + shift) (r₂ * v) a))

end DeviceBinding.SharpDate.Privacy
