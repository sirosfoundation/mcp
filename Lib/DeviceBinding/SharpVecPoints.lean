-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpVecBlinding

/-! Public sampling of the blinded points. The two nonzero coordinates
of the signed inputs occur only in the proof. Neither an issuer scalar
nor a credential is supplied to the public distribution. -/

namespace DeviceBinding.SharpVec.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {L N D : ℕ} (b : Bases BlsG1 L) (issuer : BlsG1)

def publicPoints (rho : Fin N → BLSScalar) (shift : BLSScalar) (d a : BLSScalarˣ) :
    Points BlsG1 N :=
  ⟨(a : BLSScalar) • b.issuerBase,(a : BLSScalar) • issuer,
   (d : BLSScalar) • b.issuerBase,shift • b.holderBase,zeroCommitments b rho⟩

noncomputable local instance : SampleableType BLSScalarˣ := SampleableType.ofFintype _

noncomputable def samplePoints (N : ℕ) : ProbComp (Points BlsG1 N) := do
  let rho ← $ᵗ (Fin N → BLSScalar)
  let shift ← $ᵗ BLSScalar
  let d ← $ᵗ BLSScalarˣ
  let a ← $ᵗ BLSScalarˣ
  pure (publicPoints b issuer rho shift d a)

variable (layout : Layout L N D) (value : Fin L → BLSScalar)
    (holder x : BLSScalar) (tag numerator : BlsG1)

def keyedPoints (rho : Fin N → BLSScalar) (shift : BLSScalar) (r₁ r₂ : BLSScalarˣ) :
    Points BlsG1 N :=
  let A := ((r₁ : BLSScalar) * (r₂ : BLSScalar)) • tag
  ⟨A,x • A,(r₂ : BLSScalar) • numerator,(holder + shift) • b.holderBase,
    commits b layout value rho⟩

theorem point_identity (key : issuer = x • b.issuerBase)
    (delta : Fin N → BLSScalar) (u v : BLSScalarˣ)
    (hc : ∀ rho, commits b layout value rho = zeroCommitments b (delta + rho))
    (hu : (u : BLSScalar) • b.issuerBase = tag)
    (hv : (v : BLSScalar) • b.issuerBase = numerator)
    (rho : Fin N → BLSScalar) (shift : BLSScalar) (r₁ r₂ : BLSScalarˣ) :
    keyedPoints b layout value holder x tag numerator rho shift r₁ r₂ =
      publicPoints b issuer (delta + rho) (holder + shift) (r₂ * v) (r₁ * (r₂ * u)) := by
  have ha : ((r₁ * (r₂ * u) : BLSScalarˣ) : BLSScalar) • b.issuerBase =
      ((r₁ : BLSScalar) * (r₂ : BLSScalar)) • tag := by
    rw [Units.val_mul,Units.val_mul,← mul_assoc,mul_smul,hu]
  have hb : ((r₁ * (r₂ * u) : BLSScalarˣ) : BLSScalar) • issuer =
      x • (((r₁ : BLSScalar) * (r₂ : BLSScalar)) • tag) := by
    rw [key,smul_comm,ha]
  have hd : ((r₂ * v : BLSScalarˣ) : BLSScalar) • b.issuerBase = (r₂ : BLSScalar) • numerator := by
    rw [Units.val_mul,mul_smul,hv]
  simp only [keyedPoints,publicPoints,ha,hb,hd,hc]

theorem keyed_law {Ω : Type} (key : issuer = x • b.issuerBase)
    (span : Function.Surjective (fun z : BLSScalar => z • b.pg.Y1))
    (base : b.issuerBase ≠ 0) (ht : tag ≠ 0) (hn : numerator ≠ 0)
    (k : Points BlsG1 N → ProbComp Ω) :
    (do
      let rho ← $ᵗ (Fin N → BLSScalar)
      let shift ← $ᵗ BLSScalar
      let r₁ ← $ᵗ BLSScalarˣ
      let r₂ ← $ᵗ BLSScalarˣ
      k (keyedPoints b layout value holder x tag numerator rho shift r₁ r₂)) =ᵈ
      (samplePoints b issuer N >>= k) := by
  obtain ⟨delta,hc⟩ := commit_translation b layout value span
  obtain ⟨u,hu⟩ := nonzero_coord b span base tag ht
  obtain ⟨v,hv⟩ := nonzero_coord b span base numerator hn
  simp only [samplePoints,bind_assoc,pure_bind]
  refine EvalDistEq.trans ?_ (PS.uniform_bind (Equiv.addLeft delta) (fun rho => do
    let shift ← $ᵗ BLSScalar
    let d ← $ᵗ BLSScalarˣ
    let a ← $ᵗ BLSScalarˣ
    k (publicPoints b issuer rho shift d a)))
  apply EvalDistEq.bind_right
  intro rho
  refine EvalDistEq.trans ?_ (PS.uniform_bind (Equiv.addLeft holder) (fun shift => do
    let d ← $ᵗ BLSScalarˣ
    let a ← $ᵗ BLSScalarˣ
    k (publicPoints b issuer (delta + rho) shift d a)))
  apply EvalDistEq.bind_right
  intro shift
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.trans ?_ (PS.uniform_bind (Equiv.mulRight v) (fun d => do
    let a ← $ᵗ BLSScalarˣ
    k (publicPoints b issuer (delta + rho) (holder + shift) d a)))
  apply EvalDistEq.bind_right
  intro r₂
  simp only [point_identity b issuer layout value holder x tag numerator key delta u v hc hu hv]
  exact PS.uniform_bind (Equiv.mulRight (r₂ * u))
    (fun a => k (publicPoints b issuer (delta + rho) (holder + shift) (r₂ * v) a))

end DeviceBinding.SharpVec.Privacy
