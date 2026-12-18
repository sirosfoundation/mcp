-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.SharpVecTypes
import DeviceBinding.SharpDateCall

/-! Keyed vector issuance. The issuer receives the public holder point
and the entire encoded vector. Only the holder supplies its scalar
when building a presentation from the returned tag and exponent. -/

namespace DeviceBinding.SharpVec.Honest
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec (Bases Layout Points Secrets signedPoint commits)

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

abbrev Input (L : ℕ) := BlsG1 × (Fin L → BLSScalar)
abbrev Signature := BlsG1 × BLSScalar

structure Credential (L : ℕ) where
  tag : BlsG1
  exponent : BLSScalar
  holder : BLSScalar
  value : Fin L → BLSScalar

structure Coins (L N : ℕ) where
  r₁ : BLSScalarˣ
  r₂ : BLSScalarˣ
  shift : BLSScalar
  mask : Secrets BLSScalar L N
  holderMask : BLSScalar

variable {L N D : ℕ} (b : Bases BlsG1 L) (x : BLSScalar) (u : Input L) (e : BLSScalar)

def sign : Option Signature :=
  if x + e = 0 ∨ signedPoint b u.1 u.2 = 0 then none
  else some ((x + e)⁻¹ • signedPoint b u.1 u.2,e)

def credential (h : BLSScalar) (v : Input L) (σ : Signature) : Credential L :=
  ⟨σ.1,σ.2,h,v.2⟩

theorem refused :
    sign b x u e = none ↔ x + e = 0 ∨ signedPoint b u.1 u.2 = 0 := by
  unfold sign
  split <;> simp_all

theorem signed {σ : Signature} (ok : sign b x u e = some σ) :
    σ.2 = e ∧ σ.1 ≠ 0 ∧ x + σ.2 ≠ 0 ∧
      (x + σ.2) • σ.1 = signedPoint b u.1 u.2 := by
  unfold sign at ok
  split at ok
  · contradiction
  · rename_i h
    obtain ⟨den,num⟩ := not_or.mp h
    cases ok
    exact ⟨rfl,smul_ne_zero (inv_ne_zero den) num,den,smul_inv_smul₀ den _⟩

variable (layout : Layout L N D) (w : Credential L) (t : Coins L N)
    (rho : Fin N → BLSScalar)

def numerator : BlsG1 := signedPoint b (w.holder • b.holderBase) w.value

structure Issued (key : BLSScalar) : Prop where
  tag : w.tag ≠ 0
  factor : key + w.exponent ≠ 0
  signature : (key + w.exponent) • w.tag = numerator b w

theorem issued (h : BLSScalar) (point : u.1 = h • b.holderBase)
    {σ : Signature} (ok : sign b x u e = some σ) :
    Issued b (credential h u σ) x := by
  obtain ⟨_,tag,den,sig⟩ := signed b x u e ok
  rw [point] at sig
  exact ⟨tag,den,sig⟩

def walletPoints : Points BlsG1 N :=
  let A := ((t.r₁ : BLSScalar) * (t.r₂ : BLSScalar)) • w.tag
  let Q := (t.r₂ : BLSScalar) • numerator b w
  ⟨A,(-w.exponent) • A + (t.r₁ : BLSScalar) • Q,Q,
    (w.holder + t.shift) • b.holderBase,commits b layout w.value rho⟩

def secrets : Secrets BLSScalar L N :=
  (w.exponent,(t.r₁ : BLSScalar),(t.r₂ : BLSScalar)⁻¹,t.shift,w.value,rho)

theorem keyed (ok : Issued b w x) :
    let v := walletPoints b layout w t rho
    v.A ≠ 0 ∧ v.D ≠ 0 ∧ v.B = x • v.A := by
  let a := (t.r₁ : BLSScalar) * (t.r₂ : BLSScalar)
  refine ⟨smul_ne_zero (mul_ne_zero t.r₁.ne_zero t.r₂.ne_zero) ok.tag,
    smul_ne_zero t.r₂.ne_zero (ok.signature ▸ smul_ne_zero ok.factor ok.tag),?_⟩
  change (-w.exponent) • (a • w.tag) +
      (t.r₁ : BLSScalar) • ((t.r₂ : BLSScalar) • numerator b w) = x • (a • w.tag)
  rw [← ok.signature,smul_smul (t.r₁ : BLSScalar) (t.r₂ : BLSScalar),smul_comm a,
    add_smul,neg_smul]
  abel

end DeviceBinding.SharpVec.Honest
