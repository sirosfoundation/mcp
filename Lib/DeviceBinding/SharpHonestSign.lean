-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpDateWallet

/-! A typed issuer for the single hidden coordinate. The signer takes the
holder's public point and the encoded attribute. It does not take a scalar
opening of that point. A zero denominator or zero numerator is a refusal.
Admission of the raw input is a separate gate. -/

namespace DeviceBinding.SharpDate.Honest
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

abbrev Input := BlsG1 × BLSScalar
abbrev Signature := BlsG1 × BLSScalar

def signedPoint (p : Parameters) (u : Input) : BlsG1 :=
  p.constantPoint + u.1 + u.2 • p.attributeBase

def sign (p : Parameters) (x : BLSScalar) (u : Input) (e : BLSScalar) :
    Option Signature :=
  if x + e = 0 ∨ signedPoint p u = 0 then none
  else some ((x + e)⁻¹ • signedPoint p u,e)

def credential (h : BLSScalar) (u : Input) (σ : Signature) : Credential :=
  ⟨σ.1,σ.2,h,u.2⟩

structure Setup (p : Parameters) (x : BLSScalar) : Prop where
  key : p.issuer = x • p.issuerBase
  issuerBase : p.issuerBase ≠ 0
  holderBase : p.holderBase ≠ 0
  distinct : p.issuerBase ≠ p.holderBase
  issuer : x ≠ 0

variable (p : Parameters) (x : BLSScalar) (u : Input) (e : BLSScalar)

theorem refused :
    sign p x u e = none ↔ x + e = 0 ∨ signedPoint p u = 0 := by
  unfold sign
  split <;> simp_all

theorem signed {σ : Signature} (ok : sign p x u e = some σ) :
    σ.2 = e ∧ σ.1 ≠ 0 ∧ x + σ.2 ≠ 0 ∧
      (x + σ.2) • σ.1 = signedPoint p u := by
  unfold sign at ok
  split at ok
  · contradiction
  · rename_i h
    obtain ⟨factor,num⟩ := not_or.mp h
    cases ok
    exact ⟨rfl,smul_ne_zero (inv_ne_zero factor) num,factor,smul_inv_smul₀ factor _⟩

theorem issued (setup : Setup p x) (h : BLSScalar) (point : u.1 = h • p.holderBase)
    {σ : Signature} (ok : sign p x u e = some σ) :
    Issued p (credential h u σ) x := by
  obtain ⟨_,tag,factor,sig⟩ := signed p x u e ok
  refine ⟨setup.key,setup.issuerBase,setup.holderBase,tag,factor,?_⟩
  unfold signedPoint at sig
  rw [point] at sig
  exact sig

end DeviceBinding.SharpDate.Honest
