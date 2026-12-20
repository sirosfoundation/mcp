-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.BbsSharpHolder
import DeviceBinding.DateRangePort

/-! Honest one-coordinate BBS# extension. The holder starts with a tag and
its holder secret. Only credential validation and scoring use the issuer secret.
The issuer generator and holder generator are separate public inputs. -/

namespace DeviceBinding.SharpDate
open AcceptedTranscript Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Socket.Credential.BbsSharp

structure Parameters where
  issuerBase : BlsG1
  issuer : BlsG1
  holderBase : BlsG1
  constantPoint : BlsG1
  attributeBase : BlsG1
  pg : PedGens BlsG1
  domain : Octets

structure Credential where
  tag : BlsG1
  exponent : BLSScalar
  holder : BLSScalar
  value : BLSScalar

structure Coins where
  r₁ : BLSScalarˣ
  r₂ : BLSScalarˣ
  shift : BLSScalar
  mask : Fin 6 → BLSScalar
  holderMask : BLSScalar

variable (p : Parameters) (w : Credential) (t : Coins)

def numerator : BlsG1 :=
  p.constantPoint + w.holder • p.holderBase + w.value • p.attributeBase

structure Issued (x : BLSScalar) : Prop where
  key : p.issuer = x • p.issuerBase
  issuerBase : p.issuerBase ≠ 0
  holderBase : p.holderBase ≠ 0
  tag : w.tag ≠ 0
  factor : x + w.exponent ≠ 0
  signature : (x + w.exponent) • w.tag = numerator p w

abbrev Public := Statement BLSScalar BlsG1 PluginNonce

def prepare (n : PluginNonce) (rho : BLSScalar) : Public :=
  let A := ((t.r₁ : BLSScalar) * (t.r₂ : BLSScalar)) • w.tag
  let D := (t.r₂ : BLSScalar) • numerator p w
  ⟨p.issuer, n, A, (-w.exponent) • A + (t.r₁ : BLSScalar) • D, D,
    (w.holder + t.shift) • p.holderBase,
    w.value • p.pg.Y0 + rho • p.pg.Y1,
    p.holderBase, p.constantPoint, p.attributeBase, p.pg⟩

def secrets (rho : BLSScalar) : Fin 6 → BLSScalar :=
  ![-w.exponent, (t.r₁ : BLSScalar), (t.r₂ : BLSScalar)⁻¹, -w.value, t.shift, -rho]

variable (n : PluginNonce) (rho : BLSScalar)

theorem represents_honest :
    representation (prepare p w t n rho) (secrets w t rho) =
      target (prepare p w t n rho) := by
  apply (represents _ _).mpr
  constructor
  · rfl
  constructor
  · change p.constantPoint + (w.holder + t.shift) • p.holderBase =
      (t.r₂ : BLSScalar)⁻¹ • ((t.r₂ : BLSScalar) • numerator p w) +
        (-w.value) • p.attributeBase + t.shift • p.holderBase
    rw [inv_smul_smul₀ t.r₂.ne_zero, numerator, add_smul, neg_smul]
    abel
  · change -(w.value • p.pg.Y0 + rho • p.pg.Y1) =
      (-w.value) • p.pg.Y0 + (-rho) • p.pg.Y1
    rw [neg_smul, neg_smul]
    abel

theorem keyed (x : BLSScalar) (h : Issued p w x) :
    let s := prepare p w t n rho
    s.A ≠ 0 ∧ s.D ≠ 0 ∧ s.B = x • s.A := by
  let a := (t.r₁ : BLSScalar) * (t.r₂ : BLSScalar)
  refine ⟨smul_ne_zero (mul_ne_zero t.r₁.ne_zero t.r₂.ne_zero) h.tag,
    smul_ne_zero t.r₂.ne_zero (h.signature ▸ smul_ne_zero h.factor h.tag), ?_⟩
  change (-w.exponent) • (a • w.tag) +
      (t.r₁ : BLSScalar) • ((t.r₂ : BLSScalar) • numerator p w) = x • (a • w.tag)
  rw [← h.signature, smul_smul (t.r₁ : BLSScalar) (t.r₂ : BLSScalar), smul_comm a,
    add_smul, neg_smul]
  abel

end DeviceBinding.SharpDate
