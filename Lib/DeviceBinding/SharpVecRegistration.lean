-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecForward

/-! A typed registration chosen before key generation. The public
issuer point determines the domain and constant point. Admission and
encoding can depend on all public parameters. No signer exponent is
passed to any of these functions. The exponent in the output of the
experiment is for challenger scoring only. -/

namespace DeviceBinding.SharpVec.Honest.Online
open Socket.Credential.SharpVec
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

structure Registration (L N D : ℕ) (Raw : Type) where
  issuerBase : BlsG1
  holderBase : BlsG1
  attributeBase : Fin L → BlsG1
  layout : BlsG1 → Layout L N D
  date : BlsG1 → DateRangePortConfig N
  pg : PedGens BlsG1
  constantPoint : BlsG1 → BlsG1
  domain : BlsG1 → Octets
  policy : Config L N D → Policy L Raw
  issuer_ne : issuerBase ≠ 0
  holder_ne : holderBase ≠ 0
  distinct : issuerBase ≠ holderBase
  cyclic : Function.Bijective (fun r : BLSScalar => r • pg.Y1)

noncomputable local instance : SampleableType BLSScalarˣ := SampleableType.ofFintype _

noncomputable def keys : ProbComp BLSScalarˣ := $ᵗ BLSScalarˣ

namespace Registration

variable {L N D : ℕ} {Raw Out : Type} (R : Registration L N D Raw)

def forIssuer (pk : BlsG1) : Config L N D :=
  ⟨⟨R.issuerBase,R.holderBase,R.constantPoint pk,R.attributeBase,R.pg⟩,pk,R.layout pk,R.date pk,R.domain pk⟩

def parameters (key : BLSScalarˣ) : Config L N D :=
  R.forIssuer ((key : BLSScalar) • R.issuerBase)

theorem setup (key : BLSScalarˣ) : Setup (R.parameters key) (key : BLSScalar) :=
  ⟨rfl,R.issuer_ne,R.holder_ne,R.distinct,key.ne_zero⟩

theorem issuer_nonzero (key : BLSScalarˣ) : (R.parameters key).issuer ≠ 0 :=
  smul_ne_zero key.ne_zero R.issuer_ne

theorem changed_issuer :
    Function.Injective (fun key => (R.parameters key).issuer) := by
  intro i j h
  change (i : BLSScalar) • R.issuerBase = (j : BLSScalar) • R.issuerBase at h
  apply Units.ext
  by_contra ne
  exact smul_ne_zero (sub_ne_zero.mpr ne) R.issuer_ne (by rw [sub_smul,h,sub_self])

def Installed (p : Config L N D) : Prop :=
  p = R.forIssuer p.issuer ∧ p.issuer ≠ 0

theorem installed (key : BLSScalarˣ) : R.Installed (R.parameters key) :=
  ⟨rfl,R.issuer_nonzero key⟩

/-- Public coverage quantifies exactly over registrations reachable by
this key sampler. The existence proof is not an efficient inversion map. -/
theorem installed_iff (p : Config L N D) :
    R.Installed p ↔ ∃ key ∈ support keys, p = R.parameters key := by
  constructor
  · rintro ⟨eq,nz⟩
    obtain ⟨a,ha⟩ := R.cyclic.surjective R.issuerBase
    obtain ⟨b,hb⟩ := R.cyclic.surjective p.issuer
    change a • R.pg.Y1 = R.issuerBase at ha
    change b • R.pg.Y1 = p.issuer at hb
    have na : a ≠ 0 := fun h => R.issuer_ne (by rw [← ha,h,zero_smul])
    have nb : b ≠ 0 := fun h => nz (by rw [← hb,h,zero_smul])
    let key := Units.mk0 (b / a) (div_ne_zero nb na)
    refine ⟨key,mem_support_uniformSample _,eq.trans (congrArg R.forIssuer ?_)⟩
    change p.issuer = (b / a) • R.issuerBase
    rw [← ha,← mul_smul,div_mul_cancel₀ _ na,hb]
  · rintro ⟨key,_,rfl⟩
    exact R.installed key

/-- The caller is fixed before sampling. The return value and the ordered
successful log remain paired with their own issuer in the scoring law. -/
noncomputable def sampled (attack : Config L N D → OracleComp (SignerSpec L Raw) Out) :
    ProbComp (BLSScalarˣ × Out × Log L Raw) := do
  let key ← keys
  let p := R.parameters key
  Prod.mk key <$> challenge p key (R.policy p) attack

theorem blinding_nonzero (key : BLSScalarˣ) : (R.parameters key).bases.pg.Y1 ≠ 0 := by
  change R.pg.Y1 ≠ 0
  intro z
  have eq : (1 : BLSScalar) • R.pg.Y1 = (0 : BLSScalar) • R.pg.Y1 := by rw [z,smul_zero,smul_zero]
  exact one_ne_zero (R.cyclic.injective eq)

end Registration
end DeviceBinding.SharpVec.Honest.Online
