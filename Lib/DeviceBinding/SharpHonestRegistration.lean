-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestForward

/-! A typed registration chosen before key generation. The public
issuer point determines the domain and constant point. Admission and
encoding can depend on all public parameters. No signer exponent is
passed to any of these functions. The exponent in the output of the
experiment is for challenger scoring only. -/

namespace DeviceBinding.SharpDate.Honest.Online
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

structure Registration (Raw : Type) where
  issuerBase : BlsG1
  holderBase : BlsG1
  attributeBase : BlsG1
  pg : PedGens BlsG1
  constantPoint : BlsG1 → BlsG1
  domain : BlsG1 → Octets
  policy : Parameters → Policy Raw
  issuer_ne : issuerBase ≠ 0
  holder_ne : holderBase ≠ 0
  distinct : issuerBase ≠ holderBase
  cyclic : Function.Bijective (fun r : BLSScalar => r • pg.Y1)

noncomputable local instance : SampleableType BLSScalarˣ := SampleableType.ofFintype _

noncomputable def keys : ProbComp BLSScalarˣ := $ᵗ BLSScalarˣ

namespace Registration

variable {Raw St Out : Type} (R : Registration Raw)

def forIssuer (pk : BlsG1) : Parameters :=
  ⟨R.issuerBase,pk,R.holderBase,R.constantPoint pk,R.attributeBase,R.pg,R.domain pk⟩

def parameters (key : BLSScalarˣ) : Parameters :=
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

def Installed (p : Parameters) : Prop :=
  p = R.forIssuer p.issuer ∧ p.issuer ≠ 0

theorem installed (key : BLSScalarˣ) : R.Installed (R.parameters key) :=
  ⟨rfl,R.issuer_nonzero key⟩

/-- Public coverage quantifies exactly over registrations reachable by
this key sampler. The existence proof is not an efficient inversion map. -/
theorem installed_iff (p : Parameters) :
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
noncomputable def sampled (attack : Parameters → OracleComp (SignerSpec Raw) Out) :
    ProbComp (BLSScalarˣ × Out × Log Raw) := do
  let key ← keys
  let p := R.parameters key
  Prod.mk key <$> challenge p key (R.policy p) attack

variable [DecidableEq Address] (client : Client Raw St)

noncomputable def beginRun : ProbComp (BLSScalarˣ × St × Table × Log Raw) := do
  let key ← keys
  let p := R.parameters key
  Prod.mk key <$> start p key (R.policy p) client

variable (k : Parameters → St → Table → ProbComp Out)

def runReport (p : Parameters) : OracleComp (SignerSpec Raw) Out :=
  report client (k p) p

theorem sampled_report :
    R.sampled (runReport client k) = (do
      let z ← R.beginRun client
      let y ← k (R.parameters z.1) z.2.1 z.2.2.1
      pure (z.1,y,z.2.2.2)) := by
  simp only [sampled,beginRun,bind_assoc,bind_map_left]
  refine bind_congr fun key => ?_
  let p := R.parameters key
  have E : challenge p key (R.policy p) (runReport client k) =
      challenge p key (R.policy p) (report client (k p)) := rfl
  rw [E,report_law,map_bind]
  simp only [map_bind,map_pure]
  rfl

theorem sampled_calls (s : ℕ) (bound : ∀ p, R.Installed p →
    IsQueryBoundP (client p) (fun t => t.isRight = true) s)
    (p : Parameters) (hp : R.Installed p) :
    IsQueryBoundP (runReport client k p) (fun t => t.isRight = true) s :=
  report_calls p client (k p) s (bound p hp)

theorem begin_support (q₁ s : ℕ)
    (hq : ∀ p, R.Installed p →
      IsQueryBoundP (client p) (· matches .inl (.inr _)) q₁)
    (hs : ∀ p, R.Installed p →
      IsQueryBoundP (client p) (fun t => t.isRight = true) s) {z}
    (hz : z ∈ support (R.beginRun client)) :
    let p := R.parameters z.1
    R.Installed p ∧ Setup p z.1 ∧ CacheSize z.2.2.1 q₁ ∧ z.2.2.2.length ≤ s ∧
      ∀ a ∈ z.2.2.2, Logged p z.1 (R.policy p) a.raw a.input.1 a := by
  simp only [beginRun,mem_support_bind_iff,support_map] at hz
  obtain ⟨key,_,y,hy,rfl⟩ := hz
  have hi := R.installed key
  exact ⟨hi,R.setup key,start_size _ _ _ _ q₁ (hq _ hi) hy,
    (start_calls _ _ _ _ s (hs _ hi) hy).1,start_logged _ _ _ _ hy⟩

end Registration

end DeviceBinding.SharpDate.Honest.Online
