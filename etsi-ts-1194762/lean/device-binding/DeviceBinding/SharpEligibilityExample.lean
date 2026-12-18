-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpEligibilityKeys
import DeviceBinding.SharpCommonGatedRate
import DeviceBinding.SharpPrivacyFixture

/-! PairTest's two inputs under the earlier Example registration.
That registration admits the second holder only at issuer key one.
The signing oracle and its uniform key draw are unchanged. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Eligibility.Original
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
open Privacy.Sampled (Scope)

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

variable (b : Fixture.Basis)
local notation "R" => Example.registration b
local notation "I" => Privacy.PairTest.first b
local notation "J" => Privacy.PairTest.second b
local notation "P" => Registration.parameters (R) 1
local notation "L" => Registration.policy (R) (P)
local notation "D" => Fixture.request

theorem at_one :
    Admissible (P) D (L) 1 b.g 1 1 ∧
    Admissible (P) D (L) 2 ((2 : BLSScalar) • b.g) 2 2 := by
  let extended := Privacy.PairTest.registration b
  have yes := Privacy.PairTest.both b (extended.parameters 1) (extended.installed 1)
  have old := (Example.at_one b).2
  have agree : extended.policy (extended.parameters 1) = fixturePolicy :=
    (Privacy.PairTest.unchanged_at_one b).2
  rw [agree] at yes
  rw [old]
  exact yes

theorem signable_iff (k : BLSScalarˣ) :
    BothSignable R I J ((R).parameters k) ↔ k = 1 := by
  constructor
  · intro ok
    by_contra ne
    let p := (R).parameters k
    have different : p.issuer ≠ (Fixture.sharp b).issuer := by
      rw [← (Example.at_one b).1]
      exact fun eq => ne ((R).changed_issuer eq)
    have old : (R).policy p =
        {fixturePolicy with admits := fun m pk => decide (m ≤ 2 ∧ pk = b.g)} :=
      ite_eq_right different
    have admitted : ((R).policy p).admits 2 ((2 : BLSScalar) • b.g) = true :=
      ((canSign_iff p ((R).policy p) (holderAt J p)).mp ok.2).1
    rw [old] at admitted
    exact (Privacy.PairTest.distinct b p).2.2 (of_decide_eq_true admitted).2.symm
  · rintro rfl
    obtain ⟨l,r⟩ := at_one b
    exact ⟨⟨(b.g,1),request_eq (P) D 1 (L) 1 b.g 1 1 ((R).setup 1) l,l.numerator⟩,
      ⟨((2 : BLSScalar) • b.g,2),
        request_eq (P) D 1 (L) 2 ((2 : BLSScalar) • b.g) 2 2 ((R).setup 1) r,r.numerator⟩⟩

theorem admitted (s : Scope) (hs : ∀ p, s.range p = D) :
    AdmittedWhenSignable R I J s := by
  intro p hp yes
  obtain ⟨k,_,rfl⟩ := ((R).installed_iff p).mp hp
  obtain rfl := (signable_iff b k).mp yes
  refine ⟨⟨1,?_⟩,⟨2,?_⟩⟩
  · change Admissible (P) (s.range (P)) (L) 1 b.g 1 1
    rw [hs]
    exact (at_one b).1
  · change Admissible (P) (s.range (P)) (L) 2 ((2 : BLSScalar) • b.g) 2 2
    rw [hs]
    exact (at_one b).2

noncomputable local instance : SampleableType BLSScalarˣ := SampleableType.ofFintype _

theorem mass_exact :
    mass R I J = (Fintype.card BLSScalarˣ : ℝ≥0∞)⁻¹ := by
  have eq : mass R I J = Pr{let k ← keys}[k = 1] :=
    prEvent_congr keys _ _ (signable_iff b)
  rw [eq,keys,SampleableType.prEvent_uniformSample_eq_singleton]

theorem mass_strict : 0 < mass R I J ∧ mass R I J < 1 := by
  unfold mass
  constructor
  · exact (keys_pos_iff _).mpr ⟨1,(signable_iff b 1).mpr rfl⟩
  · rw [← tsub_pos_iff_lt,← prEvent_not_eq_one_sub]
    refine (keys_pos_iff _).mpr ⟨Example.second,?_⟩
    intro h
    exact (by decide : (2 : BLSScalar) ≠ 1)
      (congrArg Units.val ((signable_iff b Example.second).mp h))

end DeviceBinding.SharpDate.Honest.Online.Common.Eligibility.Original
