-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestPrepaid
import DeviceBinding.SharpHonestFixture

/-! A small registered family for the online experiment. At key one
this uses the original fixture parameters. At other keys the public
domain, constant point and admission policy change. A common raw record
still meets all pre-issuance obligations. Related generators are for
functional testing only. -/

namespace DeviceBinding.SharpDate.Honest.Online.Example
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable (b : Fixture.Basis)
local notation "original" => Fixture.sharp b

def registration : Registration ℕ where
  issuerBase := (original).issuerBase
  holderBase := (original).holderBase
  attributeBase := (original).attributeBase
  pg := (original).pg
  constantPoint pk := if pk = (original).issuer then (original).constantPoint
    else (3 : BLSScalar) • b.g
  domain pk := if pk = (original).issuer then (original).domain else [36]
  policy p := if p.issuer = (original).issuer then fixturePolicy
    else {fixturePolicy with admits := fun m pk => decide (m ≤ 2 ∧ pk = b.g)}
  issuer_ne := (fixture_setup b).issuerBase
  holder_ne := b.nz
  distinct := (fixture_setup b).distinct
  cyclic := b.cyclic

local notation "R" => registration b

theorem at_one :
    (R).parameters 1 = original ∧ (R).policy ((R).parameters 1) = fixturePolicy := by
  simp [Registration.parameters,Registration.forIssuer,registration,Fixture.sharp]

def second : BLSScalarˣ := Units.mk0 2 (by decide)

theorem at_two :
    let p := (R).parameters second
    p.issuer ≠ (original).issuer ∧ p.domain = [36] ∧
    p.constantPoint = (3 : BLSScalar) • b.g ∧
    ((R).policy p).admits 3 b.g = false ∧ fixturePolicy.admits 3 b.g = true := by
  have ne : ((R).parameters second).issuer ≠ (original).issuer := by
    rw [← (at_one b).1]
    exact fun h => (by decide : (2 : BLSScalar) ≠ 1)
      (congrArg Units.val ((R).changed_issuer h))
  refine ⟨ne,?_,?_,?_,rfl⟩
  · exact ite_eq_right ne
  · exact ite_eq_right ne
  · change ((if ((R).parameters second).issuer = (original).issuer then fixturePolicy else
      {fixturePolicy with admits := fun m pk => decide (m ≤ 2 ∧ pk = b.g)}).admits 3 b.g) = false
    rw [ite_eq_right ne]
    simp

variable (hash : Digest) (nonce : Parameters → ProbComp PluginNonce) (prior : Parameters → Table)

def plan : Plan ℕ :=
  ⟨fun _ => Fixture.request,hash,fun _ => 1,fun _ => b.g,fun _ => 1,nonce,prior⟩

local notation "W" => plan b hash nonce prior

theorem covered (p : Parameters) (hp : (R).Installed p) : (R).Covered W p := by
  obtain ⟨key,_,rfl⟩ := ((R).installed_iff p).mp hp
  let q := ((key : BLSScalar) • (original).issuerBase)
  by_cases same : q = (original).issuer
  · have eq : (R).parameters key = original := by
      change (R).forIssuer q = original
      rw [same]
      simp [registration,Registration.forIssuer,Fixture.sharp]
    rw [eq]
    have pol : (R).policy (original) = fixturePolicy := by
      simp [registration]
    refine ⟨1,?_⟩
    rw [pol]
    exact fixture_admissible b
  · let p := (R).parameters key
    have ne : p.issuer ≠ (original).issuer := same
    have pol : (R).policy p =
        {fixturePolicy with admits := fun m pk => decide (m ≤ 2 ∧ pk = b.g)} := ite_eq_right ne
    have c : p.constantPoint = (3 : BLSScalar) • b.g := ite_eq_right ne
    refine ⟨1,?_,?_,one_ne_zero,(one_smul _ _).symm,?_,Nat.zero_le _,?_⟩
    · change ((R).policy p).admits 1 b.g = true
      rw [pol]
      simp
    · change ((R).policy p).encode 1 = some 1
      rw [pol]
      exact (fixture_admissible b).encode
    · have eq : signedPoint p (b.g,1) = (7 : BLSScalar) • b.g := by
        unfold signedPoint
        rw [c]
        change (3 : BLSScalar) • b.g + b.g + (1 : BLSScalar) • ((3 : BLSScalar) • b.g) = _
        module
      exact ne_of_eq_of_ne eq (smul_ne_zero (by decide : (7 : BLSScalar) ≠ 0) b.nz)
    · exact (fixture_admissible b).upper

theorem sampled_success [DecidableEq Address] :
    Pr{let z ← (R).sampled ((R).holderClient W)}[(R).Scored W z] = (1 - fee) ^ 3 ∧
    Pr{let z ← (R).prepaid 1 ((R).holderClient W)}[(R).Scored W z] = (1 - fee) ^ 3 :=
  ⟨(R).sampled_exact W (covered b hash nonce prior),
    (R).prepaid_exact W (covered b hash nonce prior)⟩

end DeviceBinding.SharpDate.Honest.Online.Example
