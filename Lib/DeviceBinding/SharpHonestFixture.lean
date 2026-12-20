-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestTrial
import DeviceBinding.SharpDateFixture

/-! A functional check on the existing related-generator fixture. A raw
natural number is admitted from 0 to 3. Successful signing at exponent
one produces the exact credential used in the three-core example. The
completeness bound uses all exponents, including the refusal. -/

namespace DeviceBinding.SharpDate.Honest
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open OracleComp OracleSpec ENNReal

def fixturePolicy : Policy ℕ where
  admits m _ := decide (m ≤ 3)
  encode m := if m < blsOrder then some (m : BLSScalar) else none

variable (b : Fixture.Basis)
local notation "P" => Fixture.sharp b
local notation "D" => Fixture.request

theorem fixture_setup : Setup P 1 := by
  refine ⟨(one_smul _ _).symm,
    smul_ne_zero (by decide : (4 : BLSScalar) ≠ 0) b.nz,b.nz,?_,one_ne_zero⟩
  have ne : (4 : BLSScalar) • b.g ≠ (1 : BLSScalar) • b.g :=
    fun h => (by decide : (4 : BLSScalar) ≠ 1) (b.cyclic.injective h)
  rw [one_smul] at ne
  exact ne

theorem fixture_numerator :
    signedPoint P (b.g,1) = ((1 : BLSScalar) + 1) • ((3 : BLSScalar) • b.g) := by
  unfold signedPoint Fixture.sharp
  dsimp
  module

theorem fixture_admissible : Admissible P D fixturePolicy 1 b.g 1 1 := by
  refine ⟨rfl,by decide,one_ne_zero,(one_smul _ _).symm,?_,Nat.zero_le _,?_⟩
  · rw [fixture_numerator]
    exact smul_ne_zero (by decide : (1 : BLSScalar) + 1 ≠ 0)
      (smul_ne_zero (by decide : (3 : BLSScalar) ≠ 0) b.nz)
  · exact (by decide : (1 : BLSScalar).val ≤ 3)

theorem fixture_calls :
    (∃ a, issue P 1 fixturePolicy 1 b.g 1 = some a ∧
      credential 1 a.input a.reply = Fixture.tag b) ∧
    issue P 1 fixturePolicy 1 b.g (-1) = none ∧
    (∀ e, issue P 1 fixturePolicy 4 b.g e = none) := by
  have req := request_eq P D 1 fixturePolicy 1 b.g 1 1 (fixture_setup b) (fixture_admissible b)
  have gen : sign P 1 (b.g,1) 1 = some ((3 : BLSScalar) • b.g,1) := by
    have nz := (fixture_admissible b).numerator
    have den : (1 : BLSScalar) + 1 ≠ 0 := by decide
    unfold sign
    rw [ite_eq_right (not_or.mpr ⟨den,nz⟩),fixture_numerator,inv_smul_smul₀ den]
  have no : sign P 1 (b.g,1) (-1) = none :=
    (refused _ _ _ _).mpr (.inl (add_neg_cancel _))
  refine ⟨⟨⟨(P).issuer,(P).domain,1,(b.g,1),((3 : BLSScalar) • b.g,1)⟩,?_,rfl⟩,?_,?_⟩
  · simp [issue,req,gen]
  · simp [issue,req,no]
  · intro e
    simp [issue,request,fixturePolicy]

theorem fixture_completeness [DecidableEq Address]
    (hash : Digest) (nonce : ProbComp PluginNonce) (start : Table) :
    Pr{let z ← trial P D hash b.cyclic 1 fixturePolicy 1 b.g 1 nonce start}[
      ¬ Success P D hash 1 fixturePolicy 1 b.g z] ≤ 3 / (blsOrder : ℝ≥0∞) :=
  completeness P D hash b.cyclic 1 fixturePolicy 1 b.g 1 nonce start 1
    (fixture_setup b) (fixture_admissible b)

end DeviceBinding.SharpDate.Honest
