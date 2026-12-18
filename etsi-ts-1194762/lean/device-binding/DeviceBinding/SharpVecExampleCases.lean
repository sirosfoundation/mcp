-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecExampleShow

/-! Two comparisons at the original five-coordinate registration.
Only the unused fifth attribute changes in one, only the registered
holder point in the other. The signed DATE is the same in both. -/

namespace DeviceBinding.SharpVec.Honest.Example
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec (signedPoint sum)
open Online Online.Common OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

inductive Variation where
  | unused
  | holderOnly

namespace Variation
variable (b : SharpDate.Fixture.Basis) (v : Variation)

def other : Holder 5 BLSScalar :=
  match v with
  | unused => ⟨![1,2,3,1,8],point b false,secret false⟩
  | holderOnly => ⟨raw false,point b true,secret true⟩

def Difference (u w : Input 5) : Prop :=
  match v with
  | unused => u.1 = w.1 ∧ u.2 4 ≠ w.2 4 ∧ ∀ j, j ≠ 4 → u.2 j = w.2 j
  | holderOnly => u.1 ≠ w.1 ∧ u.2 = w.2

theorem different {u w : Input 5} (h : Difference v u w) : u ≠ w := by
  rintro rfl
  cases v
  · exact h.2.1 rfl
  · exact h.1 rfl

local notation "R" => registration b
local notation "I" => holder b false
local notation "J" => other b v

theorem inputs : Difference v ((I).point,(I).raw) ((J).point,(J).raw) ∧
    (I).raw ∘ layout.rev = (J).raw ∘ layout.rev ∧
    (I).raw ∘ layout.pos = (J).raw ∘ layout.pos := by
  refine ⟨?_,?_,?_⟩
  · cases v
    · exact ⟨rfl,by simp only [holder,other]; decide,by simp only [holder,other]; decide⟩
    · exact ⟨separate b,rfl⟩
  · funext i
    cases v <;> fin_cases i <;> rfl
  · funext i
    cases v <;> fin_cases i <;> rfl

theorem nonzero :
    signedPoint (config b).bases (J).point (J).raw ≠ 0 := by
  have E : signedPoint (config b).bases (J).point (J).raw =
      (match v with | unused => (121 : BLSScalar) | holderOnly => 113) • b.g := by
    unfold signedPoint sum
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    change (2 : BLSScalar) • b.g + (J).point +
      ((J).raw 0 • ((5 : BLSScalar) • b.g) + ((J).raw 1 • ((6 : BLSScalar) • b.g) +
        ((J).raw 2 • ((7 : BLSScalar) • b.g) + ((J).raw 3 • ((8 : BLSScalar) • b.g) +
          (J).raw 4 • ((9 : BLSScalar) • b.g))))) = _
    cases v <;> simp [other,point,secret,raw] <;> module
  rw [E]
  exact smul_ne_zero (by cases v <;> decide) b.nz

theorem allowed (p : Config 5 2 2) (hp : (R).Installed p) :
    Cleared p ((R).policy p) J ∧ Matched p ((R).policy p) I J := by
  obtain ⟨k,_,rfl⟩ := ((R).installed_iff p).mp hp
  refine ⟨⟨?_,?_,?_,nonzero b v,Nat.zero_le _,?_⟩,(inputs b v).2.1⟩
  · cases v <;> rfl
  · cases v <;> simp only [other] <;> decide
  · cases v <;> rfl
  · change ((J).raw 3).val ≤ 3
    cases v <;> simp only [other] <;> decide

theorem issuable (k : BLSScalarˣ) :
    let p := (R).parameters k
    ∃ a c, issue p k policy (I).raw (I).point 0 = some a ∧
      issue p k policy (J).raw (J).point 0 = some c ∧
      Logged p k policy (I).raw (I).point a ∧ Logged p k policy (J).raw (J).point c := by
  let p := (R).parameters k
  obtain ⟨a,ha,la⟩ := available b k false
  have eq := issue_iff p k policy (J).raw (J).point (J).scalar ((R).setup k)
    (allowed b v p ((R).installed k)).1 0
  obtain ⟨c,hc⟩ := Option.ne_none_iff_exists'.mp (mt eq.mp (by simp))
  exact ⟨a,c,ha,hc,la,(exact_entry _ _ _ _ _ _ hc).2⟩

end Variation
end DeviceBinding.SharpVec.Honest.Example
