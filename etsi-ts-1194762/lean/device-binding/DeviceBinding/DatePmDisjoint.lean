-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DatePmOrdered

/-! # Consecutive disjoint statement with the same two native plugins

Unlike the overlapping interface test, the attribute order here has
one date followed by a separate two-scalar seed in degree order. No
claim is made about a concrete envelope or attribute serialization. -/

namespace DeviceBinding.DatePm.Disjoint
open AcceptedTranscript AcceptedTranscript.FourWallet Socket Socket.Credential Star
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
open AnonymousEnrollment
variable (p : Parameters) (n : Nonce)

open Example (nym chooseSeed)
def slots : Fin 3 → Fin 6 := ![1,2,3]
def order : Fin 2 → Fin 3 := ![1,2]
def datePort : DateRangePortConfig 3 :=
  ⟨date.context,0,date.lo,date.hi,date.interval,date.bounds⟩
def pmPort : PolynomialPseudonymPortConfig 3 2 :=
  ⟨p.pm.context,order,by decide,p.h2c,p.h2s,p.op,p.z,p.bp₁,
    p.scopeRead,p.zRead,p.bpRead⟩
def policyOK (m : Fin 6 → BLSScalar) := m 2 ≠ 0 ∧ m 3 ≠ 0

theorem seeds (m : Fin 6 → BLSScalar) (h : policyOK m) :
    ∀ j, m (slots (order j)) ≠ 0 := by
  intro j
  fin_cases j
  · exact h.1
  · exact h.2

noncomputable def bbs : BbsDatePm.Config 6 3 2 BLSScalar where
  setup := (p.base policy.readDisclosed n).issuerSetup p.bp₂
  issuer := (p.signingKey n).publicKey
  width := by decide
  pg := p.ped
  context := []
  indexes := slots
  unique := by decide
  date := datePort
  encode := id
  admits := policyOK
  pm := pmPort p
  uniqueSeeds := by change (List.ofFn order).Nodup; decide
  seedRule := seeds

def ps : PSDatePm.Config 6 3 1 2 BLSScalar where
  pg := p.ped
  base := p.bp₂
  context := []
  pos := slots
  unique := by decide
  rev := fun _ => 0
  distinct := by decide
  disjoint := by
    change [(0 : Fin 6)].Disjoint [1,2,3]
    simp
  date := datePort
  encode := id
  admits := policyOK
  pm := pmPort p
  uniqueSeeds := by change (List.ofFn order).Nodup; decide
  seedRule := seeds

theorem same : SameConfig (bbs p n) (ps p) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem layout :
    (bbs p n).indexes (bbs p n).date.position = 1 ∧
    (ps p).pos (ps p).date.position = 1 ∧
    (bbs p n).indexes ∘ (bbs p n).pm.positions = ![2,3] ∧
    (ps p).pos ∘ (ps p).pm.positions = ![2,3] ∧
    (∀ i, (ps p).date.position ≠ (ps p).pm.positions i) ∧
    (List.ofFn (ps p).pm.positions).Pairwise (· < ·) := by
  refine ⟨rfl,rfl,?_,?_,?_,?_⟩
  · funext i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> rfl
  · change ∀ i, (0 : Fin 3) ≠ order i
    decide
  · change (List.ofFn order).Pairwise (· < ·)
    decide

def record (a d : BLSScalar) : Fin 6 → BLSScalar := ![d,7,a,1,0,0]

theorem computed (a d : BLSScalar) : (ps p).polynomial (record a d) = nym p a := by
  change Pseudonym.polynomialValue p.z (fun i : Fin 2 => record a d (slots (order i))) • p.op = _
  rw [Pseudonym.polynomialValue,Fin.sum_univ_two]
  change ((a * p.z ^ (0 : ℕ)) + 1 * p.z ^ (1 : ℕ)) • p.op = _
  simp [nym]

theorem numerator (a : BLSScalar) :
    ∃ d : BLSScalar, Bm p.gen p.domain (record a d) ≠ 0 := by
  by_cases z : Bm p.gen p.domain (record a 0) = 0
  · refine ⟨1,fun h => ?_⟩
    have H := List.all_eq_true.mp p.distinct.1 (p.gen.H 0)
      (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨0,rfl⟩))
    apply bne_iff_ne.mp (Bool.and_eq_true_iff.mp H).1
    have same := add_left_cancel (show p.gen.P1 + p.domain • p.gen.Q1 + _ =
      p.gen.P1 + p.domain • p.gen.Q1 + _ from (show Bm p.gen p.domain (record a 1) =
        Bm p.gen p.domain (record a 0) from h.trans z.symm))
    conv_lhs at same => rw [Fin.sum_univ_succ]
    conv_rhs at same => rw [Fin.sum_univ_succ]
    have rest : (fun i : Fin 5 => record a 1 i.succ • p.gen.H i.succ) =
        (fun i : Fin 5 => record a 0 i.succ • p.gen.H i.succ) := by
      funext i
      fin_cases i <;> rfl
    rw [rest] at same
    have hd : (1 : BLSScalar) • p.gen.H 0 = (0 : BLSScalar) • p.gen.H 0 :=
      add_right_cancel same
    simpa using hd
  · exact ⟨0,z⟩

theorem feasible :
    ∃ (M : Fin 6 → BLSScalar) (a : BlsG1) (e : BLSScalar),
      M 2 ≠ M 3 ∧ M 1 = 7 ∧
      (ps p).Ready M ∧ (bbs p n).admits M ∧
      e ≠ 0 ∧ p.x + e ≠ 0 ∧ Bm p.gen p.domain M ≠ 0 ∧
      checkedBbsSign (bbs p n).setup.generators (bbs p n).issuer.domain p.x e M = some (a,e) ∧
      SigEq (bbs p n).setup.generators (bbs p n).issuer.domain p.x M a e := by
  obtain ⟨c,small,nz,neq⟩ := chooseSeed p
  obtain ⟨d,num⟩ := numerator p c
  obtain ⟨e,ne,den⟩ := Example.exponent p
  have hc : c ≠ 0 ∧ c ≠ 1 := by rcases small with rfl|rfl|rfl <;> decide
  have policy : policyOK (record c d) := ⟨hc.1,one_ne_zero⟩
  have base : p.bp₁ ≠ 0 := fun eq => (readBlsG1_checked p.bpRead).2.1 rfl (congrArg Subtype.val eq)
  have both := checkedBbsSign_success p.gen p.domain p.x e (record c d) p.x_ne ne den num
  refine ⟨record c d,_,e,hc.2,rfl,?_,policy,ne,den,num,both⟩
  refine ⟨policy,?_,?_,by decide,p.op_ne,base,?_,?_⟩
  · exact Nat.zero_le _
  · change (7 : BLSScalar).val ≤ 40176
    decide
  · exact ne_of_eq_of_ne (computed p c d) nz
  · exact ne_of_eq_of_ne (computed p c d) neq

end DeviceBinding.DatePm.Disjoint
