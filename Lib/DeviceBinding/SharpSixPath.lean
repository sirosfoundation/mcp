-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpSixClient

/-! Witnesses in the support of the same sampled-key experiment.
A particular signing draw contributes a supported path while all
other draws, including refusals, stay in the price theorem. -/

namespace DeviceBinding.DateComparison.Six.Sharp
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket SharpVec SharpVec.Honest SharpVec.Honest.Online
open OracleComp OracleSpec ENNReal
open SharpDate.Honest (fee)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option Elab.async false

noncomputable local instance : SampleableType BLSScalarˣ := SampleableType.ofFintype _

noncomputable def sampledNonce : ProbComp PluginNonce := packed <$> ($ᵗ Challenge)

theorem positive : 0 < (1 - fee) ^ 3 := by
  apply pos_iff_ne_zero.mpr
  apply pow_ne_zero
  apply ne_of_gt
  rw [tsub_pos_iff_lt,fee,ENNReal.inv_lt_one]
  exact_mod_cast (by decide : 1 < blsOrder)

variable (p : Parameters) (M : Record) (i : Challenge)

def WalletPath (z : Outcome) : Prop :=
  let q := install p z.1
  let n := packed i
  ∃ (a : Entry 6 BLSScalar) (r : Draw q) (o : Packet 6 2 1),
    let w := Honest.credential (holder p M) a.input a.reply
    let F := front q n (recipe p) o.points o.disclosed
    issue q z.1 policy M (publicHolder p M) a.reply.2 = some a ∧
    z.2.log = [a] ∧ a.input = (publicHolder p M,M) ∧ Honest.Ready q w z.1 ∧
    r ∈ support (draws q) ∧ keep q w r.t r.rho = true ∧
    z.2.nonce = some n ∧ z.2.result.1 = some o ∧
    o = wallet q n (recipe p) p.cyclic w r (total z.2.result.2) ∧
    o.disclosed = (fun _ => M 0) ∧
    (∀ j, Opens p.ped (o.points.commitments j) (M (vector.pos j),r.rho j)) ∧
    F.dateView = ⟨o.points.commitments 0,
      digestAt p.digest (context q.issuer) n o.points.commitments,n⟩ ∧
    readQueries q n (recipe p) o = queries q n (recipe p) p.cyclic w r ∧
    (∀ j, ∃ word, z.2.result.2 (queries q n (recipe p) p.cyclic w r j) = some word) ∧
    SharpDate.verifyDate q.date p.ped F.dateView (total z.2.result.2 ∘ Address.date) o.date = true

variable [DecidableEq (Address 6 2 1)]

theorem path (one : M 1 = 1) (adm : (config p).admits M) (k : BLSScalarˣ) :
    ∃ z ∈ support (run p M sampledNonce), z.1 = k ∧ passed p M z ∧ WalletPath p M i z := by
  let q := install p k
  let n := packed i
  obtain ⟨a,ha,lg,inp,ok⟩ := (advance p M one adm k 0).2 (by simp)
  let w := Honest.credential (holder p M) a.input a.reply
  have E := wallet_exact q n (recipe p) p.cyclic w k empty ok
  have pos := positive
  rw [← E] at pos
  obtain ⟨out,hout,acc⟩ := (prEvent_pos_iff _ _).mp pos
  refine ⟨(k,Honest.recorded a n out),?_,rfl,recorded_success _ _ _ _ _ _ _ _ _ lg acc,?_⟩
  · rw [run_law,mem_support_bind_iff]
    refine ⟨k,by unfold keys; exact mem_support_uniformSample _,?_⟩
    rw [support_map]
    refine ⟨Honest.recorded a n out,?_,rfl⟩
    unfold atKey Honest.trial
    rw [mem_support_bind_iff]
    refine ⟨0,mem_support_uniformSample _,?_⟩
    rw [ha]
    simp only [afterIssue,mem_support_bind_iff,support_map]
    refine ⟨n,?_,out,hout,rfl⟩
    rw [sampledNonce,support_map]
    exact ⟨i,mem_support_uniformSample _,rfl⟩
  · unfold Honest.threeRead at hout
    rw [mem_support_bind_iff] at hout
    obtain ⟨r,hr,step⟩ := hout
    have go := (succeeds_iff q n (recipe p) p.cyclic w k r empty ok step).mp acc
    have fact := (read_support q n (recipe p) p.cyclic w r empty step).2.2
    rw [ite_eq_left go] at fact
    let H := total out.2
    let o := wallet q n (recipe p) p.cyclic w r H
    have verified := complete q n (recipe p) p.cyclic w r H k ok go
    have same : w.value = M := congrArg Prod.snd inp
    have sig := (exact_entry _ _ _ _ _ _ ha).1
    refine ⟨a,r,o,?_,rfl,inp,ok,hr,go,rfl,fact.2 H (total_extends _),rfl,?_,?_,rfl,?_,fact.1,?_⟩
    · change issue q k policy M (publicHolder p M) a.reply.2 = some a
      rw [sig]
      exact ha
    · change w.value ∘ q.layout.rev = _
      rw [same]
      rfl
    · intro j
      rw [← same]
      exact (projections q n (recipe p) w r).2.1 j
    · exact readback q n (recipe p) p.cyclic w r _ _ _
    · exact (Bool.and_eq_true_iff.mp verified).2

end DeviceBinding.DateComparison.Six.Sharp
