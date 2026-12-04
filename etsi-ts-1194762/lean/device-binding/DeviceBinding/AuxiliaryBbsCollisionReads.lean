-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryBbsPair
import DeviceBinding.ShakeForkAnchorBound

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork CanonicalFourSlot Socket ENNReal

/-- After selecting two BBS payloads adaptively, read their actual XMD seed
inputs on the original raw SHA oracle. Repeated inputs reuse the cache. -/
def compareBbsSeeds (select : OracleComp Raw (ByteArray × ByteArray)) :
    OracleComp Raw ((ByteArray × ByteArray) × BindingDigest × BindingDigest) := do
  let pair ← select
  let left ← raw (b0Key pair.1 bbsTag)
  let right ← raw (b0Key pair.2 bbsTag)
  pure (pair,left,right)

private theorem compareBbsSeeds_resident (select : OracleComp Raw (ByteArray × ByteArray)) (c : Cache)
    (z : ((ByteArray × ByteArray) × BindingDigest × BindingDigest) × Cache)
    (hz : z ∈ support (runPublic (compareBbsSeeds select) c)) :
    z.2 (b0Key z.1.1.1 bbsTag) = some z.1.2.1 ∧ z.2 (b0Key z.1.1.2 bbsTag) = some z.1.2.2 := by
  have bindLaw {A B : Type} (p : OracleComp Raw A) (f : A → OracleComp Raw B) (t : Cache) :
      runPublic (p >>= f) t = runPublic p t >>= fun x => runPublic (f x.1) x.2 := by
    simp only [runPublic, simulateQ_bind, StateT.run_bind]
  rw [compareBbsSeeds,bindLaw,mem_support_bind_iff] at hz
  obtain ⟨⟨pair,start⟩,_,hz⟩ := hz
  rw [bindLaw,mem_support_bind_iff] at hz
  obtain ⟨⟨left,mid⟩,hl,hz⟩ := hz
  rw [bindLaw,mem_support_bind_iff] at hz
  obtain ⟨⟨right,last⟩,hr,hz⟩ := hz
  change z ∈ support (pure ((pair,left,right),last) : ProbComp _) at hz
  rw [support_pure,Set.mem_singleton_iff] at hz
  subst z
  exact ⟨runPublic_extends _ _ _ hr _ _ (runPublic_read_cell _ _ _ hl),runPublic_read_cell _ _ _ hr⟩

theorem comparedBbsSeeds_collision_le (select : OracleComp Raw (ByteArray × ByteArray)) (q : Nat)
    (budget : IsQueryBoundP select rawShaQuery q) :
    Pr{let z ← runPublic (compareBbsSeeds select) (fun _ => none)}[
      z.1.1.1 ≠ z.1.1.2 ∧ z.1.2.1 = z.1.2.2] ≤
      (((q+2) * ((q+2)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹) := by
  have one (k : ByteArray) : IsQueryBoundP (raw k) rawShaQuery 1 :=
    (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
  have total : IsQueryBoundP (compareBbsSeeds select) rawShaQuery (q+2) :=
    isQueryBoundP_bind budget (fun _ _ => isQueryBoundP_bind (one _) (fun _ _ =>
      isQueryBoundP_bind (m := 0) (one _) (fun _ _ => isQueryBoundP_pure _ _ _)))
  refine (prEvent_mono_of_support _ _ _ (fun z hz bad => ?_)).trans
    (ordinarySha_representative_birthday _ _ (distinctShaBudget_of_rawCount _ _ total ∅))
  obtain ⟨hl,hr⟩ := compareBbsSeeds_resident select _ z hz
  exact ⟨_,_,_,_,fun eq => bad.1 (b0Key_injective bbsTag eq),hl,hr,
    congrArg InnerDigestSigning.p256Representative bad.2⟩

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
