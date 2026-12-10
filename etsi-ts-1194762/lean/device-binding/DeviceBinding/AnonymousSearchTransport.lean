-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchEnrollment

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.ShakeFork
set_option maxRecDepth 8192
variable {A : Type}

private theorem raw_fixed_law (P Q : OracleComp Raw A) (initial : Cache)
    (same : ∀ sha, simulateQ (Signing.Table.fixed sha) P =ᵈ simulateQ (Signing.Table.fixed sha) Q) :
    Signing.Table.run (fun _ => $ᵗ BindingDigest) P initial =ᵈ Signing.Table.run (fun _ => $ᵗ BindingDigest) Q initial := by
  obtain ⟨pk,hp⟩ := Signing.Table.finiteKeys P
  obtain ⟨qk,hq⟩ := Signing.Table.finiteKeys Q
  let keys := pk ++ qk
  have extend (p : OracleComp Raw A) (small : List ByteArray)
      (hq : IsQueryBoundP p (fun t => Signing.Table.outside small t = true) 0) (sub : small ⊆ keys) :
      IsQueryBoundP p (fun t => Signing.Table.outside keys t = true) 0 := by
    refine IsQueryBoundP.of_imp (fun t ht => ?_) hq
    cases t with
    | inl n => simp [Signing.Table.outside] at ht
    | inr k =>
      simp only [Signing.Table.outside, decide_eq_true_eq] at ht ⊢
      exact fun hm => ht (sub hm)
  have pl := Signing.Table.fixedTableFrom (fun _ => $ᵗ BindingDigest) P keys 0 initial
    (extend P pk hp fun _ hk => List.mem_append_left _ hk)
  have ql := Signing.Table.fixedTableFrom (fun _ => $ᵗ BindingDigest) Q keys 0 initial
    (extend Q qk hq fun _ hk => List.mem_append_right _ hk)
  exact pl.symm.trans ((OracleComp.EvalDistEq.bind_congr_of_support _ (fun c _ => same (fun k => (c k).getD 0))).trans ql)

/-- Common reachable SHA and SHAKE footprints transport distributional
identities at fixed public functions through both genuine lazy oracles. -/
theorem mixed_fixed_law (P Q : OracleComp MixedPublicReads A) (initial : Cache)
    (same : ∀ sha shake, fixedPublic sha shake P =ᵈ fixedPublic sha shake Q) :
    runMixedPublic P initial =ᵈ runMixedPublic Q initial := by
  classical
  obtain ⟨pk,pl⟩ := mixedPublic_lazyShakeLaw P initial
  obtain ⟨qk,ql⟩ := mixedPublic_lazyShakeLaw Q initial
  refine (pl (pk ∪ qk) Finset.subset_union_left).symm.trans (EvalDistEq.trans ?_ (ql (pk ∪ qk) Finset.subset_union_right))
  apply OracleComp.EvalDistEq.bind_congr_of_support
  intro ext _
  apply OracleComp.EvalDistEq.bind_congr_of_support
  intro d _
  let shake := joinedShake (exteriorShakeTable (pk ∪ qk) ext) d
  exact raw_fixed_law (fixedMixedShake shake P) (fixedMixedShake shake Q) initial (fun sha => same sha shake)

end DeviceBinding.AnonymousEnrollment.Search
