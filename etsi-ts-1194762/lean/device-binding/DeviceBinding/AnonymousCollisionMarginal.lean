-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousCollisionPrefix

namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.ShakeFork

private theorem extendFootprint {A : Type} (P : OracleComp Raw A) (small big : List ByteArray)
    (bound : IsQueryBoundP P (fun t => Signing.Table.outside small t = true) 0)
    (incl : small ⊆ big) : IsQueryBoundP P (fun t => Signing.Table.outside big t = true) 0 := by
  apply IsQueryBoundP.of_imp _ bound
  rintro (n | k) h
  · exact h
  · simp only [Signing.Table.outside, decide_eq_true_eq] at h ⊢
    exact fun mem => h (incl mem)

/-- A common finite presampling of two mixed clients preserves a fixed-table
projection in distribution, including arbitrary preexisting SHA answers. -/
theorem runMixedPublic_map_law {A B : Type} (P : OracleComp MixedPublicReads A)
    (Q : OracleComp MixedPublicReads B) (initial : Cache) (project : A → B)
    (fixed : ∀ sha shake, (project <$> fixedPublic sha shake P) =ᵈ fixedPublic sha shake Q) :
    (project <$> runMixedPublic P initial) =ᵈ runMixedPublic Q initial := by
  classical
  obtain ⟨pk,left⟩ := mixedPublic_lazyShakeLaw P initial
  obtain ⟨qk,right⟩ := mixedPublic_lazyShakeLaw Q initial
  let keys := pk ∪ qk
  refine (((left keys Finset.subset_union_left).symm.map project).trans ?_).trans
    (right keys Finset.subset_union_right)
  simp only [map_bind]
  apply _root_.EvalDistEq.bind_right
  intro ext
  apply _root_.EvalDistEq.bind_right
  intro words
  let shake := joinedShake (exteriorShakeTable keys ext) words
  let p := fixedMixedShake shake P
  let q := fixedMixedShake shake Q
  obtain ⟨ps,hp⟩ := Signing.Table.finiteKeys p
  obtain ⟨qs,hq⟩ := Signing.Table.finiteKeys q
  let allKeys := ps ++ qs
  have hp' := extendFootprint p ps allKeys hp fun _ h => List.mem_append_left _ h
  have hq' := extendFootprint q qs allKeys hq fun _ h => List.mem_append_right _ h
  have plaw := Signing.Table.fixedTableFrom (fun _ => $ᵗ BindingDigest) p allKeys 0 initial hp'
  have qlaw := Signing.Table.fixedTableFrom (fun _ => $ᵗ BindingDigest) q allKeys 0 initial hq'
  refine ((plaw.symm.map project).trans ?_).trans qlaw
  simp only [map_bind]
  exact _root_.EvalDistEq.bind_right _ fun c => fixed (fun k => (c k).getD 0) shake

variable {honest controlled L width limbs : Nat} {G1 Nonce State A : Type} [SampleableType Nonce]

/-- Marginal of the complete replay experiment: even after all physical signing
calls and public reads, projecting its retained original gives exactly the law of
the frozen original experiment, including duplicate-registration aborts. -/
theorem replayAfterIndexedOriginal_originalLaw
    (I : Issuer BLSScalar G1 L) (schema : Schema L width limbs) (profile : Profile)
    (read : Mode1Reader I.PK Nonce G1 L limbs)
    (chooseControlled : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
    (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L G1) State)
    (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
    (calls : IndexedOriginal schema I.K I.PK Nonce State G1 honest controlled →
      OracleComp (WalletClient honest) A) :
    (Option.map (fun z => z.1.original) <$> runMixedPublic (replaySuffixAfter
      (prepareIndexedOriginal I schema profile read chooseControlled pre wallet)
      IndexedOriginal.keys calls) (fun _ => none)) =ᵈ
      runOriginal I schema profile read chooseControlled pre wallet := by
  apply runMixedPublic_map_law
  intro sha shake
  rw [← prepareIndexedOriginal_projection I schema profile read chooseControlled pre wallet]
  simp only [replaySuffixAfter, fixedPublic, fixedMixedShake, simulateQ_bind, map_bind, simulateQ_map]
  rw [map_eq_bind_pure_comp]
  apply _root_.EvalDistEq.bind_right
  intro st
  cases st with
  | none => simp
  | some st =>
    simp only [map_eq_bind_pure_comp, simulateQ_bind, Function.comp_apply, simulateQ_pure, bind_assoc, pure_bind]
    exact OracleComp.EvalDistEq.bind_const (fixedPublic sha shake (runWallet st.keys (calls st) (fun _ => [])))
      (pure (some st.original) : ProbComp _)

end DeviceBinding.AnonymousEnrollment
