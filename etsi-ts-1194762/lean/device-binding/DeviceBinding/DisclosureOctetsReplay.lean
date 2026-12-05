-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DisclosureOctets

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open SharedShaXmd AuxiliaryTransfer AuxiliaryXmd OracleComp

private inductive DisclosureRead : ByteArray → Prop where
  | initial (word : ByteArray) : DisclosureRead (b0Key word disclosureOctetsTag)
  | block (seed : Nat) (round : UInt8) : DisclosureRead (blockKey seed round disclosureOctetsTag)

private theorem blockKey_tag_of_eq {a b : Nat} {roundA roundB : UInt8} {tagA tagB : ByteArray}
    (equal : blockKey a roundA tagA = blockKey b roundB tagB) : tagA = tagB := by
  have size := congrArg ByteArray.size equal
  simp only [blockKey_size] at size
  have tags := Nat.add_left_cancel size
  have suffixes : (dstPrime tagA).size = (dstPrime tagB).size := by
    simp only [dstPrime,ByteArray.size_push,tags]
  have padded := ((ByteArray.append_eq_append_iff_of_size_eq_right suffixes).mp equal).2
  apply ByteArray.ext
  apply (Array.push_inj_left (a := UInt8.ofNat tagB.size)).mp
  simpa only [dstPrime,ByteArray.data_push,tags] using congrArg ByteArray.data padded

private theorem disclosure_avoids_first {key tag : ByteArray} (h : DisclosureRead key)
    (norm : tag.size < 256) (different : disclosureOctetsTag ≠ tag) : readFirst tag key = none := by
  cases eq : readFirst tag key with
  | none => rfl
  | some d =>
    have same := (readFirst_spec tag key d).mp eq
    cases h with
    | initial word =>
      exact (b0Key_ne_blockKey_normalized word disclosureOctetsTag tag d.val 1 (by decide) norm same).elim
    | block _ _ => exact (different (blockKey_tag_of_eq same)).elim

private theorem disclosure_avoids_transfer {limbs reps : Nat} (fits : limbs*reps ≤ 65536)
    {key : ByteArray} (h : DisclosureRead key) : readTransfer limbs reps key = none := by
  cases tr : readTransfer limbs reps key with
  | none => rfl
  | some site =>
    obtain ⟨d,j,t⟩ := site
    have eq := (readTransfer_spec fits key d j t).mp tr
    cases h with
    | initial word => exact (transferAddress_ne_b0 d j t word disclosureOctetsTag eq.symm).elim
    | block seed round =>
      have lengths := congrArg ByteArray.size eq
      rw [blockKey_size,transferAddress_size] at lengths
      exact (by decide : 34 + disclosureOctetsTag.size ≠ 102) lengths |> False.elim

private theorem disclosure_read {limbs reps : Nat} (fits : limbs*reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (seeds : SeedTable) (world : World limbs reps)
    {key : ByteArray} (h : DisclosureRead key) : sha (bbsOutside outside seeds) world key = outside key := by
  simp only [sha,joined,disclosure_avoids_transfer fits h,bbsOutside,joinFirst,
    disclosure_avoids_first (tag := deviceFieldDST 1) h (by decide) (by decide),
    disclosure_avoids_first (tag := deviceFieldDST 2) h (by decide) (by decide),
    disclosure_avoids_first (tag := bbsTag) h (by decide) (by decide)]

/-- Every registered fork preserves the map of a fixed disclosed word. The
BBS proof and disclosed-message DSTs have the same length and distinct bytes. -/
theorem disclosureOctetsAt_replay {limbs reps : Nat} (fits : limbs*reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (seeds : SeedTable) (world : World limbs reps) (word : ByteArray) :
    disclosureOctetsAt (sha (bbsOutside outside seeds) world) word = disclosureOctetsAt outside word := by
  simp only [disclosureOctetsAt,fixedExpand,disclosure_read fits outside seeds world (.initial _),
    disclosure_read fits outside seeds world (.block _ _)]

theorem disclosedScalarsAt_replay {limbs reps : Nat} (fits : limbs*reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (seeds : SeedTable) (world : World limbs reps)
    (credentials : List (List ByteArray)) :
    disclosedScalarsAt (sha (bbsOutside outside seeds) world) credentials = disclosedScalarsAt outside credentials := by
  have scalars : disclosureOctetsAt (sha (bbsOutside outside seeds) world) = disclosureOctetsAt outside :=
    funext (disclosureOctetsAt_replay fits outside seeds world)
  simp only [disclosedScalarsAt,scalars]

/-- Projecting the original result and physical signing log gives exactly the
old wallet's marginal for every starting cache. The decorator can extend the
cache for later reads. -/
theorem decorateDisclosures_original {Out : Type} (plan : Out → List (List ByteArray))
    (wallet : OracleComp Client Out) (secret : P256Scalar) (sh : ByteArray → Prefix128)
    (log : SigningLog) (cache : Cache) :
    (fun z => (z.1.1.1,z.1.2)) <$> runClient secret sh (decorateDisclosures plan wallet) log cache =ᵈ
      Prod.fst <$> runClient secret sh wallet log cache := by
  simp only [runClient,decorateDisclosures_lowerRaw,runPublic,simulateQ_bind,StateT.run_bind,
    simulateQ_pure,StateT.run_pure,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
  apply _root_.EvalDistEq.bind_right
  intro z
  exact OracleComp.EvalDistEq.bind_const _ _

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
