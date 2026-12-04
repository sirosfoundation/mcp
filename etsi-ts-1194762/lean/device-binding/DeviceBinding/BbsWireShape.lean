-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsWireCanonical
import DeviceBinding.SocketBbsChallenge
import Mathlib.Data.Finset.Card

namespace DeviceBinding.AcceptedTranscript

private def publicIndexValues {A : Type} {L : Nat} (xs : List (Fin L × A)) : List Nat :=
  xs.map (fun p => p.1.val)

private def disclosedAt {A : Type} {L : Nat} (xs : List (Fin L × A)) : List (Option A) :=
  List.ofFn fun i : Fin L => (xs.find? (fun p => p.1 == i)).map Prod.snd

private theorem missing_lookup {A : Type} {L j : Nat} (xs : List (Fin L × A)) (hj : j < L) :
    ((disclosedAt xs).getD j none).isNone = true ↔ j ∉ publicIndexValues xs := by
  have look : (disclosedAt xs).getD j none = (xs.find? (fun p => p.1 == (⟨j,hj⟩ : Fin L))).map Prod.snd := by
    simp [disclosedAt,List.getD, hj]
  rw [look]
  simp only [Option.isNone_iff_eq_none,Option.map_eq_none_iff,List.find?_eq_none,beq_iff_eq,
    publicIndexValues,List.mem_map,not_exists]
  constructor
  · intro missing p ⟨hm,he⟩
    exact missing p hm (Fin.ext he)
  · intro missing p hm he
    exact missing p ⟨hm,congrArg Fin.val he⟩

private theorem hiddenIndexSet {A : Type} {L : Nat} (xs : List (Fin L × A)) :
    ((List.range L).filter (fun j => ((disclosedAt xs).getD j none).isNone)).toFinset =
      Finset.range L \ (publicIndexValues xs).toFinset := by
  ext j
  simp only [List.mem_toFinset,List.mem_filter,List.mem_range,Finset.mem_sdiff,
    Finset.mem_range]
  exact and_congr_right (fun hj => missing_lookup xs hj)

private theorem hiddenIndexCount {A : Type} {L : Nat} (xs : List (Fin L × A))
    (ordered : xs.Pairwise (fun a b => a.1 < b.1)) :
    ((List.range L).filter (fun j => ((disclosedAt xs).getD j none).isNone)).length = L-xs.length := by
  have unique : (publicIndexValues xs).Nodup := by
    apply List.Pairwise.imp (R := (· < ·)) (fun h => Nat.ne_of_lt h)
    rw [publicIndexValues,List.pairwise_map]
    exact ordered
  have subset : (publicIndexValues xs).toFinset ⊆ Finset.range L := by
    intro j h
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact Finset.mem_range.mpr p.1.isLt
  have uniqueHidden := (List.nodup_range (n := L)).filter (fun j => ((disclosedAt xs).getD j none).isNone)
  rw [← List.toFinset_card_of_nodup uniqueHidden,hiddenIndexSet,Finset.card_sdiff_of_subset subset,
    Finset.card_range,List.toFinset_card_of_nodup unique]
  simp [publicIndexValues]


private theorem keepIndex {I W F : Type} (f : I → W → Option F) {xs : List (I × W)} {ys : List (I × F)}
    (h : xs.mapM (fun (i,w) => (fun s => (i,s)) <$> f i w) = some ys) :
    ys.map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing ys with
  | nil => cases Option.some.inj h; rfl
  | cons p tail ih =>
    obtain ⟨i,w⟩ := p
    rw [List.mapM_cons] at h
    obtain ⟨entry,he,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,heq⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨ys',ht,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj eq
    simp [← heq,ih ht]

/-- The nonzero and dimension checks of the BBS verifier follow from its
own wire parser. Only ordering and separation of the two independently
registered index lists remain conditions on the request. -/
theorem readBbsVerifierInput_sourceShape {limbs coreCount L : Nat} {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L} {nonce input : ByteArray} {scope : PresentationScope L}
    {mapper : DisclosureScalarMap L} {envelope : Octets}
    {r : RetainedPresentationEPH cfg request nonce scope mapper envelope input}
    {generators : Socket.SigGens BlsG1 L} {pedersen : Socket.PedGens BlsG1} {hash : BbsHashToScalar}
    {prepared : BbsVerifierInput}
    (ordered : ((List.ofFn request.layout.indexes).map Fin.val).Pairwise (· < ·))
    (separate : ∀ i, request.layout.indexes i ∉ scope.disclosureIndexes)
    (read : readBbsVerifierInput r generators pedersen hash = some prepared) :
    prepared.SourceShape := by
  obtain ⟨w, hw, _, proof, A, B, D, C, idx, table, _, _⟩ := readBbsVerifierInput_original read
  have canon := (readBbsProofWords_canonical hw).1
  have dim : r.credential.disclosed.length ≤ L ∧ coreCount ≤ L-r.credential.disclosed.length ∧ L ≤ 128 := by
    unfold readBbsProofWords at hw
    dsimp only at hw
    split at hw
    next => cases hw
    next => omega
  have Hlen : prepared.statement.H.length = L := by
    unfold readBbsVerifierInput at read
    dsimp only at read
    split at read
    next => cases read
    next =>
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj eq
      simp
  have reg : r.credentialMatch.disclosures.map Prod.fst = scope.disclosureIndexes :=
    (keepIndex mapper r.credentialMatch.disclosureMapRead).trans
      (List.map_fst_zip r.credentialMatch.disclosureCount.ge)
  have size := congrArg List.length reg
  simp only [List.length_map] at size
  have tlen : prepared.statement.disclosed.length = L := by rw [table,List.length_ofFn]
  have concealed : (Agm.Bbs.undisc prepared.statement).length = L-r.credential.disclosed.length := by
    unfold Agm.Bbs.undisc
    rw [tlen,table]
    change ((List.range L).filter (fun j => ((disclosedAt r.credentialMatch.disclosures).getD j none).isNone)).length = _
    rw [hiddenIndexCount _ (readDisclosures_ascending r.credentialMatch.disclosed),size,r.credentialMatch.disclosureCount]
  have memHidden : ∀ j ∈ prepared.statement.cidx, j ∈ Agm.Bbs.undisc prepared.statement := by
    intro j hj
    rw [idx] at hj
    obtain ⟨val,hm,rfl⟩ := List.mem_map.mp hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
    simp only [Agm.Bbs.undisc,table,List.length_ofFn,List.mem_filter,List.mem_range]
    refine ⟨(request.layout.indexes i).isLt, (missing_lookup _ (request.layout.indexes i).isLt).mpr ?_⟩
    intro present
    obtain ⟨p,hp,equal⟩ := List.mem_map.mp present
    exact separate i (reg ▸ List.mem_map.mpr ⟨p,hp,Fin.ext equal⟩)
  have nonzero (i : Fin 3) : w.firstPoints i ≠ 0 := fun h =>
    canon.firstNonidentity i (congrArg Subtype.val h)
  refine ⟨by omega,by omega,?_,?_,idx ▸ ordered,?_,?_,?_,?_,memHidden,A ▸ nonzero 0,
    B ▸ nonzero 1,D ▸ nonzero 2,?_,?_,?_,?_,?_,?_⟩
  · rw [C,List.length_ofFn]; omega
  · rw [C,List.length_ofFn,concealed]; omega
  · rw [proof]; exact canon.openingNonzero _
  · rw [proof,concealed]; simp [BbsProofWords.nativeProof]
  · rw [C,idx]; simp
  · rw [C,proof]; simp [BbsProofWords.nativeProof]
  · rw [C]
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    intro hz
    exact canon.commitmentNonidentity i (congrArg Subtype.val hz)
  · rw [proof]; exact canon.responseNonzero _
  · rw [proof]; exact canon.responseNonzero _
  · rw [proof]; exact canon.responseNonzero _
  · rw [proof]
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact canon.responseNonzero _
  · rw [proof]
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact canon.openingNonzero _

end DeviceBinding.AcceptedTranscript

#print axioms DeviceBinding.AcceptedTranscript.readBbsVerifierInput_sourceShape
