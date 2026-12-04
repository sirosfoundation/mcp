-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SocketBbsChallenge
import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Card
namespace DeviceBinding.AcceptedTranscript

private theorem lookup_self {A : Type} {L : Nat} {xs : List (Fin L × A)}
    (ordered : xs.Pairwise (fun a b => a.1 < b.1)) {p : Fin L × A} (mem : p ∈ xs) :
    xs.find? (fun x => x.1 == p.1) = some p := by
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    obtain ⟨prior,tail⟩ := List.pairwise_cons.mp ordered
    rcases List.mem_cons.mp mem with rfl | inTail
    · simp
    · have ne := Fin.ne_of_lt (prior p inTail)
      simp [ne,ih tail inTail]

private theorem recover_ordered_rows {A : Type} {L : Nat} (xs : List (Fin L × A))
    (ordered : xs.Pairwise (fun a b => a.1 < b.1)) :
    (List.finRange L).filterMap (fun i => xs.find? (fun x => x.1 == i)) = xs := by
  let atKey := fun i : Fin L => xs.find? (fun x => x.1 == i)
  have outOrdered : ((List.finRange L).filterMap atKey).Pairwise (fun a b => a.1 < b.1) := by
    refine (List.pairwise_lt_finRange L).filterMap atKey ?_
    intro i j lt a ha b hb
    have left := beq_iff_eq.mp (List.find?_some (p := fun (x : Fin L × A) => x.1 == i) ha)
    have right := beq_iff_eq.mp (List.find?_some (p := fun (x : Fin L × A) => x.1 == j) hb)
    simpa only [left,right] using lt
  have nodups {ys : List (Fin L × A)} (h : ys.Pairwise (fun a b => a.1 < b.1)) : ys.Nodup :=
    h.imp (fun lt eq => (Fin.ne_of_lt lt) (congrArg Prod.fst eq))
  apply List.Perm.eq_of_pairwise (fun a b _ _ h₁ h₂ => False.elim ((lt_asymm h₁) h₂)) outOrdered ordered
  apply (List.perm_ext_iff_of_nodup (nodups outOrdered) (nodups ordered)).mpr
  intro p
  constructor
  · intro hm
    obtain ⟨i,_,h⟩ := List.mem_filterMap.mp hm
    exact List.mem_of_find?_eq_some h
  · intro hm
    exact List.mem_filterMap.mpr ⟨p.1,by simp [List.finRange],lookup_self ordered hm⟩

private theorem canonical_disclosed_records {A : Type} {L : Nat} (xs : List (Fin L × A))
    (ordered : xs.Pairwise (fun a b => a.1 < b.1)) :
    ((List.ofFn fun i : Fin L => (xs.find? (fun p => p.1 == i)).map Prod.snd).zipIdx.filterMap
      (fun p => p.1.map (fun scalar => (p.2,scalar)))) = xs.map (fun p => (p.1.val,p.2)) := by
  let f := fun i : Fin L => xs.find? (fun p => p.1 == i)
  have seq : (List.ofFn fun i : Fin L => (f i).map Prod.snd).zipIdx =
      (List.finRange L).map (fun i => ((f i).map Prod.snd,i.val)) := by
    apply List.ext_getElem
    · simp
    · intro n h₁ h₂
      simp
  change ((List.ofFn fun i : Fin L => (f i).map Prod.snd).zipIdx.filterMap _) = _
  rw [seq, List.filterMap_map]
  conv_rhs => rw [← recover_ordered_rows xs ordered]
  rw [List.map_filterMap]
  apply List.filterMap_congr
  intro i _
  change ((f i).map Prod.snd).map (fun v => (i.val,v)) = (f i).map (fun p => (p.1.val,p.2))
  cases hf : f i with
  | none => rfl
  | some a =>
    have key : a.1 = i := beq_iff_eq.mp (List.find?_some (p := fun (x : Fin L × A) => x.1 == i) hf)
    simp [key]
private theorem canonical_visible_rows {A G : Type} {L : Nat} (H : Fin L → G) (xs : List (Fin L × A))
    (ordered : xs.Pairwise (fun a b => a.1 < b.1)) :
    ((List.ofFn H).zip (List.ofFn fun i : Fin L => (xs.find? (fun p => p.1 == i)).map Prod.snd)).filterMap
        (fun p => p.2.map fun a => (p.1,a)) = xs.map (fun p => (H p.1,p.2)) := by
  let f := fun i : Fin L => xs.find? (fun p => p.1 == i)
  have matched : (List.ofFn H).zip (List.ofFn fun i : Fin L => (f i).map Prod.snd) =
      (List.finRange L).map (fun i => (H i,(f i).map Prod.snd)) := by
    apply List.ext_getElem
    · simp
    · intro n h₁ h₂
      simp
  change (((List.ofFn H).zip (List.ofFn fun i => (f i).map Prod.snd)).filterMap _) = _
  rw [matched,List.filterMap_map]
  conv_rhs => rw [← recover_ordered_rows xs ordered]
  rw [List.map_filterMap]
  apply List.filterMap_congr
  intro i _
  change ((f i).map Prod.snd).map (fun v => (H i,v)) = (f i).map (fun x => (H x.1,x.2))
  cases hf : f i with
  | none => rfl
  | some a =>
    have key : a.1 = i := beq_iff_eq.mp (List.find?_some (p := fun (x : Fin L × A) => x.1 == i) hf)
    simp [key]


/-- Original-index complement of the disclosed byte rows, as in CD-7. -/
private def undisclosedPositions {A : Type} {L : Nat} (xs : List (Fin L × A)) : List Nat :=
  (List.range L).filter (fun j => decide (j ∉ xs.map (fun p => p.1.val)))

private theorem undisclosedPositions_eq {A : Type} {L : Nat} (xs : List (Fin L × A)) :
    undisclosedPositions xs = (List.range L).filter fun j =>
      ((List.ofFn fun i : Fin L => (xs.find? (fun p => p.1 == i)).map Prod.snd).getD j none).isNone := by
  apply List.filter_congr
  intro j hj
  have within := List.mem_range.mp hj
  simp only [List.getD, List.getElem?_ofFn, within, dite_true,Option.getD_some]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.mem_map,not_exists,
    Option.isNone_iff_eq_none,Option.map_eq_none_iff,List.find?_eq_none,beq_iff_eq]
  constructor
  · intro missing p hm he
    exact missing p ⟨hm,congrArg Fin.val he⟩
  · intro missing p ⟨hm,he⟩
    exact missing p hm (Fin.ext he)

/-- Interpret the source's BLS elements as the specified BLS12-381 subgroup
    and reduce its unsigned scalar words modulo the BLS group order. -/
noncomputable def canonicalCD7 : CD7RecomputeInterpretation BlsG1 where
  point := id
  add := (· + ·)
  mul := fun point word => (word : BLSScalar) • point
  pointAdd := fun _ _ => rfl
  pointMul := fun _ _ => rfl
  identity := 0
  neg := (- ·)
  pointIdentity := rfl
  pointNeg := fun _ => rfl

/-- Assemble the CD-7 operands directly from ordered disclosure rows, issuer
    parameters, original BBS proof words, and registered commitment positions.
    Each opening response is paired with the message response at the position
    of its own signed index in the undisclosed list. -/
def wireCD7Inputs {L undisclosed committed : Nat} (generators : Socket.SigGens BlsG1 L)
    (pedersen : Socket.PedGens BlsG1) (domain : BLSScalar) (disclosed : List (Fin L × BLSScalar))
    (indexes : Fin committed → Fin L) (words : BbsProofWords undisclosed committed)
    (presentationHeader : Octets) : CD7ChallengeInputs BlsG1 :=
  let u := undisclosedPositions disclosed
  let cidx := (List.ofFn indexes).map Fin.val
  let points := List.ofFn words.commitments
  let pf := words.nativeProof
  { recompute := {
      Abar := words.firstPoints 0, Bbar := words.firstPoints 1, D := words.firstPoints 2
      P1 := generators.P1, Q1 := generators.Q1, Y0 := pedersen.Y0, Y1 := pedersen.Y1
      domain := domain.val, c := pf.c.val, ehat := pf.ehat.val, r1hat := pf.r1hat.val, r3hat := pf.r3hat.val
      visible := disclosed.map (fun p => (generators.H p.1,p.2.val))
      hidden := (u.zip pf.mhat).map (fun p => ((List.ofFn generators.H).getD p.1 0,p.2.val))
      committed := (List.range committed).map fun i =>
        (points.getD i 0,(pf.mhat.getD (u.idxOf (cidx.getD i 0)) 0).val,(pf.shat.getD i 0).val) }
    disclosed := disclosed.map fun p => (p.1.val,p.2.val)
    commitmentIndexes := cidx
    commitments := points
    presentationHeader := presentationHeader }

/-- The original public challenge is equal byte-for-byte before hashing.
    Domain provisioning and caller-selected generators are explicit inputs. -/
theorem readBbsVerifierInput_wireCD7 {limbs coreCount L : Nat} {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L} {nonce input : ByteArray} {scope : PresentationScope L}
    {mapper : DisclosureScalarMap L} {envelope : Octets}
    {r : RetainedPresentationEPH cfg request nonce scope mapper envelope input}
    {generators : Socket.SigGens BlsG1 L} {pedersen : Socket.PedGens BlsG1} {hash : BbsHashToScalar}
    {prepared : BbsVerifierInput} (read : readBbsVerifierInput r generators pedersen hash = some prepared) :
    ∃ words, readBbsProofWords L r.credential.disclosed.length coreCount r.credential.bbsProof = some words ∧
      let src := wireCD7Inputs generators pedersen prepared.statement.domain r.credentialMatch.disclosures
        request.layout.indexes words (framePresentationHeader (octets nonce) scope.context)
      canonicalCD7.ChallengeAgreement src prepared ∧
      canonicalCD7.challengePreimage serializeG1 src = prepared.challengePayload := by
  unfold readBbsVerifierInput at read
  dsimp only at read
  split at read
  next => cases read
  next =>
    obtain ⟨words,hWords,h⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨d,_,eq⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj eq
    refine ⟨words,hWords,?_⟩
    dsimp only
    let xs := r.credentialMatch.disclosures
    have order := readDisclosures_ascending r.credentialMatch.disclosed
    let target : BbsVerifierInput :=
      ⟨⟨generators.P1,generators.Q1,List.ofFn generators.H,pedersen.Y0,pedersen.Y1,d,
        List.ofFn (fun i : Fin L => (xs.find? (fun p => p.1 == i)).map Prod.snd),
        (List.ofFn request.layout.indexes).map Fin.val,words.firstPoints 0,words.firstPoints 1,words.firstPoints 2,
        List.ofFn words.commitments,framePresentationHeader (octets nonce) scope.context⟩,words.nativeProof,r.retained.2.issuer⟩
    let source := wireCD7Inputs generators pedersen d xs request.layout.indexes words target.statement.ctx
    change canonicalCD7.ChallengeAgreement source target ∧ canonicalCD7.challengePreimage serializeG1 source = target.challengePayload
    have u : undisclosedPositions xs = Agm.Bbs.undisc target.statement := by
      simpa only [Agm.Bbs.undisc,target,List.length_ofFn] using undisclosedPositions_eq xs
    have agree : canonicalCD7.ChallengeAgreement source target := by
      constructor
      · refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_,?_,?_⟩
        · exact ZMod.natCast_zmod_val words.nativeProof.c
        · exact ZMod.natCast_zmod_val words.nativeProof.ehat
        · exact ZMod.natCast_zmod_val words.nativeProof.r1hat
        · exact ZMod.natCast_zmod_val words.nativeProof.r3hat
        · simp only [source,wireCD7Inputs,CD7RecomputeInterpretation.mappedTerm,canonicalCD7,List.map_map,
            Function.comp_def,id_eq,ZMod.natCast_zmod_val,target]
          exact (canonical_visible_rows generators.H xs order).symm
        · simp only [source,wireCD7Inputs,CD7RecomputeInterpretation.mappedTerm,canonicalCD7,List.map_map,
            Function.comp_def,id_eq,ZMod.natCast_zmod_val,u,target]
        · simp only [source,wireCD7Inputs,CD7RecomputeInterpretation.mappedCommitment,canonicalCD7,List.map_map,
            Function.comp_def,id_eq,ZMod.natCast_zmod_val,u,Agm.Bbs.posU,target,List.length_ofFn]
      · simp only [source,wireCD7Inputs,target,bbsDisclosedRecords,canonical_disclosed_records xs order,
          List.map_map,Function.comp_def]
      · rfl
      · simp [source,wireCD7Inputs,canonicalCD7,target]
      · rfl
    exact ⟨agree,canonicalCD7.challengePreimage_eq serializeG1 (fun _ => rfl) source target agree⟩

end DeviceBinding.AcceptedTranscript

#print axioms DeviceBinding.AcceptedTranscript.readBbsVerifierInput_wireCD7
