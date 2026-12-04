-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsSourceWords
import DeviceBinding.BbsWireOperands
import DeviceBinding.PublicXmdWireEncoding
import DeviceBinding.RawOutputBoundPremises

namespace DeviceBinding.AcceptedTranscript

/-- The selected source rows before interpreting E1. Scalar values are the
canonical ACL2 integers from domain provisioning and disclosure mapping. -/
structure CD7SourceRows (E1 : Type) (L undisclosed committed : Nat) where
  generators : Socket.SigGens E1 L
  pedersen : Socket.PedGens E1
  domain : Nat
  disclosed : List (Fin L × Nat)
  indexes : Fin committed → Fin L
  words : CD5SourceWords E1 undisclosed committed
  header : Octets

namespace CD7SourceRows

variable {E1 : Type} {L undisclosed committed : Nat}

private def messageResponses (words : CD5SourceWords E1 undisclosed committed) : List Nat :=
  List.ofFn fun i : Fin undisclosed => words.responses ⟨3 + i.val, by omega⟩

private def openingResponses (words : CD5SourceWords E1 undisclosed committed) : List Nat :=
  List.ofFn fun i : Fin committed => words.openingsAndChallenge i.castSucc

/-- Direct assembly from CD-5, the sparse original-index arrays, the
registered generators and the chosen domain. -/
def inputs (rows : CD7SourceRows E1 L undisclosed committed) (identity : E1) : CD7ChallengeInputs E1 :=
  let u := undisclosedPositions rows.disclosed
  let cidx := (List.ofFn rows.indexes).map Fin.val
  let points := List.ofFn rows.words.commitments
  let mhat := messageResponses rows.words
  let shat := openingResponses rows.words
  { recompute := {
      Abar := rows.words.firstPoints 0, Bbar := rows.words.firstPoints 1, D := rows.words.firstPoints 2
      P1 := rows.generators.P1, Q1 := rows.generators.Q1, Y0 := rows.pedersen.Y0, Y1 := rows.pedersen.Y1
      domain := rows.domain, c := rows.words.openingsAndChallenge (Fin.last committed)
      ehat := rows.words.responses ⟨0, by omega⟩, r1hat := rows.words.responses ⟨1, by omega⟩
      r3hat := rows.words.responses ⟨2, by omega⟩
      visible := rows.disclosed.map (fun p => (rows.generators.H p.1,p.2))
      hidden := (u.zip mhat).map (fun p => ((List.ofFn rows.generators.H).getD p.1 identity,p.2))
      committed := (List.range committed).map fun i =>
        (points.getD i identity,mhat.getD (u.idxOf (cidx.getD i 0)) 0,shat.getD i 0) }
    disclosed := rows.disclosed.map fun p => (p.1.val,p.2)
    commitmentIndexes := cidx
    commitments := points
    presentationHeader := rows.header }

def nativeGenerators (rows : CD7SourceRows E1 L undisclosed committed) (point : E1 → BlsG1) :
    Socket.SigGens BlsG1 L :=
  ⟨point rows.generators.P1,point rows.generators.Q1,point ∘ rows.generators.H⟩

def nativePedersen (rows : CD7SourceRows E1 L undisclosed committed) (point : E1 → BlsG1) :
    Socket.PedGens BlsG1 :=
  ⟨point rows.pedersen.Y0,point rows.pedersen.Y1⟩

def nativeDisclosed (rows : CD7SourceRows E1 L undisclosed committed) : List (Fin L × BLSScalar) :=
  rows.disclosed.map fun p => (p.1,p.2)

/-- Interpret the source point fields without recomputing rows or changing
scalar words. -/
private def mapInputs {E2 : Type} (src : CD7ChallengeInputs E1) (point : E1 → E2) :
    CD7ChallengeInputs E2 :=
  ⟨{ Abar := point src.recompute.Abar, Bbar := point src.recompute.Bbar, D := point src.recompute.D,
      P1 := point src.recompute.P1, Q1 := point src.recompute.Q1,
      Y0 := point src.recompute.Y0, Y1 := point src.recompute.Y1,
      domain := src.recompute.domain, c := src.recompute.c, ehat := src.recompute.ehat,
      r1hat := src.recompute.r1hat, r3hat := src.recompute.r3hat,
      visible := src.recompute.visible.map fun p => (point p.1,p.2),
      hidden := src.recompute.hidden.map fun p => (point p.1,p.2),
      committed := src.recompute.committed.map fun p => (point p.1,p.2) },
    src.disclosed,src.commitmentIndexes,src.commitments.map point,src.presentationHeader⟩

private theorem val_cast {x : Nat} (range : x < blsOrder) : (x : BLSScalar).val = x := by
  let _ : NeZero blsOrder := ⟨by decide⟩
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt range]

private theorem map_getD {A B : Type} (xs : List A) (f : A → B) (i : Nat) (d : A) :
    (xs.map f).getD i (f d) = f (xs.getD i d) := by
  simp [List.getD]

private theorem cast_getD (xs : List Nat) (range : ∀ x ∈ xs, x < blsOrder) (i : Nat) :
    ((xs.map (fun x : Nat => (x : BLSScalar))).getD i 0).val = xs.getD i 0 := by
  rw [show (0 : BLSScalar) = (Nat.cast (0 : Nat)) by simp, map_getD]
  apply val_cast
  by_cases h : i < xs.length
  · rw [List.getD_eq_getElem _ _ h]
    exact range xs[i] (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (by omega)]
    decide

private theorem map_pair_zip {A B C : Type} (xs : List A) (ys : List B) (f : B → C) :
    xs.zip (ys.map f) = (xs.zip ys).map (fun p => (p.1,f p.2)) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih => cases ys <;> simp [ih]

private theorem nativeInputs (rows : CD7SourceRows E1 L undisclosed committed)
    (src : CD7RecomputeInterpretation E1) (encode : E1 → Octets)
    (responses : ∀ i, rows.words.responses i < blsOrder)
    (openings : ∀ i, rows.words.openingsAndChallenge i < blsOrder)
    (hDomain : rows.domain < blsOrder) (hDisclosed : ∀ p ∈ rows.disclosed, p.2 < blsOrder) :
    mapInputs (rows.inputs src.identity) src.point =
      wireCD7Inputs (rows.nativeGenerators src.point) (rows.nativePedersen src.point)
        (rows.domain : BLSScalar) rows.nativeDisclosed rows.indexes (rows.words.native encode src.point) rows.header := by
  have mhat : (rows.words.native encode src.point).nativeProof.mhat =
      (messageResponses rows.words).map (fun x : Nat => (x : BLSScalar)) := by
    rw [messageResponses,List.map_ofFn]
    rfl
  have shat : (rows.words.native encode src.point).nativeProof.shat =
      (openingResponses rows.words).map (fun x : Nat => (x : BLSScalar)) := by
    rw [openingResponses,List.map_ofFn]
    rfl
  have mhatRange : ∀ x ∈ messageResponses rows.words, x < blsOrder := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact responses _
  have shatRange : ∀ x ∈ openingResponses rows.words, x < blsOrder := by
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact openings _
  have u : undisclosedPositions rows.nativeDisclosed = undisclosedPositions rows.disclosed := by
    simp only [undisclosedPositions,nativeDisclosed,List.map_map]
    rfl
  simp only [mapInputs,inputs,wireCD7Inputs,CD7ChallengeInputs.mk.injEq,
    CD7RecomputeInputs.mk.injEq,mhat,shat,u]
  simp only [nativeGenerators,nativePedersen,nativeDisclosed,CD5SourceWords.native,
    Function.comp_apply,BbsProofWords.nativeProof, val_cast hDomain, val_cast (responses _),
    val_cast (openings _),true_and,List.map_map]
  refine ⟨⟨?_,?_,?_⟩,?_,List.map_ofFn,trivial⟩
  · apply List.map_congr_left
    intro p hp
    simp [val_cast (hDisclosed p hp)]
  · rw [map_pair_zip, List.map_map, ← List.map_ofFn]
    apply List.map_congr_left
    intro p hp
    have bound := mhatRange p.2 (List.of_mem_zip hp).2
    simp only [Function.comp_apply,val_cast bound, ← src.pointIdentity,map_getD]
  · have points : List.ofFn (src.point ∘ rows.words.commitments) =
        (List.ofFn rows.words.commitments).map src.point := List.map_ofFn.symm
    rw [points]
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, ← src.pointIdentity,map_getD,cast_getD _ mhatRange,cast_getD _ shatRange]
  · apply List.map_congr_left
    intro p hp
    simp [val_cast (hDisclosed p hp)]

private theorem sourceAgreement (src : CD7RecomputeInterpretation E1) (source : CD7ChallengeInputs E1)
    (target : BbsVerifierInput)
    (agree : canonicalCD7.ChallengeAgreement (mapInputs source src.point) target) :
    src.ChallengeAgreement source target := by
  have arith := agree.arithmetic
  refine ⟨?_,agree.disclosed,agree.commitmentIndexes,?_,agree.presentationHeader⟩
  · refine ⟨arith.abar,arith.bbar,arith.d,arith.p1,arith.q1,arith.y0,arith.y1,arith.domain,
      arith.c,arith.ehat,arith.r1hat,arith.r3hat,?_,?_,?_⟩
    · change List.map (fun p => (src.point p.1,(p.2 : BLSScalar))) source.recompute.visible = _
      simpa only [mapInputs,CD7RecomputeInterpretation.mappedTerm,canonicalCD7,
        List.map_map,Function.comp_def,id_eq] using arith.visible
    · change List.map (fun p => (src.point p.1,(p.2 : BLSScalar))) source.recompute.hidden = _
      simpa only [mapInputs,CD7RecomputeInterpretation.mappedTerm,canonicalCD7,
        List.map_map,Function.comp_def,id_eq] using arith.hidden
    · change List.map (fun p => (src.point p.1,(p.2.1 : BLSScalar),(p.2.2 : BLSScalar)))
          source.recompute.committed = _
      simpa only [mapInputs,CD7RecomputeInterpretation.mappedCommitment,canonicalCD7,
        List.map_map,Function.comp_def,id_eq] using arith.committed
  · simpa [mapInputs,canonicalCD7] using agree.commitments

/-- The selected source rows agree with the actual retained reader at
its original proof words, registration and provisioned scalar. -/
structure Registered {limbs : Nat} {cfg : TransferConfig}
    {request : RegisteredRequest limbs committed L} {nonce input : ByteArray} {scope : PresentationScope L}
    {mapper : DisclosureScalarMap L} {envelope : Octets}
    (r : RetainedPresentationEPH cfg request nonce scope mapper envelope input)
    (rows : CD7SourceRows E1 L (L-r.credential.disclosed.length) committed)
    (point : E1 → BlsG1) (generators : Socket.SigGens BlsG1 L) (pedersen : Socket.PedGens BlsG1)
    (domain : BLSScalar) : Prop where
  generators_eq : rows.nativeGenerators point = generators
  pedersen_eq : rows.nativePedersen point = pedersen
  domain_eq : rows.domain = domain.val
  disclosures_eq : rows.nativeDisclosed = r.credentialMatch.disclosures
  indexes_eq : rows.indexes = request.layout.indexes
  header_eq : rows.header = framePresentationHeader (octets nonce) scope.context

/-- Build the source challenge agreement from the original CD-5 tuple and
the registered indexed rows. The preimage is exactly the native CD-7 address. -/
theorem challengePreimage_of_registered {limbs : Nat} {cfg : TransferConfig}
    {request : RegisteredRequest limbs committed L} {nonce input : ByteArray} {scope : PresentationScope L}
    {mapper : DisclosureScalarMap L} {envelope : Octets}
    {r : RetainedPresentationEPH cfg request nonce scope mapper envelope input}
    (rows : CD7SourceRows E1 L (L-r.credential.disclosed.length) committed)
    (src : CD7RecomputeInterpretation E1) (encode : E1 → Octets)
    (hEncode : ∀ p, encode p = serializeG1 (src.point p))
    {generators : Socket.SigGens BlsG1 L} {pedersen : Socket.PedGens BlsG1} {hash : BbsHashToScalar}
    {prepared : BbsVerifierInput} (read : readBbsVerifierInput r generators pedersen hash = some prepared)
    (registered : rows.Registered r src.point generators pedersen prepared.statement.domain)
    (parse : readBbsProofWords L r.credential.disclosed.length committed r.credential.bbsProof =
      some (rows.words.native encode src.point))
    (responses : ∀ i, rows.words.responses i < blsOrder)
    (openings : ∀ i, rows.words.openingsAndChallenge i < blsOrder)
    (disclosures : ∀ p ∈ rows.disclosed, p.2 < blsOrder) :
    src.challengePreimage encode (rows.inputs src.identity) =
      canonicalCD7.challengePreimage serializeG1 (wireCD7Inputs generators pedersen prepared.statement.domain
        r.credentialMatch.disclosures request.layout.indexes (rows.words.native encode src.point)
        (framePresentationHeader (octets nonce) scope.context)) := by
  obtain ⟨words,proof,agrees,preimage⟩ := readBbsVerifierInput_wireCD7 read
  have sameWords := Option.some.inj (proof.symm.trans parse)
  subst words
  have domainRange : rows.domain < blsOrder := registered.domain_eq ▸ prepared.statement.domain.val_lt
  have sides := rows.nativeInputs src encode responses openings domainRange disclosures
  rw [registered.generators_eq,registered.pedersen_eq,registered.domain_eq,ZMod.natCast_zmod_val,
    registered.disclosures_eq,registered.indexes_eq,registered.header_eq] at sides
  have nativeAgreement := agrees
  rw [← sides] at nativeAgreement
  exact (src.challengePreimage_eq encode hEncode _ _ (sourceAgreement src _ _ nativeAgreement)).trans preimage.symm

private theorem octets_bytes (input : Octets) : octets (bytes input) = input := by
  simp [octets,bytes]

/-- The source scalar calculation is the very same three at-address SHA
reads over the native observation table. -/
theorem bbsChallengeReplyAt_sourceNat (table : ByteArray → BindingDigest) (payload : Octets) :
    bbsChallengeReplyAt table payload =
      (SharedShaXmd.sourceFixedExpand (fun key => table (bytes key)) payload bbsChallengeDst : BLSScalar) := by
  have reply := SharedShaXmd.fixedExpand_sourceWords (fun key => table (bytes key)) (bytes payload) (bytes bbsChallengeDst)
  simp only [octets_bytes,bytes_octets] at reply
  rw [bbsChallengeReplyAt,reply]

/-- The exact selected source pairing computes the native pairing clause on
the original decoded tuple, using the fixed issuer and BP2 point maps. -/
theorem pairing_of_registered {E2 Target GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (rows : CD7SourceRows E1 L undisclosed committed) (encode : E1 → Octets)
    (pairing : BlsPairingInterpretation E1 E2 Target GT) (issuer : E2) (registeredIssuer bp2 : BlsG2)
    (issuer_eq : pairing.g2 issuer = registeredIssuer) (bp2_eq : pairing.g2 pairing.sourceBP2 = bp2)
    (accepted : pairing.sourceCheck (rows.words.firstPoints 0) (rows.words.firstPoints 1) issuer) :
    pairing.pair ((rows.words.native encode pairing.g1).firstPoints 0) registeredIssuer =
      pairing.pair ((rows.words.native encode pairing.g1).firstPoints 1) bp2 := by
  simpa only [CD5SourceWords.native,Function.comp_apply,issuer_eq,bp2_eq] using pairing.pairing_of_sourceCheck accepted

/-- The selected source acceptance clauses give the three original-byte
operands of the native observed CD-7 check. The SHA equation states only
the source word over its actual address and shared primitive table. -/
theorem observedChecks_of_publicTables {E2 Target GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    {limbs : Nat} {cfg : TransferConfig}
    {request : RegisteredRequest limbs committed L} {nonce input : ByteArray} {scope : PresentationScope L}
    {mapper : DisclosureScalarMap L} {envelope : Octets}
    {r : RetainedPresentationEPH cfg request nonce scope mapper envelope input}
    (rows : CD7SourceRows E1 L (L-r.credential.disclosed.length) committed)
    (src : CD7RecomputeInterpretation E1) (encode : E1 → Octets)
    (hEncode : ∀ p, encode p = serializeG1 (src.point p))
    {generators : Socket.SigGens BlsG1 L} {pedersen : Socket.PedGens BlsG1} {hash : BbsHashToScalar}
    {prepared : BbsVerifierInput} (read : readBbsVerifierInput r generators pedersen hash = some prepared)
    (registered : rows.Registered r src.point generators pedersen prepared.statement.domain)
    (original : rows.words.frame encode = r.credential.bbsProof)
    (first : ∀ i, readBlsG1 false (bytes (encode (rows.words.firstPoints i))) = some (src.point (rows.words.firstPoints i)))
    (commitments : ∀ i, readBlsG1 false (bytes (encode (rows.words.commitments i))) = some (src.point (rows.words.commitments i)))
    (responses : ∀ i, 0 < rows.words.responses i ∧ rows.words.responses i < blsOrder)
    (openings : ∀ i, 0 < rows.words.openingsAndChallenge i ∧ rows.words.openingsAndChallenge i < blsOrder)
    (disclosures : ∀ p ∈ rows.disclosed, p.2 < blsOrder)
    (hDisclosed : r.credential.disclosed.length ≤ L)
    (hCommitted : committed ≤ L-r.credential.disclosed.length) (hWidth : L ≤ 128)
    (pairing : BlsPairingInterpretation E1 E2 Target GT) (g1_eq : pairing.g1 = src.point)
    (issuer : E2) (bp2 : BlsG2) (issuer_eq : pairing.g2 issuer = r.retained.2.issuer)
    (bp2_eq : pairing.g2 pairing.sourceBP2 = bp2)
    (acceptedPairing : pairing.sourceCheck (rows.words.firstPoints 0) (rows.words.firstPoints 1) issuer)
    (table : ByteArray → BindingDigest)
    (acceptedChallenge : SharedShaXmd.sourceFixedExpand (fun key => table (bytes key))
      (src.challengePreimage encode (rows.inputs src.identity)) bbsChallengeDst % blsOrder =
      rows.words.openingsAndChallenge (Fin.last committed)) :
    let words := rows.words.native encode src.point
    readBbsProofWords L r.credential.disclosed.length committed r.credential.bbsProof = some words ∧
      pairing.pair (words.firstPoints 0) r.retained.2.issuer = pairing.pair (words.firstPoints 1) bp2 ∧
      bbsChallengeReplyAt table (canonicalCD7.challengePreimage serializeG1
        (wireCD7Inputs generators pedersen prepared.statement.domain r.credentialMatch.disclosures
          request.layout.indexes words (framePresentationHeader (octets nonce) scope.context))) = words.nativeProof.c := by
  obtain ⟨_,_,parsed⟩ := rows.words.readBbsProofWords encode src.point original first commitments
    responses openings hDisclosed hCommitted hWidth
  dsimp only
  refine ⟨parsed,?_,?_⟩
  · have pair_eq := rows.pairing_of_registered encode pairing issuer r.retained.2.issuer bp2
      issuer_eq bp2_eq acceptedPairing
    rwa [g1_eq] at pair_eq
  · have payload_eq := rows.challengePreimage_of_registered src encode hEncode read registered parsed
      (fun i => (responses i).2) (fun i => (openings i).2) disclosures
    rw [← payload_eq,bbsChallengeReplyAt_sourceNat]
    change ((_ : Nat) : BLSScalar) = (rows.words.openingsAndChallenge (Fin.last committed) : BLSScalar)
    rw [← acceptedChallenge,ZMod.natCast_mod]

end CD7SourceRows

end DeviceBinding.AcceptedTranscript

#print axioms DeviceBinding.AcceptedTranscript.CD7SourceRows.challengePreimage_of_registered
#print axioms DeviceBinding.AcceptedTranscript.CD7SourceRows.bbsChallengeReplyAt_sourceNat
#print axioms DeviceBinding.AcceptedTranscript.CD7SourceRows.observedChecks_of_publicTables
