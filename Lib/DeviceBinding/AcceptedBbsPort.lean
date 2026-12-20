-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.AcceptedBbsExtraction

namespace DeviceBinding.AcceptedTranscript

open Socket Star

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

/-- The BBS statement fields that vary within a fixed request, issuer and
    generator configuration. `L` and `N` are the issuer arity and the count
    of the request's committed signed positions. -/
structure BbsPortStatement (L N : Nat) where
  disclosed : Fin L → Option BLSScalar
  Abar : BlsG1
  Bbar : BlsG1
  D : BlsG1
  commitments : Fin N → BlsG1
  domain : BLSScalar

/-- The recomputed first message has one commitment component per committed
    position. The type excludes truncation when serializing its list. -/
structure BbsPortFirst (N : Nat) where
  T1 : BlsG1
  T2 : BlsG1
  commitments : Fin N → BlsG1

/-- The BBS core's fixed request parameters, including the public signed
    positions and the nonce-bound presentation header. -/
structure BbsPortRequest (L N : Nat) where
  generators : SigGens BlsG1 L
  pedersen : PedGens BlsG1
  indexes : Fin N → Fin L
  header : Octets

/-- The port uses the existing native BBS statement. Configured values that
    do not occur directly in the hash payload are fixed by the request. -/
def BbsPortStatement.native {L N : Nat} (s : BbsPortStatement L N) (request : BbsPortRequest L N) :
    NativeBbsStatement :=
  ⟨request.generators.P1, request.generators.Q1, List.ofFn request.generators.H,
    request.pedersen.Y0, request.pedersen.Y1, s.domain, List.ofFn s.disclosed,
    List.ofFn (fun j => (request.indexes j).val), s.Abar, s.Bbar, s.D, List.ofFn s.commitments,
    request.header⟩

def BbsPortFirst.native {N : Nat} (first : BbsPortFirst N) : Agm.Bbs.Commit BlsG1 :=
  ⟨first.T1, first.T2, List.ofFn first.commitments⟩

/-- The existing Annex A.5.7.5 hash payload on the request's typed input. -/
def bbsPortPayload {L N : Nat} (request : BbsPortRequest L N)
    (s : BbsPortStatement L N) (first : BbsPortFirst N) : ByteArray :=
  bytes (bbsChallengePayload (s.native request) first.native)

private theorem serializeG1_injective : Function.Injective serializeG1 := by
  intro a b h
  apply Subtype.ext
  apply encodeBlsG1Point_injective
  have inverse (value : ByteArray) : bytes (octets value) = value := by cases value; rfl
  simpa only [serializeG1, inverse] using congrArg bytes h

private theorem serializeG1_length (p : BlsG1) : (serializeG1 p).length = 48 :=
  encodeBlsG1Point_length p.val

private theorem scalarWord_injective : Function.Injective
    (fun s : BLSScalar => frameUint 32 s.val) := by
  intro a b h
  have hw := congrArg unsigned h
  rw [unsigned_frameUint _ _ (a.val_lt.trans (by decide)),
    unsigned_frameUint _ _ (b.val_lt.trans (by decide))] at hw
  exact ZMod.val_injective _ hw

private theorem countWord_inj {a b : Nat} (ha : a < 256 ^ 8) (hb : b < 256 ^ 8)
    (h : frameUint 8 a = frameUint 8 b) : a = b := by
  have hword := congrArg unsigned h
  rwa [unsigned_frameUint _ _ ha, unsigned_frameUint _ _ hb] at hword

private theorem flatMap_eq_of_wordLength {A : Type} (frame : A → Octets)
    {width : Nat} (wordLength : ∀ x, (frame x).length = width)
    {left right : List A} (count : left.length = right.length)
    (itemInj : ∀ a ∈ left, ∀ b ∈ right, frame a = frame b → a = b)
    (h : left.flatMap frame = right.flatMap frame) : left = right := by
  induction left generalizing right with
  | nil => exact (List.length_eq_zero_iff.mp count.symm).symm
  | cons a rest ih =>
    cases right with
    | nil => simp at count
    | cons b tail =>
      obtain ⟨hFirst, hRest⟩ := List.append_inj h (by simp [wordLength])
      rw [itemInj a (by simp) b (by simp) hFirst]
      apply congrArg (List.cons b)
      apply ih (by simpa using count) (fun x hx y hy => itemInj x (by simp [hx]) y (by simp [hy])) hRest

private theorem bbsDisclosedRecord_mem {table : List (Option BLSScalar)} {i : Nat} {m : BLSScalar} :
    (i, m) ∈ bbsDisclosedRecords table ↔ table[i]? = some (some m) := by
  unfold bbsDisclosedRecords
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨value, j⟩, hm, he⟩
    cases value with
    | none => cases he
    | some value =>
      cases Option.some.inj he
      exact List.mk_mem_zipIdx_iff_getElem?.mp hm
  · intro hm
    exact ⟨(some m, i), List.mk_mem_zipIdx_iff_getElem?.mpr hm, rfl⟩

private theorem bbsDisclosedRecords_count (table : List (Option BLSScalar)) :
    (bbsDisclosedRecords table).length ≤ table.length := by
  unfold bbsDisclosedRecords
  simpa using List.length_filterMap_le (f := fun (value, index) =>
    value.map (fun scalar => (index, scalar))) (l := table.zipIdx)

private theorem bbsDisclosedRecord_index {L : Nat} {table : Fin L → Option BLSScalar}
    {entry : Nat × BLSScalar} (h : entry ∈ bbsDisclosedRecords (List.ofFn table)) : entry.1 < L := by
  have hm := bbsDisclosedRecord_mem.mp h
  by_contra! hBounds
  have hn : (List.ofFn table)[entry.1]? = none := List.getElem?_eq_none (by simpa using hBounds)
  rw [hn] at hm
  cases hm

private theorem bbsDisclosedRecords_ofFn_inj {L : Nat} {a b : Fin L → Option BLSScalar}
    (h : bbsDisclosedRecords (List.ofFn a) = bbsDisclosedRecords (List.ofFn b)) : a = b := by
  funext i
  have lookup (table : Fin L → Option BLSScalar) (value : BLSScalar) :
      (i.val, value) ∈ bbsDisclosedRecords (List.ofFn table) ↔ table i = some value := by
    simp [bbsDisclosedRecord_mem, i.isLt]
  cases ha : a i with
  | some value =>
    have hm := (lookup a value).mpr ha
    rw [h] at hm
    exact ((lookup b value).mp hm).symm
  | none =>
    cases hb : b i with
    | none => rfl
    | some value =>
      have hm := (lookup b value).mpr hb
      rw [← h] at hm
      have impossible := (lookup a value).mp hm
      rw [ha] at impossible
      cases impossible

private theorem frameBbsDisclosure_length (entry : Nat × BLSScalar) :
    (frameBbsDisclosure entry).length = 40 := by simp [frameBbsDisclosure, frameUint_length]

private theorem frameBbsDisclosure_inj {a b : Nat × BLSScalar} (ha : a.1 < 256 ^ 8) (hb : b.1 < 256 ^ 8)
    (h : frameBbsDisclosure a = frameBbsDisclosure b) : a = b := by
  obtain ⟨hi, hm⟩ := List.append_inj h (by simp [frameUint_length])
  exact Prod.ext (countWord_inj ha hb hi) (scalarWord_injective hm)

private theorem frameBbsCommitment_length (entry : Nat × BlsG1 × BlsG1) :
    (frameBbsCommitment entry).length = 104 := by
  simp [frameBbsCommitment, frameUint_length, serializeG1_length]

private theorem frameBbsCommitment_inj {a b : Nat × BlsG1 × BlsG1} (ha : a.1 < 256 ^ 8) (hb : b.1 < 256 ^ 8)
    (h : frameBbsCommitment a = frameBbsCommitment b) : a = b := by
  have hAppend : frameUint 8 a.1 ++ (serializeG1 a.2.1 ++ serializeG1 a.2.2) =
      frameUint 8 b.1 ++ (serializeG1 b.2.1 ++ serializeG1 b.2.2) := by
    simpa [frameBbsCommitment, List.append_assoc] using h
  obtain ⟨hi, hPoints⟩ := List.append_inj hAppend (by simp [frameUint_length])
  obtain ⟨hc, ht⟩ := List.append_inj hPoints (by simp [serializeG1_length])
  exact Prod.ext (countWord_inj ha hb hi) (Prod.ext (serializeG1_injective hc) (serializeG1_injective ht))

private theorem zip_ofFn_eq {F G : Type} {n : Nat} (a : Fin n → F) (b : Fin n → G) :
    (List.ofFn a).zip (List.ofFn b) = List.ofFn (fun i => (a i, b i)) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [List.getElem_zip]

private def statementPoints {L N : Nat} (s : BbsPortStatement L N) (first : BbsPortFirst N) : List BlsG1 :=
  [s.Abar, s.Bbar, s.D, first.T1, first.T2]

private def commitmentRecords {L N : Nat} (r : BbsPortRequest L N) (s : BbsPortStatement L N)
    (first : BbsPortFirst N) : List (Nat × BlsG1 × BlsG1) :=
  List.ofFn fun i => ((r.indexes i).val, s.commitments i, first.commitments i)

private theorem bbsPortPayload_blocks {L N : Nat} (r : BbsPortRequest L N)
    (s : BbsPortStatement L N) (first : BbsPortFirst N) :
    octets (bbsPortPayload r s first) =
      frameUint 8 (bbsDisclosedRecords (List.ofFn s.disclosed)).length ++
      ((bbsDisclosedRecords (List.ofFn s.disclosed)).flatMap frameBbsDisclosure ++
      ((statementPoints s first).flatMap serializeG1 ++ (frameUint 32 s.domain.val ++
      (frameUint 8 N ++ ((commitmentRecords r s first).flatMap frameBbsCommitment ++
        (frameUint 8 r.header.length ++ r.header ++ frameUint 8 N ++ (List.ofFn s.commitments).flatMap serializeG1)))))) := by
  simp [bbsPortPayload, bbsChallengePayload, BbsPortStatement.native, BbsPortFirst.native, bytes, octets,
    zip_ofFn_eq, statementPoints, commitmentRecords, List.append_assoc]

/-- The challenge address identifies the varying statement and first message,
    including the presentation header, for any two bounded requests. -/
theorem bbsPortPayload_inj_headers {L N : Nat} (r tRequest : BbsPortRequest L N) (bound : L ≤ 128)
    {s t : BbsPortStatement L N} {first next : BbsPortFirst N}
    (h : bbsPortPayload r s first = bbsPortPayload tRequest t next) :
    s = t ∧ first = next ∧ r.header = tRequest.header := by
  have hBytes := congrArg octets h
  rw [bbsPortPayload_blocks, bbsPortPayload_blocks] at hBytes
  obtain ⟨hCount, hBytes⟩ := List.append_inj hBytes (by simp [frameUint_length])
  have countBound (z : BbsPortStatement L N) :
      (bbsDisclosedRecords (List.ofFn z.disclosed)).length < 256 ^ 8 :=
    (bbsDisclosedRecords_count _).trans_lt (by simp only [List.length_ofFn]; omega)
  have hDisclosuresCount := countWord_inj (countBound s) (countBound t) hCount
  obtain ⟨hDisclosures, hBytes⟩ := List.append_inj hBytes (by
    rw [flatMap_fixedLength _ frameBbsDisclosure_length, flatMap_fixedLength _ frameBbsDisclosure_length,
      hDisclosuresCount])
  have hDisclosureTable : s.disclosed = t.disclosed := bbsDisclosedRecords_ofFn_inj
    (flatMap_eq_of_wordLength _ frameBbsDisclosure_length hDisclosuresCount
      (fun a ha b hb => frameBbsDisclosure_inj
        ((bbsDisclosedRecord_index ha).trans (lt_of_le_of_lt bound (by decide)))
        ((bbsDisclosedRecord_index hb).trans (lt_of_le_of_lt bound (by decide)))) hDisclosures)
  obtain ⟨hPoints, hBytes⟩ := List.append_inj hBytes (by
    simp [statementPoints, serializeG1_length])
  have hFirsts := flatMap_eq_of_wordLength _ serializeG1_length (by simp [statementPoints])
    (fun _ _ _ _ he => serializeG1_injective he) hPoints
  obtain ⟨hDomain, hBytes⟩ := List.append_inj hBytes (by simp [frameUint_length])
  have hDomainEq := scalarWord_injective hDomain
  have hBytes := List.append_cancel_left hBytes
  obtain ⟨hCommitments, hHeaderBytes⟩ := List.append_inj hBytes (by
    simp [flatMap_fixedLength _ frameBbsCommitment_length, commitmentRecords])
  have indexBound (request : BbsPortRequest L N) {a : Nat × BlsG1 × BlsG1}
      {z : BbsPortStatement L N} {f : BbsPortFirst N}
      (ha : a ∈ commitmentRecords request z f) : a.1 < 256 ^ 8 := by
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp ha
    rw [← hi]
    exact (request.indexes i).isLt.trans (lt_of_le_of_lt bound (by decide))
  have hCommitmentsEq := flatMap_eq_of_wordLength _ frameBbsCommitment_length (by simp [commitmentRecords])
    (fun _ ha _ hb => frameBbsCommitment_inj (indexBound r ha) (indexBound tRequest hb)) hCommitments
  have hHeaderLen : r.header.length = tRequest.header.length := by
    have hLength := congrArg List.length hHeaderBytes
    simp only [List.length_append, frameUint_length, flatMap_fixedLength _ serializeG1_length,
      List.length_ofFn] at hLength
    omega
  simp only [List.append_assoc] at hHeaderBytes
  obtain ⟨_, hHeaderBytes⟩ := List.append_inj hHeaderBytes (by simp [frameUint_length])
  have hHeader := (List.append_inj hHeaderBytes hHeaderLen).1
  have hFunctions := List.ofFn_injective hCommitmentsEq
  have hC : s.commitments = t.commitments := funext (fun i => congrArg (fun x => x.2.1) (congrFun hFunctions i))
  have hCt : first.commitments = next.commitments := funext (fun i => congrArg (fun x => x.2.2) (congrFun hFunctions i))
  refine ⟨?_, ?_, hHeader⟩
  · cases s; cases t; simp_all [statementPoints]
  · cases first; cases next; simp_all [statementPoints]

/-- Fixed-request specialization of the variable-header address theorem. -/
theorem bbsPortPayload_inj {L N : Nat} (r : BbsPortRequest L N) (bound : L ≤ 128)
    {s t : BbsPortStatement L N} {first next : BbsPortFirst N}
    (h : bbsPortPayload r s first = bbsPortPayload r t next) : s = t ∧ first = next :=
  let fields := bbsPortPayload_inj_headers r r bound h
  ⟨fields.1, fields.2.1⟩

private def BbsPortFirst.ofNative (N : Nat) (first : Agm.Bbs.Commit BlsG1) : BbsPortFirst N :=
  ⟨first.T1, first.T2, fun i => first.Ct.getD i.val 0⟩

/-- Recompute the fixed-width first message from the existing BBS equations. -/
def bbsPortFirstMsg {L N : Nat} (r : BbsPortRequest L N) (s : BbsPortStatement L N)
    (proof : Agm.Bbs.Proof BLSScalar) : BbsPortFirst N :=
  BbsPortFirst.ofNative N (Agm.Bbs.firstMsg (s.native r) proof)

private theorem ofFn_getD_eq {A : Type} {n : Nat} {xs : List A} (d : A) (h : xs.length = n) :
    (List.ofFn fun i : Fin n => xs.getD i.val d) = xs := by
  apply List.ext_getElem (by simp [h])
  intro i hi hj
  rw [List.getElem_ofFn, Agm.getD_lt _ _ _ hj]

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]

/-- The actual BBS verifier in the scalar port's natural-number challenge
    representation. Its output first message has the request's fixed size. -/
def bbsPortFs {L N : Nat} (r : BbsPortRequest L N) (pd : Agm.Bbs.PairingData BLSScalar BlsG1 BlsG2 GT) :
    CompactFS (BbsPortStatement L N) (Agm.Bbs.Proof BLSScalar) (BbsPortFirst N) Nat where
  checks s proof := (Agm.Bbs.fs pd).checks (s.native r) proof
  firstMsg := bbsPortFirstMsg r
  chal _ proof := proof.c.val

theorem bbsPortFs_first_native {L N : Nat} (r : BbsPortRequest L N)
    (pd : Agm.Bbs.PairingData BLSScalar BlsG1 BlsG2 GT)
    (s : BbsPortStatement L N) (proof : Agm.Bbs.Proof BLSScalar) :
    ((bbsPortFs r pd).firstMsg s proof).native = (Agm.Bbs.fs pd).firstMsg (s.native r) proof := by
  change (BbsPortFirst.ofNative N (Agm.Bbs.firstMsg (s.native r) proof)).native =
    Agm.Bbs.firstMsg (s.native r) proof
  generalize he : Agm.Bbs.firstMsg (s.native r) proof = first
  have hLength : first.Ct.length = N := by rw [← he]; simp [Agm.Bbs.firstMsg, BbsPortStatement.native]
  cases first with
  | mk t1 t2 values =>
    change Agm.Bbs.Commit.mk t1 t2 (List.ofFn fun i : Fin N => values.getD i.val 0) = ⟨t1, t2, values⟩
    rw [ofFn_getD_eq 0 hLength]

theorem bbsPortFs_accepts {L N : Nat} (r : BbsPortRequest L N)
    (pd : Agm.Bbs.PairingData BLSScalar BlsG1 BlsG2 GT)
    (s : BbsPortStatement L N) (proof : Agm.Bbs.Proof BLSScalar) (answer : BLSScalar) :
    (bbsPortFs r pd).accepts s proof answer.val = (Agm.Bbs.fs pd).accepts (s.native r) proof answer := by
  change ((Agm.Bbs.fs pd).checks (s.native r) proof && decide (proof.c.val = answer.val)) =
    ((Agm.Bbs.fs pd).checks (s.native r) proof && decide (proof.c = answer))
  by_cases equality : proof.c = answer
  · simp [equality]
  · have hVal : proof.c.val ≠ answer.val := fun h => equality (ZMod.val_injective _ h)
    simp [equality, hVal]

theorem bbsPortFs_pair {L N : Nat} (r : BbsPortRequest L N)
    (pd : Agm.Bbs.PairingData BLSScalar BlsG1 BlsG2 GT)
    {s : BbsPortStatement L N} {a b : Agm.Bbs.Proof BLSScalar}
    (pair : (bbsPortFs r pd).TranscriptPair s a b) : (Agm.Bbs.fs pd).TranscriptPair (s.native r) a b := by
  refine ⟨pair.1, pair.2.1, ?_, ?_⟩
  · simpa only [bbsPortFs_first_native] using congrArg BbsPortFirst.native pair.2.2.1
  · intro equality
    exact pair.2.2.2 (congrArg ZMod.val equality)

/-- The concrete BBS slot uses the standard, injective Annex challenge
    payload on the fixed request's statement and first-message types. -/
def bbsScalarVerifierPort {L N : Nat} {Out : Type} (r : BbsPortRequest L N) (bound : L ≤ 128)
    (pd : Agm.Bbs.PairingData BLSScalar BlsG1 BlsG2 GT)
    (statement : Out → BbsPortStatement L N) (proof : Out → Agm.Bbs.Proof BLSScalar) : ScalarVerifierPort Out where
  Stmt := BbsPortStatement L N
  Proof := Agm.Bbs.Proof BLSScalar
  Commit := BbsPortFirst N
  fs := bbsPortFs r pd
  statement := statement
  proof := proof
  payload := bbsPortPayload r
  payload_inj _ _ _ _ := bbsPortPayload_inj r bound

/-- The socket's CD-10 inputs are the native proof's actual public fields. -/
def BbsPortStatement.socketView {L N : Nat} (r : BbsPortRequest L N) (s : BbsPortStatement L N) :
    BbsSocketView r.generators r.pedersen (s.native r) :=
  ⟨List.ofFn r.indexes, rfl, rfl, rfl, rfl, rfl, by simp [native, List.map_ofFn, Function.comp_def]⟩

/-- The scalar core port reuses the already proved extractor. The issuer
    identity is fixed for this port and its honest-key relation is explicit. -/
def bbsScalarCorePort {L N : Nat} {Out : Type} (r : BbsPortRequest L N) (bound : L ≤ 128)
    (pd : Agm.Bbs.PairingData BLSScalar BlsG1 BlsG2 GT)
    (statement : Out → BbsPortStatement L N) (proof : Out → Agm.Bbs.Proof BLSScalar)
    (I : Issuer BLSScalar BlsG1 L) (issuer : I.PK)
    (honestKey : ∀ k, issuer = I.pk k → pd.W = I.sk k • pd.bp2)
    (nondegenerate : ∀ point : BlsG1, pd.pair point pd.bp2 = 0 → point = 0) :
    ScalarCorePort (bbsScalarVerifierPort r bound pd statement proof) I r.pedersen where
  sg := r.generators
  commitments s := List.ofFn s.commitments
  committedIndexes _ := List.ofFn r.indexes
  disclosed s := bbsSocketDisclosures L (s.native r)
  domain s := s.domain
  pk _ := issuer
  extract s := extractBbsCore pd (s.socketView r)
  sound k s _ _ key pair :=
    extractBbsCore_sound pd (s.socketView r) (honestKey k key) nondegenerate (bbsPortFs_pair r pd pair)

/-- Fix the port to the issuer's configured generators and the nonce-bound
    header derived from the exact selected presentation context. -/
def configuredBbsPortRequest {limbs coreCount L : Nat} (request : RegisteredRequest limbs coreCount L)
    (nonce : ByteArray) (scope : PresentationScope L) (sg : SigGens BlsG1 L) (pg : PedGens BlsG1) :
    BbsPortRequest L coreCount :=
  ⟨sg, pg, request.layout.indexes, framePresentationHeader (octets nonce) scope.context⟩

/-- Read the varying fields of an existing native BBS statement into the
    concrete port's fixed-width representation. -/
def BbsPortStatement.ofNative (L N : Nat) (original : NativeBbsStatement) : BbsPortStatement L N :=
  ⟨fun i => original.disclosed.getD i.val none, original.Abar, original.Bbar, original.D,
    fun i => original.C.getD i.val 0, original.domain⟩

/-- Every successful native preparation fits the real scalar port types and
    agrees on its exact native statement. The arity bound follows from the
    wire proof reader. -/
theorem readBbsVerifierInput_fitsPort {limbs coreCount L : Nat} {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L} {nonce input : ByteArray} {scope : PresentationScope L}
    {disclosureMap : DisclosureScalarMap L} {envelope : Octets}
    {r : RetainedPresentationEPH cfg request nonce scope disclosureMap envelope input}
    {sg : SigGens BlsG1 L} {pg : PedGens BlsG1} {hashToScalar : BbsHashToScalar}
    {prepared : BbsVerifierInput} (h : readBbsVerifierInput r sg pg hashToScalar = some prepared) :
    L ≤ 128 ∧ (BbsPortStatement.ofNative L coreCount prepared.statement).native
      (configuredBbsPortRequest request nonce scope sg pg) = prepared.statement := by
  obtain ⟨_, hProof, _⟩ := readBbsVerifierInput_original h
  have width : L ≤ 128 := by
    unfold readBbsProofWords at hProof
    dsimp only at hProof
    split at hProof
    · cases hProof
    next hBound => exact le_of_not_gt (not_or.mp (not_or.mp hBound).2).2
  refine ⟨width, ?_⟩
  unfold readBbsVerifierInput at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, _, hNext⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, hResult⟩ := Option.bind_eq_some_iff.mp hNext
    cases Option.some.inj hResult
    simp [BbsPortStatement.ofNative, BbsPortStatement.native, configuredBbsPortRequest,
      List.map_ofFn, Function.comp_def]

/-- The selected original BBS proof reaches the real scalar port with the
    same statement, exact Annex hash bytes, and native verifier result. -/
theorem readBbsVerifierInput_portAccepts {limbs coreCount L : Nat} {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L} {nonce input : ByteArray} {scope : PresentationScope L}
    {disclosureMap : DisclosureScalarMap L} {envelope : Octets}
    {r : RetainedPresentationEPH cfg request nonce scope disclosureMap envelope input}
    {sg : SigGens BlsG1 L} {pg : PedGens BlsG1} {hashToScalar : BbsHashToScalar}
    {prepared : BbsVerifierInput} (h : readBbsVerifierInput r sg pg hashToScalar = some prepared)
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (accepted : checkBbsVerifierInput pairing bp2 hashToScalar prepared = true) :
    let r := configuredBbsPortRequest request nonce scope sg pg
    let s := BbsPortStatement.ofNative L coreCount prepared.statement
    let pd : Agm.Bbs.PairingData BLSScalar BlsG1 BlsG2 GT := ⟨pairing, bp2, prepared.issuer⟩
    bbsPortPayload r s (bbsPortFirstMsg r s prepared.proof) = bytes prepared.challengePayload ∧
      (bbsPortFs r pd).accepts s prepared.proof prepared.proof.c.val = true ∧
      hashToScalar bbsChallengeDst prepared.challengePayload = some prepared.proof.c := by
  dsimp only
  have hStmt := (readBbsVerifierInput_fitsPort h).2
  obtain ⟨hCheck, hChallenge⟩ := (checkBbsVerifierInput_iff pairing bp2 hashToScalar prepared).mp accepted
  refine ⟨?_, ?_, hChallenge⟩
  · unfold bbsPortPayload BbsVerifierInput.challengePayload
    let r := configuredBbsPortRequest request nonce scope sg pg
    let s := BbsPortStatement.ofNative L coreCount prepared.statement
    have hFirst := bbsPortFs_first_native r ⟨pairing, bp2, prepared.issuer⟩ s prepared.proof
    change (bbsPortFirstMsg r s prepared.proof).native = Agm.Bbs.firstMsg (s.native r) prepared.proof at hFirst
    change bytes (bbsChallengePayload (s.native r) (bbsPortFirstMsg r s prepared.proof).native) = _
    rw [hFirst, hStmt]
  · rw [bbsPortFs_accepts, hStmt]
    simpa [CompactFS.accepts, Agm.Bbs.fs] using hCheck

end DeviceBinding.AcceptedTranscript
