-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.AcceptedBbsVerification
import DeviceBinding.AcceptedConcreteDeviceCheck
import Agm.Proofs.BbsMeaning

namespace DeviceBinding.AcceptedTranscript

open Socket Star Finset

set_option exponentiation.threshold 1024

section TranscriptDifference

variable {F G Stmt Proof Commit : Type} [Field F] [AddCommGroup G] [Module F G]
variable {fs : CompactFS Stmt Proof Commit F} (linear : Agm.LinForm F G fs)

/-- The response difference divided by the challenge difference, in the
    existing linear verifier's response order. -/
def transcriptDifference (s : Stmt) (a b : Proof) (i : Fin (linear.cols s)) : F :=
  (fs.chal s a - fs.chal s b)⁻¹ * (linear.resp s a i - linear.resp s b i)

/-- Subtracting the checked verifier equations proves the witness equation
    for a transcript pair with the same carried public data. -/
theorem transcriptDifference_rel (verifier : linear.Verifier) (rows : linear.RowAssemble)
    {s : Stmt} {a b : Proof} (pair : fs.TranscriptPair s a b)
    (carry : linear.carry s a = linear.carry s b) : linear.Rel s a (transcriptDifference linear s a b) := by
  obtain ⟨ha, hb, hfirst, hchallenge⟩ := pair
  intro row
  have hRow := congrArg (fun commit => linear.row s commit row) hfirst
  rw [verifier s a ha, verifier s b hb] at hRow
  have readRow (gs : List G) (v : Fin (linear.rows s) → G) :
      linear.row s (linear.assemble s gs v) row = v row := congrFun (rows s gs v) row
  simp only [readRow, ← carry] at hRow
  have hDiff : (∑ i, (linear.resp s a i - linear.resp s b i) • linear.base s (linear.carry s a) row i) =
      (fs.chal s a - fs.chal s b) • linear.target s (linear.carry s a) row := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    linear_combination (norm := module) hRow
  unfold transcriptDifference
  simp only [mul_smul]
  rw [← Finset.smul_sum, hDiff, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hchallenge), one_smul]

end TranscriptDifference

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]

/-- The second transcript may come from the ROM fork or an existing AGM
    extraction. It shares the full native statement and recomputed first
    message, and its challenge differs from the original one. -/
theorem bbsTranscriptDifference_rel (pd : Agm.Bbs.PairingData BLSScalar BlsG1 BlsG2 GT)
    {s : Agm.Bbs.Stmt BLSScalar BlsG1 Octets} {a b : Agm.Bbs.Proof BLSScalar}
    (pair : (Agm.Bbs.fs pd).TranscriptPair s a b) :
    (Agm.Bbs.lin pd).Rel s a (transcriptDifference (Agm.Bbs.lin pd) s a b) :=
  transcriptDifference_rel _ (Agm.Bbs.verifier pd) (Agm.Bbs.rowAssemble pd) pair rfl

abbrev NativeBbsStatement := Agm.Bbs.Stmt BLSScalar BlsG1 Octets

/-- The native BBS statement uses the same fixed generators and ordered
    signed positions as the socket's typed projection. -/
structure BbsSocketView {L : Nat} (sg : SigGens BlsG1 L) (pg : PedGens BlsG1)
    (s : NativeBbsStatement) where
  indexes : List (Fin L)
  p1 : s.P1 = sg.P1
  q1 : s.Q1 = sg.Q1
  hs : s.H = List.ofFn sg.H
  y0 : s.Y0 = pg.Y0
  y1 : s.Y1 = pg.Y1
  signedIndexes : s.cidx = indexes.map Fin.val

/-- The socket's disclosure table is read from the native statement at
    every original signed index. -/
def bbsSocketDisclosures (L : Nat) (s : NativeBbsStatement) : List (Fin L × BLSScalar) :=
  (List.finRange L).filterMap fun index =>
    (s.disclosed.getD index.val none).map (fun value => (index, value))

private def bbsMessages (L : Nat) (s : NativeBbsStatement) (w : Fin (Agm.Bbs.cols s) → BLSScalar) :
    Fin L → BLSScalar := fun j => (Agm.Bbs.msgs s w).getD j.val 0

private def bbsOpenings {L : Nat} {sg : SigGens BlsG1 L} {pg : PedGens BlsG1} {s : NativeBbsStatement}
    (view : BbsSocketView sg pg s) (w : Fin (Agm.Bbs.cols s) → BLSScalar) : List (BLSScalar × BLSScalar) :=
  view.indexes.mapIdx (fun b index => (bbsMessages L s w index, Agm.Bbs.sOpen s w b))

/-- The pair extractor uses only the native statement and two responses.
    Its three output alternatives are the socket's existing CD-10 format. -/
def extractBbsCore {L : Nat} {sg : SigGens BlsG1 L} {pg : PedGens BlsG1} {s : NativeBbsStatement}
    (pd : Agm.Bbs.PairingData BLSScalar BlsG1 BlsG2 GT)
    (view : BbsSocketView sg pg s) (a b : Agm.Bbs.Proof BLSScalar) : CoreResult BLSScalar BlsG1 L :=
  let w := transcriptDifference (Agm.Bbs.lin pd) s a b
  let e := Agm.Bbs.wE s w
  let m := bbsMessages L s w
  let A := Agm.Bbs.sigA s w
  if Agm.Bbs.wR1 s w = 0 then .key e
  else if A = 0 then .genRel m
  else .sig (bbsOpenings view w) m A e

private theorem bbsBm_eq {L : Nat} {sg : SigGens BlsG1 L} {pg : PedGens BlsG1} {s : NativeBbsStatement}
    (view : BbsSocketView sg pg s) (w : Fin (Agm.Bbs.cols s) → BLSScalar) :
    Agm.Bbs.Bm s (Agm.Bbs.msgs s w) = Socket.Bm sg s.domain (bbsMessages L s w) := by
  have hLength : s.H.length = L := by simp [view.hs]
  have hMessages : (Agm.Bbs.msgs s w).length = L := by simp [Agm.Bbs.msgs, Agm.Bbs.nL, hLength]
  unfold Agm.Bbs.Bm Socket.Bm
  rw [view.p1, view.q1, Agm.sum_zip_map _ _ 0 0 _ (hLength.trans hMessages.symm), hLength]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp [bbsMessages, view.hs]

private theorem bbsOpenings_sound {L : Nat} {sg : SigGens BlsG1 L} {pg : PedGens BlsG1} {s : NativeBbsStatement}
    (view : BbsSocketView sg pg s) (w : Fin (Agm.Bbs.cols s) → BLSScalar)
    (hLength : s.C.length = s.cidx.length)
    (hOpens : ∀ b < Agm.Bbs.nC s, s.C.getD b 0 =
      (Agm.Bbs.msgs s w).getD (s.cidx.getD b 0) 0 • s.Y0 + Agm.Bbs.sOpen s w b • s.Y1) :
    List.Forall₂ (Opens pg) s.C (bbsOpenings view w) ∧
      (bbsOpenings view w).map Prod.fst = view.indexes.map (bbsMessages L s w) := by
  have hCount : s.C.length = view.indexes.length := by simpa [view.signedIndexes] using hLength
  constructor
  · apply List.forall₂_of_length_eq_of_get (by simpa [bbsOpenings] using hCount)
    intro b hb hRight
    have hb' : b < view.indexes.length := hCount ▸ hb
    have hIdx : s.cidx.getD b 0 = view.indexes[b].val := by
      rw [view.signedIndexes, Agm.getD_lt _ _ _ (by simpa using hb'), List.getElem_map]
    have he := hOpens b hb
    rw [Agm.getD_lt _ _ _ hb, hIdx, view.y0, view.y1] at he
    simpa [bbsOpenings, Opens, bbsMessages] using he
  · apply List.ext_getElem (by simp [bbsOpenings])
    intro i hi hi'
    simp [bbsOpenings]

private theorem bbsMessages_disclosed {L : Nat} {s : NativeBbsStatement}
    (w : Fin (Agm.Bbs.cols s) → BLSScalar) (hL : s.H.length = L) :
    ∀ jv ∈ bbsSocketDisclosures L s, bbsMessages L s w jv.1 = jv.2 := by
  intro pair h
  obtain ⟨index, _, hi⟩ := List.mem_filterMap.mp h
  change (s.disclosed.getD index.val none).map (fun value => (index, value)) = some pair at hi
  cases hs : s.disclosed.getD index.val none with
  | none => rw [hs] at hi; cases hi
  | some value =>
    rw [hs] at hi
    cases Option.some.inj hi
    have hLength : (Agm.Bbs.msgs s w).length = L := by simp [Agm.Bbs.msgs, Agm.Bbs.nL, hL]
    have hIndex : index.val < (Agm.Bbs.msgs s w).length := by simpa only [hLength] using index.isLt
    unfold bbsMessages
    rw [Agm.getD_lt _ _ _ hIndex]
    simp only [Agm.Bbs.msgs, List.getElem_map, List.getElem_range, hs, Option.getD_some]

/-- The two checked native transcripts discharge the socket's CD-10 result.
    The remaining pairing hypotheses are honest-key generation and
    nondegeneracy at the configured base point. -/
theorem extractBbsCore_sound {L : Nat} {sg : SigGens BlsG1 L} {pg : PedGens BlsG1} {s : NativeBbsStatement}
    (pd : Agm.Bbs.PairingData BLSScalar BlsG1 BlsG2 GT) (view : BbsSocketView sg pg s)
    {x : BLSScalar} {a b : Agm.Bbs.Proof BLSScalar} (key : pd.W = x • pd.bp2)
    (nondegenerate : ∀ point : BlsG1, pd.pair point pd.bp2 = 0 → point = 0)
    (pair : (Agm.Bbs.fs pd).TranscriptPair s a b) :
    coreHolds sg pg x (fun _ : Unit => s.domain) (fun _ => s.C) (fun _ => view.indexes)
      (fun _ => bbsSocketDisclosures L s) () (extractBbsCore pd view a b) := by
  let w := transcriptDifference (Agm.Bbs.lin pd) s a b
  have hRel : (Agm.Bbs.lin pd).Rel s a w := bbsTranscriptDifference_rel pd pair
  have hCheck : Agm.Bbs.checks pd s a = true := pair.1
  obtain ⟨-, -, -, -, -, -, -, hC, -, -, hA0, -, hD0, -, -, -, -, -, -, hPair⟩ :=
    Agm.Bbs.checks_spec pd hCheck
  obtain ⟨hRow, _, _⟩ := Agm.Bbs.rel_rows pd hCheck hRel
  have hScale : (x + Agm.Bbs.wE s w) • s.Abar = Agm.Bbs.wR1 s w • s.D := by
    have hx := Agm.Bbs.pair_x pd key nondegenerate hPair
    unfold Agm.Bbs.wE Agm.Bbs.wR1
    linear_combination (norm := module) hRow + hx
  obtain ⟨hOpens, hResult⟩ := (Agm.Bbs.bbsMeaning pd) x s a w key nondegenerate hCheck hRel
  have hBm := bbsBm_eq view w
  unfold extractBbsCore
  dsimp only
  change coreHolds sg pg x _ _ _ _ ()
    (if Agm.Bbs.wR1 s w = 0 then .key (Agm.Bbs.wE s w)
      else if Agm.Bbs.sigA s w = 0 then .genRel (bbsMessages L s w)
      else .sig (bbsOpenings view w) (bbsMessages L s w) (Agm.Bbs.sigA s w) (Agm.Bbs.wE s w))
  split
  next hR1 =>
    change x + Agm.Bbs.wE s w = 0
    rw [hR1, zero_smul] at hScale
    exact (smul_eq_zero.mp hScale).resolve_right hA0
  next hR1 =>
    have hKey : x ≠ -Agm.Bbs.wE s w := by
      intro he
      rw [he, neg_add_cancel, zero_smul] at hScale
      exact hD0 ((smul_eq_zero.mp hScale.symm).resolve_left hR1)
    split
    next hA =>
      change Socket.Bm sg s.domain (bbsMessages L s w) = 0
      exact hBm.symm.trans ((hResult.resolve_left fun h => h.1 hA).resolve_left hKey)
    next hA =>
      refine ⟨(bbsOpenings_sound view w hC hOpens).1, (bbsOpenings_sound view w hC hOpens).2,
        bbsMessages_disclosed w (by simp [view.hs]), hA, ?_⟩
      rcases hResult with hSig | hRest
      · exact hSig.2.trans hBm
      · have hZero := hRest.resolve_left hKey
        have hScaleZero := (Agm.Bbs.rel_rows pd hCheck hRel).2.1
        have hDmul : Agm.Bbs.Bm s (Agm.Bbs.msgs s w) = Agm.Bbs.wR3 s w • s.D := by
          rw [Agm.Bbs.bm_split w (Agm.Bbs.checks_spec pd hCheck).1]
          unfold Agm.Bbs.wR3
          linear_combination (norm := module) hScaleZero
        rw [hZero] at hDmul
        have hR3 := (smul_eq_zero.mp hDmul.symm).resolve_right hD0
        exact (hA (by simp [Agm.Bbs.sigA, hR3])).elim

theorem readBbsVerifierInput_socketView {limbs coreCount L : Nat} {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L} {nonce input : ByteArray} {scope : PresentationScope L}
    {disclosureMap : DisclosureScalarMap L} {envelope : Octets}
    {r : RetainedPresentationEPH cfg request nonce scope disclosureMap envelope input}
    {sg : SigGens BlsG1 L} {pg : PedGens BlsG1} {hashToScalar : BbsHashToScalar}
    {prepared : BbsVerifierInput} (h : readBbsVerifierInput r sg pg hashToScalar = some prepared) :
    ∃ view : BbsSocketView sg pg prepared.statement, view.indexes = List.ofFn request.layout.indexes := by
  unfold readBbsVerifierInput at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨_, _, hNext⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, hResult⟩ := Option.bind_eq_some_iff.mp hNext
    cases Option.some.inj hResult
    exact ⟨⟨List.ofFn request.layout.indexes, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- The selected BBS proof and the retained EPH statement use the identical
    typed G1 commitment vector. The more restrictive BBS point policy and the
    EPH reader agree on every admitted original point word. -/
theorem readBbsVerifierInput_commitmentPoints {limbs coreCount L : Nat} {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L} {nonce input : ByteArray} {scope : PresentationScope L}
    {disclosureMap : DisclosureScalarMap L} {envelope : Octets}
    {r : RetainedPresentationEPH cfg request nonce scope disclosureMap envelope input}
    {sg : SigGens BlsG1 L} {pg : PedGens BlsG1} {hashToScalar : BbsHashToScalar}
    {prepared : BbsVerifierInput} (h : readBbsVerifierInput r sg pg hashToScalar = some prepared) :
    List.ofFn (DeviceCanonicalCodecs.Stmt.decoded
      (concreteBindingCodec (reps := cfg.reps) request nonce) r.retained.2.statement).coreCommitments =
      prepared.statement.C := by
  obtain ⟨proof, hProof, _, _, _, _, _, hC, _⟩ := readBbsVerifierInput_original h
  have hRead := r.credentialMatch.commitments
  change (readBbsProofWords L r.credential.disclosed.length coreCount r.credential.bbsProof).map
    BbsProofWords.commitmentBytes = some r.selected.credential.core.points at hRead
  rw [hProof] at hRead
  have hD : proof.commitmentBytes = r.selected.credential.core.points := Option.some.inj hRead
  obtain ⟨_, _, _, _, _, _, _, _, hPoints, _⟩ := readBbsProofWords_exact hProof
  rw [hD] at hPoints
  have hRelax : readVector (fun word => readBlsG1 true (bytes word)) 48 coreCount
      r.selected.credential.core.points = some proof.commitments :=
    readVector_refines (fun h => readBlsG1_relax_identity h) hPoints
  let tail := readBindingTail (limbs := limbs) (reps := cfg.reps) readP256Compressed (readBlsG1 true) readTomCompressed
  obtain ⟨parsed, selected, hParsed, hSelected, hCore⟩ :=
    retainedStatement_selectedCredential request nonce (readBlsG1 true) readTomCompressed tail r.retained.2.statement
  change readSelectedCredential request.credentialIndex (octets (DeviceCanonicalCodecs.Stmt.decoded
    (concreteBindingCodec (reps := cfg.reps) request nonce) r.retained.2.statement).env) = some selected at hSelected
  rw [(retainConcreteAnnexEnvelope_original r.retentionRead).2.1, r.selectionRead] at hSelected
  cases Option.some.inj hSelected
  have hSame : parsed.core.commitments = proof.commitments := by
    unfold readCore at hCore
    split at hCore
    · cases hCore
    · obtain ⟨_, _, hNext⟩ := Option.bind_eq_some_iff.mp hCore
      obtain ⟨points, hReadPoints, hResult⟩ := Option.bind_eq_some_iff.mp hNext
      exact (congrArg CoreView.commitments (Option.some.inj hResult)).symm.trans
        (Option.some.inj (hReadPoints.symm.trans hRelax))
  obtain ⟨parsed', hp, hd⟩ := retainedStatement request nonce (readBlsG1 true) readTomCompressed tail r.retained.2.statement
  have hParsedEq : parsed' = parsed := Option.some.inj (hp.symm.trans hParsed)
  have decoded : DeviceCanonicalCodecs.Stmt.decoded
    (concreteBindingCodec (reps := cfg.reps) request nonce) r.retained.2.statement = parsed.deviceMessage :=
    hd.trans (congrArg ParsedMessage.deviceMessage hParsedEq)
  rw [decoded, hC]
  exact congrArg List.ofFn hSame

/-- Read the original presentation, run its selected BBS verification and
    run the retained EPH proof with the supplied native device answer. -/
def checkBbsAndEph {limbs coreCount L : Nat} {profile : Profile} (cfg : TransferConfig)
    (request : RegisteredRequest limbs coreCount L) (nonce : ByteArray) (scope : PresentationScope L)
    (disclosureMap : DisclosureScalarMap L) (envelope : Octets) (input : ByteArray)
    (sg : SigGens BlsG1 L) (pg : PedGens BlsG1)
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (hashToScalar : BbsHashToScalar) (messageHash : ByteArray → P256Scalar)
    (answer : DeviceAnswer profile limbs cfg.reps cfg.bc) : Bool :=
  match retainPresentationEPH cfg request nonce scope disclosureMap envelope input with
  | none => false
  | some retained => checkRetainedBbs retained sg pg pairing bp2 hashToScalar &&
      checkConcreteEPH messageHash pg answer retained.retained.2.statement retained.retained.2.wire

/-- Combined acceptance produces one checked BBS and EPH input from the
    original wire. A genuine second native BBS transcript at the same
    statement then yields the socket's CD-10 extraction result. -/
theorem checkBbsAndEph_extracts {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
    {request : RegisteredRequest limbs coreCount L} {nonce input : ByteArray} {scope : PresentationScope L}
    {disclosureMap : DisclosureScalarMap L} {envelope : Octets}
    {sg : SigGens BlsG1 L} {pg : PedGens BlsG1}
    {pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT} {bp2 : BlsG2}
    {hashToScalar : BbsHashToScalar} {messageHash : ByteArray → P256Scalar}
    {answer : DeviceAnswer profile limbs cfg.reps cfg.bc}
    (accepted : checkBbsAndEph cfg request nonce scope disclosureMap envelope input
      sg pg pairing bp2 hashToScalar messageHash answer = true) :
    ∃ (retained : RetainedPresentationEPH cfg request nonce scope disclosureMap envelope input)
      (prepared : BbsVerifierInput) (view : BbsSocketView sg pg prepared.statement),
      retainPresentationEPH cfg request nonce scope disclosureMap envelope input = some retained ∧
      readBbsVerifierInput retained sg pg hashToScalar = some prepared ∧
      view.indexes = List.ofFn request.layout.indexes ∧
      List.ofFn (DeviceCanonicalCodecs.Stmt.decoded
        (concreteBindingCodec (reps := cfg.reps) request nonce) retained.retained.2.statement).coreCommitments =
        prepared.statement.C ∧
      (Agm.Bbs.fs ⟨pairing, bp2, retained.retained.2.issuer⟩).accepts prepared.statement prepared.proof
        prepared.proof.c = true ∧
      hashToScalar bbsChallengeDst prepared.challengePayload = some prepared.proof.c ∧
      nativeDeviceChecks p256_order_annihilates messageHash pg tomGT tomHT
        ((concreteBindingCodec (reps := cfg.reps) request nonce).nativeStatement retained.retained.2.statement cfg.bx)
        (⟨(concreteBindingCodec (reps := cfg.reps) request nonce).nativeFirst retained.retained.2.statement
          retained.retained.2.wire.first, retained.retained.2.wire.responses⟩, answer) ∧
      ∀ (x : BLSScalar) (second : Agm.Bbs.Proof BLSScalar),
        let pd : Agm.Bbs.PairingData BLSScalar BlsG1 BlsG2 GT := ⟨pairing, bp2, retained.retained.2.issuer⟩
        pd.W = x • bp2 → (∀ point : BlsG1, pairing point bp2 = 0 → point = 0) →
        (Agm.Bbs.fs pd).checks prepared.statement second = true →
        (Agm.Bbs.fs pd).firstMsg prepared.statement prepared.proof = (Agm.Bbs.fs pd).firstMsg prepared.statement second →
        prepared.proof.c ≠ second.c →
        coreHolds sg pg x (fun _ : Unit => prepared.statement.domain) (fun _ => prepared.statement.C)
          (fun _ => view.indexes) (fun _ => bbsSocketDisclosures L prepared.statement) ()
          (extractBbsCore pd view prepared.proof second) := by
  unfold checkBbsAndEph at accepted
  split at accepted
  · cases accepted
  next retained hRetained =>
    obtain ⟨hBbs, hEph⟩ := Bool.and_eq_true_iff.mp accepted
    obtain ⟨prepared, hPrep, hChecks, hChallenge⟩ := (checkRetainedBbs_iff _ _ _ _ _ _).mp hBbs
    obtain ⟨view, hIndexes⟩ := readBbsVerifierInput_socketView hPrep
    refine ⟨retained, prepared, view, hRetained, hPrep, hIndexes, readBbsVerifierInput_commitmentPoints hPrep,
      ?_, hChallenge,
      (checkConcreteEPH_iff _ _ _ _ _).mp hEph, ?_⟩
    · simpa [CompactFS.accepts, Agm.Bbs.fs] using hChecks
    · dsimp only
      intro x second key nondegenerate hSecond hFirst hDiff
      exact extractBbsCore_sound _ view key nondegenerate ⟨hChecks, hSecond, hFirst, hDiff⟩

end DeviceBinding.AcceptedTranscript
