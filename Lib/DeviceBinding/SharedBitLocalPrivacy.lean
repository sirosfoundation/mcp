-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedBitVerifierPrivacy
import DeviceBinding.TransferHonestFailure
import DeviceBinding.SignatureRetry
import DeviceBinding.CanonicalSigningTarget

/-! # Complete local shared-bit privacy with a fixed challenge tape

The real branch prepares the transfer and on-curve first messages, keeps the
actual `s/r` through the salted retries, and prepares one link and one vector
of round first messages. All transfer candidate keys reuse that vector.
The tape is fixed conditional on `T`, `nh` and `K`, before it can read any
of the prepared proof first messages. The oracle-state proof must establish
when the actual derived lookup tape can be replaced by this one.
-/

namespace DeviceBinding.SharedBitLocalPrivacy

open OracleComp OracleSpec ENNReal MeasureTheory

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

/-- Fixed public context for one shared-bit device entry. The count of spare
sets is fixed before sampling. The fallback challenges are used only to read
first messages after all sets abort, when no responses are released. -/
structure Context (G1 Tom : Type) (cfg : TransferConfig) where
  Y0 : G1
  Y1 : G1
  GT : Tom
  HT : Tom
  stmt : PublicStatement G1
  cap : Nat
  sets : Nat
  message : (Fin stmt.commitments.length → Tom) → DeviceSignatureSalt → ByteArray
  digest : ByteArray → BindingDigest
  tape : (Fin stmt.commitments.length → Tom) → DeviceSignatureSalt → P256Point →
    Fin sets → ChallengeWords .sharedBit stmt.commitments.length cfg.reps cfg.bc
  fallback : ChallengeWords .sharedBit stmt.commitments.length cfg.reps cfg.bc

/-- The issued limbs, actual BBS openings and one honest signing secret. -/
structure Witness {G1 Tom : Type} {cfg : TransferConfig} (C : Context G1 Tom cfg) where
  m : Fin C.stmt.commitments.length → Nat
  s : Fin C.stmt.commitments.length → BLSScalar
  d : P256Scalar

/-- The first messages shared by the entered transfer candidates and the
responses of the final successful proof, when there is one. -/
structure BodyView (Tom : Type) where
  onCurve : OnCurve.First Tom
  linked : Tom × Tom
  link : PAAnnouncement Tom
  rounds : List (SMFirst Tom)
  responses : Option ((Fin 8 → TomScalar) × PAResponse TomScalar × List (SMResponse TomScalar))

/-- `none` is signature-cap exhaustion. On signature success the view retains
the root-building data and selection trace even if all transfer sets abort. -/
abbrev View (G1 Tom : Type) (limbs : Nat) := (Fin limbs → Tom) ×
  Option (DeviceSignatureSalt × P256Point × TransferSelectionView G1 Tom × BodyView Tom)

variable {G1 Tom : Type} {cfg : TransferConfig} [AddCommGroup G1] [Module BLSScalar G1]
  [AddCommGroup Tom] [Module TomScalar Tom]

private abbrev Rho (C : Context G1 Tom cfg) := Fin C.stmt.commitments.length → TomScalar
private abbrev Words (C : Context G1 Tom cfg) := ChallengeWords .sharedBit C.stmt.commitments.length cfg.reps cfg.bc

/-- Preserve the first messages, releasing the body responses on success. -/
def bodyView (accepted : Bool) (oc : OnCurve.LocalTranscript Tom)
    (link : LinkSMPrivacy.Transcript Tom) : BodyView Tom :=
  ⟨oc.1, link.C_W, link.link.1, link.rounds.map Prod.fst,
    if accepted then some (oc.2, link.link.2, link.rounds.map Prod.snd) else none⟩

/-- The Tom commitments used in the tagged device message and in transfer. -/
def tomValues (C : Context G1 Tom cfg) (w : Witness C) (rho : Rho C) : Fin C.stmt.commitments.length → Tom :=
  fun j => (w.m j : TomScalar) • C.GT + rho j • C.HT

private def tomFold (C : Context G1 Tom cfg) (T : Fin C.stmt.commitments.length → Tom) : Tom × Tom :=
  foldTom cfg.bx (List.ofFn T)

/-- The unblinded coordinates given by the exact fold of the issued limbs. -/
def limbCoordinates (C : Context G1 Tom cfg) (w : Witness C) : TomScalar × TomScalar :=
  let ms := List.ofFn w.m
  let k := ms.length / 2
  ((fromLimbs cfg.bx (ms.take k) : TomScalar), (fromLimbs cfg.bx (ms.drop k) : TomScalar))

private def foldedBlinders (C : Context G1 Tom cfg) (w : Witness C) (rho : Rho C) : TomScalar × TomScalar :=
  transferFoldedBlindings cfg.bx (C.stmt.commitments.length / 2) (List.ofFn fun j => (w.m j, rho j))

/-- Read the words of the selected set, or the fallback after all sets fail. -/
def selectedWords (C : Context G1 Tom cfg) (tape : List (Words C)) (tr : TransferSelectionView G1 Tom) : Words C :=
  if tr.selected.isSome then (tape[tr.entered.length - 1]?).getD C.fallback else C.fallback

omit [AddCommGroup G1] [Module BLSScalar G1] in
private theorem foldOpens (C : Context G1 Tom cfg) (w : Witness C) (rho : Rho C) :
    tomFold C (tomValues C w rho) = tomCommitPoint C.GT C.HT (limbCoordinates C w) (foldedBlinders C w rho) := by
  have paired : List.Forall₂ (fun T (v : Nat × TomScalar) => T = tomCommit C.GT C.HT ((v.1 : TomScalar), v.2))
      (List.ofFn (tomValues C w rho)) (List.ofFn fun j => (w.m j, rho j)) := by
    apply List.forall₂_of_length_eq_of_get (List.length_ofFn.trans List.length_ofFn.symm)
    intro i hi hj
    simp only [List.get_ofFn, tomValues, tomCommit_apply]
    rfl
  have ho := foldTom_opens cfg.bx C.GT C.HT paired
  simpa only [tomFold, limbCoordinates, foldedBlinders, transferFoldedValues, List.map_ofFn,
    List.length_ofFn, fromLimbs, Function.comp_def] using ho

private theorem finiteCurve {Q : P256Point} (hQ : Q ≠ 0) :
    (p256Coordinates Q).2 ^ 2 = (p256Coordinates Q).1 ^ 3 - 3 * (p256Coordinates Q).1 + p256B := by
  cases Q with
  | zero => exact (hQ rfl).elim
  | some x y hc =>
    have he := (p256Curve.equation_iff x y).mp hc.1
    change y ^ 2 + 0*x*y + 0*y = x ^ 3 + 0*x^2 + (-3)*x + p256B at he
    simpa [p256Coordinates, sub_eq_add_neg] using he

private noncomputable def prepareTransfers (C : Context G1 Tom cfg) (w : Witness C) (rho : Rho C) :=
  prepareTransferSets (fun i : Fin (C.stmt.commitments.length * cfg.reps) =>
    let j := (finProdFinEquiv.symm i).1
    prepareTransferEntry cfg C.Y0 C.Y1 C.GT C.HT (w.m j) (w.s j) (rho j)) C.sets

private noncomputable def prepareOC (C : Context G1 Tom cfg) (w : Witness C) (rho : Rho C) :=
  let F := tomFold C (tomValues C w rho)
  let rQ := foldedBlinders C w rho
  let Q := p256Coordinates (w.d • p256Generator)
  OnCurve.prepare C.GT C.HT F.1 F.2 Q.1 Q.2 rQ.1 rQ.2

private abbrev TransferReady (C : Context G1 Tom cfg) :=
  List (List (TransferPrepared G1 Tom (Fin (C.stmt.commitments.length * cfg.reps) → Fin cfg.challengeBound)))

private noncomputable def finishReal (C : Context G1 Tom cfg) (w : Witness C) (rho : Rho C)
    (transfers : TransferReady C) (oc : OnCurve.Prepared Tom) :
    Option DeviceSignatureWithScale → ProbComp (View G1 Tom C.stmt.commitments.length)
  | none => pure (tomValues C w rho, none)
  | some (salt, K, zeta) => do
    let T := tomValues C w rho
    let h := deviceSignatureRepresentative (C.digest (C.message T salt))
    let Q := w.d • p256Generator
    let W := Q + deviceH p256_order_annihilates h K
    let link ← LinkSMPrivacy.prepare C.GT C.HT (tomFold C T) Q W K h zeta (foldedBlinders C w rho)
    let tape := List.ofFn (C.tape T salt K)
    let tr := finalizeTransferSets transfers (sharedBitTransferTape tape)
    let chosen := selectedWords C tape tr
    pure (T, some (salt, K, tr, bodyView tr.selected.isSome
      (OnCurve.finalize (fieldChallenge chosen.onCurve : TomScalar) oc) (LinkSMPrivacy.finalize chosen link)))

private noncomputable def signature (C : Context G1 Tom cfg) (w : Witness C) (rho : Rho C) :=
  cappedDeviceSignatureWithScale w.d (C.message (tomValues C w rho)) C.digest C.cap

/-- The fixed-tape real procedure with its pre-challenge preparation order.
The raw private ECDSA witness is retained only inside the prover. -/
noncomputable def real (C : Context G1 Tom cfg) (w : Witness C) :
    ProbComp (View G1 Tom C.stmt.commitments.length) := do
  let rho ← $ᵗ Rho C
  let transfers ← prepareTransfers C w rho
  let oc ← prepareOC C w rho
  let reply ← signature C w rho
  finishReal C w rho transfers oc reply

private noncomputable def realOnWitnessedSignature (C : Context G1 Tom cfg) (w : Witness C) (rho : Rho C)
    (reply : Option DeviceSignatureWithScale) : ProbComp (View G1 Tom C.stmt.commitments.length) := do
  let transfers ← prepareTransfers C w rho
  let oc ← prepareOC C w rho
  finishReal C w rho transfers oc reply

private theorem real_swap_signature (C : Context G1 Tom cfg) (w : Witness C) :
    real C w =ᵈ (($ᵗ Rho C) >>= fun rho => signature C w rho >>= realOnWitnessedSignature C w rho) := by
  unfold real realOnWitnessedSignature
  refine EvalDistEq.rfl.bind fun rho => ?_
  refine (EvalDistEq.rfl.bind fun transfers =>
    OracleComp.EvalDistEq.bind_bind_swap (prepareOC C w rho) (signature C w rho)
      (finishReal C w rho transfers)).trans ?_
  exact OracleComp.EvalDistEq.bind_bind_swap (prepareTransfers C w rho) (signature C w rho)
    fun transfers reply => prepareOC C w rho >>= fun oc => finishReal C w rho transfers oc reply

private noncomputable def simTransfer (C : Context G1 Tom cfg) (T : Fin C.stmt.commitments.length → Tom)
    (tape : List (Words C)) : ProbComp (TransferSelectionView G1 Tom) :=
  transferSetSelect (fun i c => let j := (finProdFinEquiv.symm i).1
    transferObservedSim cfg C.Y0 C.Y1 C.GT C.HT (C.stmt.commitments.get j) (T j) c.val) (sharedBitTransferTape tape)

private noncomputable def simBody (C : Context G1 Tom cfg) (T : Fin C.stmt.commitments.length → Tom)
    (h : P256Scalar) (K : P256Point) (chosen : Words C) (accepted : Bool) : ProbComp (BodyView Tom) := do
  let F := tomFold C T
  let oc ← OnCurve.localSim C.GT C.HT F.1 F.2 p256B (fieldChallenge chosen.onCurve : TomScalar)
  let link ← LinkSMPrivacy.sim C.GT C.HT F K h chosen
  pure (bodyView accepted oc link)

private noncomputable def simOnSignature (C : Context G1 Tom cfg) (T : Fin C.stmt.commitments.length → Tom) :
    Option (DeviceSignatureSalt × P256Point) → ProbComp (View G1 Tom C.stmt.commitments.length)
  | none => pure (T, none)
  | some (salt, K) => do
    let h := deviceSignatureRepresentative (C.digest (C.message T salt))
    let tape := List.ofFn (C.tape T salt K)
    let tr ← simTransfer C T tape
    (fun body => (T, some (salt, K, tr, body))) <$>
      simBody C T h K (selectedWords C tape tr) tr.selected.isSome

/-- The public fixed-tape simulator for the whole local view, including
signature cap exhaustion and all-transfer failure. -/
noncomputable def sim (C : Context G1 Tom cfg) : ProbComp (View G1 Tom C.stmt.commitments.length) := do
  let rho ← $ᵗ Rho C
  let T := fun j => rho j • C.HT
  let reply ← cappedDeviceSignature (saltedSignatureAttempt idealDeviceSignaturePointAttempt (C.message T) C.digest) C.cap
  simOnSignature C T reply

/-- The selected message, with the original ordered EV-3 commitments. -/
abbrev statementAt (C : Context G1 Tom cfg) (T : Fin C.stmt.commitments.length → Tom)
    (salt : DeviceSignatureSalt) : PublicStatement G1 :=
  { C.stmt with message := C.message T salt }

/-- Readback of one successful public view into the exact parsed verifier.
The last entered transfer set is the one whose responses are released. -/
structure AcceptedView (C : Context G1 Tom cfg) (T : Fin C.stmt.commitments.length → Tom)
    (salt : DeviceSignatureSalt) (K : P256Point) (tr : TransferSelectionView G1 Tom)
    (transfers : List TransferPayload) (body : BodyView Tom) (c : Words C) where
  first : DeviceAnnouncements G1 Tom C.stmt.commitments.length cfg.reps
  response : DeviceResponses C.stmt.commitments.length cfg.reps
  noncePoint : first.noncePoint = K
  tom : first.tom = T
  transferFirst : tr.entered.getLast? = some (List.ofFn fun e : Fin (C.stmt.commitments.length * cfg.reps) =>
    let (j, i) := finProdFinEquiv.symm e
    (first.transferG1 j i, first.transferTom j i))
  transferResponse : transfers = List.ofFn fun e : Fin (C.stmt.commitments.length * cfg.reps) =>
    let (j, i) := finProdFinEquiv.symm e
    response.transfer j i
  onCurve : first.onCurve = body.onCurve
  linked : first.linkedPoint = body.linked
  link : first.link = body.link
  rounds : List.ofFn first.sm = body.rounds
  responses : body.responses = some (response.onCurve, response.link, List.ofFn response.sm)
  verifies : ParsedDeviceVerify p256_order_annihilates (deviceSignatureRepresentative ∘ C.digest)
    C.Y0 C.Y1 C.GT C.HT cfg (statementAt C T salt) first c response

/-- Every local simulator success has an accepted mode-1 proof at the
selected tape index, using exactly the announcements and responses in the
successful public view. -/
theorem sim_success_verifies (C : Context G1 Tom cfg) (hGT : C.GT ≠ 0)
    (hBits : cfg.bx = C.stmt.limbBits) (hAllowed : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (hCfg : cfg.Valid) (hCount : C.stmt.commitments.length = 2 * ((256 + cfg.bx - 1) / cfg.bx))
    {T : Fin C.stmt.commitments.length → Tom} {salt : DeviceSignatureSalt} {K : P256Point}
    {tr : TransferSelectionView G1 Tom} {body : BodyView Tom} {transfers : List TransferPayload}
    (ho : (T, some (salt, K, tr, body)) ∈ support (sim C)) (hs : tr.selected = some transfers) :
    ∃ c, 0 < tr.entered.length ∧ (List.ofFn (C.tape T salt K))[tr.entered.length - 1]? = some c ∧
      Nonempty (AcceptedView C T salt K tr transfers body c) := by
  unfold sim at ho
  simp only [mem_support_bind_iff] at ho
  obtain ⟨rho, _, signature, hsignature, ho⟩ := ho
  cases signature with
  | none => simp [simOnSignature] at ho
  | some sig =>
    obtain ⟨nh, K'⟩ := sig
    simp only [simOnSignature, mem_support_bind_iff, support_map, Set.mem_image] at ho
    obtain ⟨tr', htr, body', hbody, hView⟩ := ho
    cases hView
    let T := fun j => rho j • C.HT
    let tape := List.ofFn (C.tape T salt K)
    obtain ⟨hK, hh, hx⟩ := cappedIdealDeviceSignaturePoint_supported (C.message T) C.digest C.cap hsignature
    let entry (e : Fin (C.stmt.commitments.length * cfg.reps)) (c : Fin cfg.challengeBound) :=
      let j := (finProdFinEquiv.symm e).1
      transferObservedSim cfg C.Y0 C.Y1 C.GT C.HT (C.stmt.commitments.get j) (T j) c.val
    obtain ⟨c, first, response, hpos, hc, hlast, hresponse, hentries⟩ :=
      transferSetSelect_success entry (sharedBitTransferTape tape) htr hs
    let flat (w : Words C) (e : Fin (C.stmt.commitments.length * cfg.reps)) : Fin cfg.challengeBound :=
      let (j, i) := finProdFinEquiv.symm e
      w.transfer j i
    change (tape.map flat)[tr.entered.length - 1]? = some c at hc
    rw [List.getElem?_map] at hc
    cases ht : tape[tr.entered.length - 1]? with
    | none => simp [ht] at hc
    | some chosen =>
      have hc' : flat chosen = c := by simpa [ht] using hc
      subst c
      refine ⟨chosen, hpos, rfl, ?_⟩
      have hChosen : selectedWords C tape tr = chosen := by simp [selectedWords, hs, ht]
      change body ∈ support (simBody C T (deviceSignatureRepresentative (C.digest (C.message T salt))) K
        (selectedWords C tape tr) tr.selected.isSome) at hbody
      rw [hChosen, hs] at hbody
      simp only [simBody, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hbody
      obtain ⟨oc, hoc, link, hlink, rfl⟩ := hbody
      let Kentry (j : Fin C.stmt.commitments.length) (i : Fin cfg.reps) := first (finProdFinEquiv (j, i))
      let rEntry (j : Fin C.stmt.commitments.length) (i : Fin cfg.reps) := response (finProdFinEquiv (j, i))
      have hEntry (j : Fin C.stmt.commitments.length) (i : Fin cfg.reps) :
          (Kentry j i, some (rEntry j i)) ∈ support (transferObservedSim cfg C.Y0 C.Y1 C.GT C.HT
            (C.stmt.commitments.get j) (T j) (chosen.transfer j i).val) := by
        simpa only [Kentry, rEntry, entry, flat, Equiv.symm_apply_apply] using hentries (finProdFinEquiv (j, i))
      obtain ⟨a, r, hN, hT, hCW, hOC, hOCr, hL, hLr, hSM, hTr, hV⟩ :=
        sharedBitSimulatedBody_verifies (deviceSignatureRepresentative ∘ C.digest) C.Y0 C.Y1 C.GT C.HT
          (statementAt C T salt) chosen T K Kentry rEntry oc link hBits hAllowed hCfg hCount hK hGT hh hx hEntry hoc hlink
      have hSMa := congrArg (List.map Prod.fst) hSM
      have hSMr := congrArg (List.map Prod.snd) hSM
      simp only [List.map_ofFn] at hSMa hSMr
      change List.ofFn r.sm = link.rounds.map Prod.snd at hSMr
      refine ⟨⟨a, r, hN, hT, ?_, ?_, hOC, hCW, hL, hSMa, ?_, hV⟩⟩
      · rw [hlast]
        apply congrArg some
        apply congrArg List.ofFn
        funext e
        have he := (hTr (finProdFinEquiv.symm e).1 (finProdFinEquiv.symm e).2).1
        simpa only [Kentry, Prod.eta, Equiv.apply_symm_apply] using he.symm
      · rw [hresponse]
        apply congrArg List.ofFn
        funext e
        have he := (hTr (finProdFinEquiv.symm e).1 (finProdFinEquiv.symm e).2).2
        simpa only [rEntry, Prod.eta, Equiv.apply_symm_apply] using he.symm
      · change some (oc.2, link.link.2, link.rounds.map Prod.snd) = _
        rw [hOCr, hLr]
        exact congrArg (fun rs => some (oc.2, link.link.2, rs)) hSMr.symm

/-- The issued limbs are the coordinates of the signing key, and the public
commitments and generators give the usual profile openings. -/
structure Admitted (C : Context G1 Tom cfg) (w : Witness C) : Prop where
  secretNonzero : w.d ≠ 0
  limbed : ∀ j, w.m j < 2 ^ cfg.bx
  bbsOpens : ∀ j, C.stmt.commitments.get j = (w.m j : BLSScalar) • C.Y0 + w.s j • C.Y1
  coordinates : limbCoordinates C w = p256Coordinates (w.d • p256Generator)
  bbsSpan : ∃ f : BLSScalar, C.Y0 = f • C.Y1
  tomSpan : ∃ f : TomScalar, C.GT = f • C.HT

private theorem coordinatesOfCanonical {Q : P256Point} {xy : Nat × Nat}
    (h : p256CanonicalCoordinates Q = some xy) :
    p256Coordinates Q = ((xy.1 : TomScalar), (xy.2 : TomScalar)) := by
  cases Q with
  | zero => cases h
  | some x y hcurve =>
    change some (x.val, y.val) = some xy at h
    rw [← Option.some.inj h]
    simp only [p256Coordinates, ZMod.natCast_zmod_val]

/-- The issued little-endian enrollment supplies the exact folded key values
and limb bounds. The BBS statement must open at the same ordered indices. -/
theorem admitted_of_enrollment (C : Context G1 Tom cfg) (w : Witness C) (hd : w.d ≠ 0)
    (enrollment : DeviceEnrollment cfg.bx (w.d • p256Generator))
    (hIssued : List.ofFn w.m = enrollment.issuedLimbs)
    (hD : ∀ j, C.stmt.commitments.get j = (w.m j : BLSScalar) • C.Y0 + w.s j • C.Y1)
    (hY : ∃ f : BLSScalar, C.Y0 = f • C.Y1) (hT : ∃ f : TomScalar, C.GT = f • C.HT) : Admitted C w := by
  refine ⟨hd, ?_, hD, ?_, hY, hT⟩
  · intro j
    apply enrollment.issued.2.2.1 _
    rw [← hIssued]
    exact List.mem_ofFn.mpr ⟨j, rfl⟩
  · let k := (256 + cfg.bx - 1) / cfg.bx
    have hl : (List.ofFn w.m).length = 2 * k := by rw [hIssued]; exact enrollment.issued.2.1
    have hh : (List.ofFn w.m).length / 2 = k := by omega
    have hc := coordinatesOfCanonical enrollment.publicPoint
    rw [hc]
    have hi : enrollment.issuedLimbs.length / 2 = k :=
      (congrArg (fun (l : List Nat) => l.length / 2) hIssued).symm.trans hh
    simp only [limbCoordinates, hIssued, hi, keyXY]
    rfl

private noncomputable def realTransfer (C : Context G1 Tom cfg) (w : Witness C) (rho : Rho C)
    (tape : List (Words C)) : ProbComp (TransferSelectionView G1 Tom) :=
  transferSetSelect (fun i c => let j := (finProdFinEquiv.symm i).1
    transferObservedReal cfg C.Y0 C.Y1 C.GT C.HT (w.m j) (w.s j) (rho j) c.val) (sharedBitTransferTape tape)

private noncomputable def realFixedBody (C : Context G1 Tom cfg) (w : Witness C) (rho : Rho C)
    (salt : DeviceSignatureSalt) (K : P256Point) (zeta : P256Scalar)
    (tr : TransferSelectionView G1 Tom) : ProbComp (View G1 Tom C.stmt.commitments.length) := do
  let T := tomValues C w rho
  let h := deviceSignatureRepresentative (C.digest (C.message T salt))
  let Q := w.d • p256Generator
  let W := Q + deviceH p256_order_annihilates h K
  let F := tomFold C T
  let rQ := foldedBlinders C w rho
  let chosen := selectedWords C (List.ofFn (C.tape T salt K)) tr
  let oc ← OnCurve.localReal C.GT C.HT F.1 F.2 (p256Coordinates Q).1 (p256Coordinates Q).2 rQ.1 rQ.2
    (fieldChallenge chosen.onCurve : TomScalar)
  let link ← LinkSMPrivacy.real C.GT C.HT F Q W K h zeta rQ chosen
  pure (T, some (salt, K, tr, bodyView tr.selected.isSome oc link))

private theorem realFixed_eq (C : Context G1 Tom cfg) (w : Witness C) (rho : Rho C)
    (salt : DeviceSignatureSalt) (K : P256Point) (zeta : P256Scalar)
    (hW : w.d • p256Generator + deviceH p256_order_annihilates
      (deviceSignatureRepresentative (C.digest (C.message (tomValues C w rho) salt))) K = zeta • K) :
    realOnWitnessedSignature C w rho (some (salt, K, zeta)) =ᵈ
      realTransfer C w rho (List.ofFn (C.tape (tomValues C w rho) salt K)) >>= realFixedBody C w rho salt K zeta := by
  let T := tomValues C w rho
  let tape := List.ofFn (C.tape T salt K)
  let Q := w.d • p256Generator
  let h := deviceSignatureRepresentative (C.digest (C.message T salt))
  let W := Q + deviceH p256_order_annihilates h K
  let F := tomFold C T
  let state := prepareOC C w rho
  let prepared (tr : TransferSelectionView G1 Tom) : ProbComp (View G1 Tom C.stmt.commitments.length) := do
    let oc ← state
    let link ← LinkSMPrivacy.prepare C.GT C.HT F Q W K h zeta (foldedBlinders C w rho)
    let chosen := selectedWords C tape tr
    pure (T, some (salt, K, tr, bodyView tr.selected.isSome
      (OnCurve.finalize (fieldChallenge chosen.onCurve : TomScalar) oc) (LinkSMPrivacy.finalize chosen link)))
  let entry (i : Fin (C.stmt.commitments.length * cfg.reps)) :=
    let j := (finProdFinEquiv.symm i).1
    prepareTransferEntry cfg C.Y0 C.Y1 C.GT C.HT (w.m j) (w.s j) (rho j)
  have he := (prepareTransferSets_finalize entry (sharedBitTransferTape tape)).bind_left prepared
  have hlen : (sharedBitTransferTape tape).length = C.sets := (List.length_map ..).trans List.length_ofFn
  rw [bind_map_left, hlen] at he
  have hentry (i : Fin (C.stmt.commitments.length * cfg.reps)) (c : Fin cfg.challengeBound) :
      finalizeTransferEntry c <$> entry i =
        transferObservedReal cfg C.Y0 C.Y1 C.GT C.HT (w.m (finProdFinEquiv.symm i).1)
          (w.s (finProdFinEquiv.symm i).1) (rho (finProdFinEquiv.symm i).1) c.val :=
    prepareTransferEntry_at ..
  simp_rw [hentry] at he
  refine he.trans (EvalDistEq.rfl.bind fun tr => ?_)
  let chosen := selectedWords C tape tr
  change (state >>= fun oc => LinkSMPrivacy.prepare C.GT C.HT F Q W K h zeta (foldedBlinders C w rho) >>= fun link =>
    pure (T, some (salt, K, tr, bodyView tr.selected.isSome
      (OnCurve.finalize (fieldChallenge chosen.onCurve : TomScalar) oc) (LinkSMPrivacy.finalize chosen link)))) =ᵈ _
  unfold realFixedBody
  simp only [OnCurve.localReal, bind_map_left, bind_pure_comp]
  refine EvalDistEq.rfl.bind fun oc => ?_
  let tag (link : LinkSMPrivacy.Transcript Tom) : View G1 Tom C.stmt.commitments.length :=
    (T, some (salt, K, tr, bodyView tr.selected.isSome
      (OnCurve.finalize (fieldChallenge chosen.onCurve : TomScalar) oc) link))
  change ((tag ∘ LinkSMPrivacy.finalize chosen) <$>
        LinkSMPrivacy.prepare C.GT C.HT F Q W K h zeta (foldedBlinders C w rho)) =ᵈ
      tag <$> LinkSMPrivacy.real C.GT C.HT F Q W K h zeta (foldedBlinders C w rho) chosen
  have he := (LinkSMPrivacy.prepare_finalize C.GT C.HT F (Q := Q) h zeta (foldedBlinders C w rho) chosen hW).map tag
  rw [Functor.map_map] at he
  exact he

private theorem bindTV {A B : Type} [MeasurableSpace A] [DiscreteMeasurableSpace A] [MeasurableSpace B]
    (q : ProbComp A) (f g : A → ProbComp B) (epsilon : ℝ≥0∞)
    (h : ∀ a ∈ support q, measureETVDist (f a) (g a) ≤ epsilon) :
    measureETVDist (q >>= f) (q >>= g) ≤ epsilon := by
  refine (measureETVDist_bind_bind_le_lintegral _ _ _ Measurable.of_discrete Measurable.of_discrete
    (fun _ => epsilon) (ae_evalDist_of_forall_mem_support _ h)).trans ?_
  rw [lintegral_const]
  exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)

private noncomputable def bodyLoss : ℝ≥0∞ := 128 * (2 / ((p256Order - 1 : Nat) : ℝ≥0∞))

private theorem realFixedBody_tv (C : Context G1 Tom cfg) (w : Witness C) (rho : Rho C)
    (adm : Admitted C w) (salt : DeviceSignatureSalt) (K : P256Point) (zeta : P256Scalar)
    (tr : TransferSelectionView G1 Tom) (ho : some (salt, K, zeta) ∈ support (signature C w rho)) :
    letI : MeasurableSpace (View G1 Tom C.stmt.commitments.length) := ⊤
    measureETVDist (realFixedBody C w rho salt K zeta tr)
      ((fun body => (tomValues C w rho, some (salt, K, tr, body))) <$>
        simBody C (tomValues C w rho) (deviceSignatureRepresentative (C.digest (C.message (tomValues C w rho) salt)))
          K (selectedWords C (List.ofFn (C.tape (tomValues C w rho) salt K)) tr) tr.selected.isSome) ≤ bodyLoss := by
  let : MeasurableSpace (View G1 Tom C.stmt.commitments.length) := ⊤
  let : MeasurableSpace (OnCurve.LocalTranscript Tom) := ⊤
  let : MeasurableSpace (LinkSMPrivacy.Transcript Tom) := ⊤
  let T := tomValues C w rho
  let F := tomFold C T
  let Q := w.d • p256Generator
  let h := deviceSignatureRepresentative (C.digest (C.message T salt))
  let H := deviceH p256_order_annihilates h K
  let W := Q + H
  let rQ := foldedBlinders C w rho
  let chosen := selectedWords C (List.ofFn (C.tape T salt K)) tr
  have hQ : Q ≠ 0 := smul_ne_zero adm.secretNonzero p256Generator_ne_zero
  have hFold : F = tomCommitPoint C.GT C.HT (p256Coordinates Q) rQ :=
    (foldOpens C w rho).trans (congrArg (fun xy => tomCommitPoint C.GT C.HT xy rQ) adm.coordinates)
  obtain ⟨sig, hs, hp, hzeta, hh, hChord⟩ := cappedDeviceSignatureWithScale_supported adm.secretNonzero
    (C.message T) C.digest C.cap ho
  change Signing.verificationPoint p256Generator Q h sig = K at hp
  have hK : K ≠ 0 := by rw [← hp]; exact hs.2.2.1
  have hr : p256XModOrder K ≠ 0 := by rw [← hp]; exact hs.2.2.2 ▸ hs.1
  have hH : H ≠ 0 := smul_ne_zero (div_ne_zero hh hr) p256Generator_ne_zero
  have ⟨hz, hW⟩ := LinkSMPrivacy.signing_implies_link Q h sig hs
  change sig.2 / sig.1 ≠ 0 at hz
  change Q + deviceH p256_order_annihilates h (Signing.verificationPoint p256Generator Q h sig) =
    (sig.2 / sig.1) • Signing.verificationPoint p256Generator Q h sig at hW
  rw [hp, ← hzeta] at hW
  let tag (oc : OnCurve.LocalTranscript Tom) (link : LinkSMPrivacy.Transcript Tom) :
      View G1 Tom C.stmt.commitments.length := (T, some (salt, K, tr, bodyView tr.selected.isSome oc link))
  let realCont (oc : OnCurve.LocalTranscript Tom) :=
    tag oc <$> LinkSMPrivacy.real C.GT C.HT F Q W K h zeta rQ chosen
  let simCont (oc : OnCurve.LocalTranscript Tom) := tag oc <$> LinkSMPrivacy.sim C.GT C.HT F K h chosen
  change measureETVDist
    ((OnCurve.localReal C.GT C.HT F.1 F.2 (p256Coordinates Q).1 (p256Coordinates Q).2 rQ.1 rQ.2
      (fieldChallenge chosen.onCurve : TomScalar)) >>= fun oc => _ >>= (pure ∘ tag oc))
    ((fun x => (T, some (salt, K, tr, x))) <$> simBody C T h K chosen tr.selected.isSome) ≤ bodyLoss
  unfold simBody
  simp only [map_bind, bind_pure_comp, Functor.map_map, ← map_eq_bind_pure_comp]
  change measureETVDist
    ((OnCurve.localReal C.GT C.HT F.1 F.2 (p256Coordinates Q).1 (p256Coordinates Q).2 rQ.1 rQ.2
      (fieldChallenge chosen.onCurve : TomScalar)) >>= realCont)
    ((OnCurve.localSim C.GT C.HT F.1 F.2 p256B (fieldChallenge chosen.onCurve : TomScalar)) >>= simCont) ≤ bodyLoss
  have eOC := OnCurve.localReal_sim C.GT C.HT F.1 F.2 p256B (p256Coordinates Q).1 (p256Coordinates Q).2
    rQ.1 rQ.2 (fieldChallenge chosen.onCurve : TomScalar) adm.tomSpan (congrArg Prod.fst hFold)
    (congrArg Prod.snd hFold) (finiteCurve hQ)
  rw [Socket.measureETVDist_congr (eOC.bind_left realCont) EvalDistEq.rfl]
  refine bindTV _ _ _ _ fun oc _ => ?_
  change measureETVDist (tag oc <$> LinkSMPrivacy.real C.GT C.HT F Q W K h zeta rQ chosen)
    (tag oc <$> LinkSMPrivacy.sim C.GT C.HT F K h chosen) ≤ _
  have hn : zeta ≠ 0 := by rw [hzeta]; exact hz
  exact (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans
    (LinkSMPrivacy.real_sim_tv C.GT C.HT F rQ chosen hQ hK hH (Ne.symm hChord) rfl hn hW hFold adm.tomSpan)

private theorem witnessed_after_tv (C : Context G1 Tom cfg) (w : Witness C) (rho : Rho C)
    (adm : Admitted C w) (reply : Option DeviceSignatureWithScale) (ho : reply ∈ support (signature C w rho)) :
    letI : MeasurableSpace (View G1 Tom C.stmt.commitments.length) := ⊤
    measureETVDist (realOnWitnessedSignature C w rho reply)
      (simOnSignature C (tomValues C w rho) (reply.map deviceSignaturePublic)) ≤ bodyLoss := by
  let : MeasurableSpace (View G1 Tom C.stmt.commitments.length) := ⊤
  let : MeasurableSpace (TransferSelectionView G1 Tom) := ⊤
  rcases reply with _ | ⟨salt, K, zeta⟩
  · let target : ProbComp (View G1 Tom C.stmt.commitments.length) := pure (tomValues C w rho, none)
    have he : realOnWitnessedSignature C w rho none =ᵈ target := by
      unfold realOnWitnessedSignature finishReal
      exact (EvalDistEq.rfl.bind fun _ => OracleComp.EvalDistEq.bind_const _ _).trans
        (OracleComp.EvalDistEq.bind_const _ _)
    rw [Socket.measureETVDist_congr he EvalDistEq.rfl]
    change measureETVDist target target ≤ _
    rw [measureETVDist_self]
    exact zero_le
  · let T := tomValues C w rho
    let tape := List.ofFn (C.tape T salt K)
    let h := deviceSignatureRepresentative (C.digest (C.message T salt))
    let Q := w.d • p256Generator
    obtain ⟨sig, hs, hp, hzeta, _, _⟩ := cappedDeviceSignatureWithScale_supported adm.secretNonzero
      (C.message T) C.digest C.cap ho
    have ⟨_, hW⟩ := LinkSMPrivacy.signing_implies_link Q h sig hs
    change Q + deviceH p256_order_annihilates h (Signing.verificationPoint p256Generator Q h sig) =
      (sig.2 / sig.1) • Signing.verificationPoint p256Generator Q h sig at hW
    rw [hp, ← hzeta] at hW
    have hReady := realFixed_eq C w rho salt K zeta hW
    have hTr : realTransfer C w rho tape =ᵈ simTransfer C T tape :=
      sharedBitTransferSelection_eq C.Y0 C.Y1 C.GT C.HT C.stmt T w.m w.s rho adm.limbed adm.bbsOpens
        (fun _ => rfl) adm.bbsSpan adm.tomSpan tape
    have hReal := hReady.trans (hTr.bind_left (realFixedBody C w rho salt K zeta))
    rw [Socket.measureETVDist_congr hReal EvalDistEq.rfl]
    change measureETVDist (simTransfer C T tape >>= realFixedBody C w rho salt K zeta)
      (simTransfer C T tape >>= fun tr => (fun body => (T, some (salt, K, tr, body))) <$>
        simBody C T h K (selectedWords C tape tr) tr.selected.isSome) ≤ bodyLoss
    exact bindTV _ _ _ _ fun tr _ => realFixedBody_tv C w rho adm salt K zeta tr ho

private noncomputable def hybridPoint (C : Context G1 Tom cfg) (w : Witness C)
    (attempt : P256Scalar → ProbComp (Option P256Point)) : ProbComp (View G1 Tom C.stmt.commitments.length) := do
  let rho ← $ᵗ Rho C
  let T := tomValues C w rho
  let reply ← cappedDeviceSignature (saltedSignatureAttempt attempt (C.message T) C.digest) C.cap
  simOnSignature C T reply

private theorem hybridPoint_ideal (C : Context G1 Tom cfg) (w : Witness C) (adm : Admitted C w) :
    hybridPoint C w idealDeviceSignaturePointAttempt =ᵈ sim C := by
  obtain ⟨g, hg⟩ := adm.tomSpan
  let move : Equiv.Perm (Rho C) := Equiv.addRight (fun j => (w.m j : TomScalar) * g)
  let cont (rho : Rho C) := do
    let T := fun j => rho j • C.HT
    let reply ← cappedDeviceSignature
      (saltedSignatureAttempt idealDeviceSignaturePointAttempt (C.message T) C.digest) C.cap
    simOnSignature C T reply
  have he := (SampleableType.map_uniformSample_evalDistEq_of_bijective move.bijective).bind_left cont
  rw [bind_map_left] at he
  refine (EvalDistEq.rfl.bind fun rho => ?_).trans he
  have h : tomValues C w rho = fun j => move rho j • C.HT := by
    funext j
    change (w.m j : TomScalar) • C.GT + rho j • C.HT = (rho j + (w.m j : TomScalar) * g) • C.HT
    rw [hg, add_smul, mul_smul, add_comm]
  change ((cappedDeviceSignature
    (saltedSignatureAttempt idealDeviceSignaturePointAttempt (C.message (tomValues C w rho)) C.digest) C.cap) >>=
      simOnSignature C (tomValues C w rho)) =ᵈ cont (move rho)
  unfold cont
  rw [h]

/-- The exact complete local shared-bit view, with the original preparation,
sharing, signature retry and transfer-selection branches, is statistically
close to the public simulator. The common challenge tape and digest are
fixed conditional on public context; the distance combines only signature
rejection and the scalar-multiplication exclusions. -/
theorem real_sim_tv (C : Context G1 Tom cfg) (w : Witness C) (adm : Admitted C w) :
    letI : MeasurableSpace (View G1 Tom C.stmt.commitments.length) := ⊤
    measureETVDist (real C w) (sim C) ≤
      C.cap * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) + 128 * (2 / ((p256Order - 1 : Nat) : ℝ≥0∞)) := by
  let : MeasurableSpace (Rho C) := ⊤
  let : MeasurableSpace (Option DeviceSignatureWithScale) := ⊤
  let : MeasurableSpace (Option (DeviceSignatureSalt × P256Point)) := ⊤
  let : MeasurableSpace (View G1 Tom C.stmt.commitments.length) := ⊤
  have hBody : measureETVDist (real C w) (hybridPoint C w (deviceSignaturePointAttempt w.d)) ≤ bodyLoss := by
    rw [Socket.measureETVDist_congr (real_swap_signature C w) EvalDistEq.rfl]
    unfold hybridPoint
    refine bindTV _ _ _ _ fun rho _ => ?_
    let T := tomValues C w rho
    change measureETVDist (signature C w rho >>= realOnWitnessedSignature C w rho)
      (cappedDeviceSignature (saltedSignatureAttempt (deviceSignaturePointAttempt w.d) (C.message T) C.digest) C.cap
        >>= simOnSignature C T) ≤ bodyLoss
    rw [← cappedDeviceSignatureWithScale_projection, bind_map_left]
    exact bindTV _ _ _ _ fun reply hreply => witnessed_after_tv C w rho adm reply hreply
  have hSign : measureETVDist (hybridPoint C w (deviceSignaturePointAttempt w.d)) (sim C) ≤
      C.cap * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) := by
    rw [Socket.measureETVDist_congr EvalDistEq.rfl (hybridPoint_ideal C w adm).symm]
    unfold hybridPoint
    refine bindTV _ _ _ _ fun rho _ => ?_
    exact (measureETVDist_bind_le _ _ _ Measurable.of_discrete).trans
      (cappedDeviceSignaturePoint_tv adm.secretNonzero (C.message (tomValues C w rho)) C.digest C.cap)
  rw [add_comm]
  exact (measureETVDist_triangle _ _ _).trans (add_le_add hBody hSign)

/-- The state after signature success and before the first binding lookup.
All candidates share its point, on-curve first message, link and SM rounds. -/
structure Prepared (G1 Tom : Type) (cfg : TransferConfig) (limbs : Nat) where
  salt : DeviceSignatureSalt
  K : P256Point
  transfers : List (List (TransferPrepared G1 Tom (Fin (limbs * cfg.reps) → Fin cfg.challengeBound)))
  oc : OnCurve.Prepared Tom
  link : LinkSMPrivacy.Prepared Tom

/-- The already sampled public `T` and the private pre-lookup state. -/
abbrev PreparedInput (G1 Tom : Type) (cfg : TransferConfig) (limbs : Nat) :=
  (Fin limbs → Tom) × Option (Prepared G1 Tom cfg limbs)

private noncomputable def finishPrepared (C : Context G1 Tom cfg) (w : Witness C) (rho : Rho C)
    (transfers : TransferReady C) (oc : OnCurve.Prepared Tom) :
    Option DeviceSignatureWithScale → ProbComp (PreparedInput G1 Tom cfg C.stmt.commitments.length)
  | none => pure (tomValues C w rho, none)
  | some (salt, K, zeta) => do
    let T := tomValues C w rho
    let h := deviceSignatureRepresentative (C.digest (C.message T salt))
    let Q := w.d • p256Generator
    let W := Q + deviceH p256_order_annihilates h K
    let link ← LinkSMPrivacy.prepare C.GT C.HT (tomFold C T) Q W K h zeta (foldedBlinders C w rho)
    pure (T, some ⟨salt, K, transfers, oc, link⟩)

private noncomputable def prepareWithTransfers (C : Context G1 Tom cfg) (w : Witness C) (rho : Rho C)
    (transfers : TransferReady C) : ProbComp (PreparedInput G1 Tom cfg C.stmt.commitments.length) := do
  let oc ← prepareOC C w rho
  signature C w rho >>= finishPrepared C w rho transfers oc

/-- The exact local prefix before any binding query. It does not read the
challenge tape in the context. -/
noncomputable def prepare (C : Context G1 Tom cfg) (w : Witness C) :
    ProbComp (PreparedInput G1 Tom cfg C.stmt.commitments.length) := do
  let rho ← $ᵗ Rho C
  let transfers ← prepareTransfers C w rho
  prepareWithTransfers C w rho transfers

/-- A successful response from any prepared candidate supplies all the original
parsed verifier checks and reads back the same public announcements. -/
theorem prepared_success_verifies (C : Context G1 Tom cfg) (w : Witness C) (adm : Admitted C w)
    (hGT : C.GT ≠ 0) (hBits : cfg.bx = C.stmt.limbBits)
    (hAllowed : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (hCfg : cfg.Valid) (hCount : C.stmt.commitments.length = 2 * ((256 + cfg.bx - 1) / cfg.bx))
    {T : Fin C.stmt.commitments.length → Tom} {p : Prepared G1 Tom cfg C.stmt.commitments.length}
    (hp : (T, some p) ∈ support (prepare C w)) {ready}
    (hready : ready ∈ p.transfers) (chosen : Words C) {tr : TransferSelectionView G1 Tom}
    {replies : List TransferPayload} (hLast : tr.entered.getLast? = some (ready.map Prod.fst))
    (hReply : (ready.map (finalizeTransferEntry (fun e => chosen.transfer
      (finProdFinEquiv.symm e).1 (finProdFinEquiv.symm e).2))).mapM Prod.snd = some replies) :
    Nonempty (AcceptedView C T p.salt p.K tr replies
      (bodyView true (OnCurve.finalize (fieldChallenge chosen.onCurve : TomScalar) p.oc)
        (LinkSMPrivacy.finalize chosen p.link)) chosen) := by
  simp only [prepare, prepareWithTransfers, mem_support_bind_iff] at hp
  obtain ⟨rho, _, sets, hSets, oc, hOC, signed, hSigned, hp⟩ := hp
  rcases signed with _ | ⟨salt, K, zeta⟩
  · simp [finishPrepared] at hp
  simp only [finishPrepared, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
  obtain ⟨link, hLink, hp⟩ := hp
  cases hp
  let T := tomValues C w rho
  let F := tomFold C T
  let Q := w.d • p256Generator
  let h := deviceSignatureRepresentative (C.digest (C.message T salt))
  let H := deviceH p256_order_annihilates h K
  let W := Q + H
  let rQ := foldedBlinders C w rho
  have hQ : Q ≠ 0 := smul_ne_zero adm.secretNonzero p256Generator_ne_zero
  have hFold : F = tomCommitPoint C.GT C.HT (p256Coordinates Q) rQ :=
    (foldOpens C w rho).trans (congrArg (fun xy => tomCommitPoint C.GT C.HT xy rQ) adm.coordinates)
  obtain ⟨sig, hs, hPoint, hScale, hHash, hChord⟩ := cappedDeviceSignatureWithScale_supported adm.secretNonzero
    (C.message T) C.digest C.cap hSigned
  change Signing.verificationPoint p256Generator Q h sig = K at hPoint
  have hK : K ≠ 0 := by rw [← hPoint]; exact hs.2.2.1
  have hX : p256XModOrder K ≠ 0 := by rw [← hPoint]; exact hs.2.2.2 ▸ hs.1
  have hH : H ≠ 0 := smul_ne_zero (div_ne_zero hHash hX) p256Generator_ne_zero
  obtain ⟨hz, hW⟩ := LinkSMPrivacy.signing_implies_link Q h sig hs
  change sig.2 / sig.1 ≠ 0 at hz
  change Q + deviceH p256_order_annihilates h (Signing.verificationPoint p256Generator Q h sig) =
    (sig.2 / sig.1) • Signing.verificationPoint p256Generator Q h sig at hW
  rw [hPoint, ← hScale] at hW
  have hZeta : zeta ≠ 0 := hScale ▸ hz
  let ocOut := OnCurve.finalize (fieldChallenge chosen.onCurve : TomScalar) oc
  let linkOut := LinkSMPrivacy.finalize chosen link
  have hOCOut : OnCurve.Verify C.GT C.HT F.1 F.2 p256B ocOut.1
      (fieldChallenge chosen.onCurve : TomScalar) ocOut.2 := by
    apply OnCurve.localSim_verify
    rw [← support_eq_of_evalDistEq (OnCurve.localReal_sim C.GT C.HT F.1 F.2 p256B
      (p256Coordinates Q).1 (p256Coordinates Q).2 rQ.1 rQ.2 _ adm.tomSpan
      (congrArg Prod.fst hFold) (congrArg Prod.snd hFold) (finiteCurve hQ)), OnCurve.localReal, support_map]
    exact ⟨oc, hOC, rfl⟩
  have hLinkOut : linkOut ∈ support (LinkSMPrivacy.real C.GT C.HT F Q W K h zeta rQ chosen) := by
    rw [← support_eq_of_evalDistEq (LinkSMPrivacy.prepare_finalize C.GT C.HT F h zeta rQ chosen hW), support_map]
    exact ⟨link, hLink, rfl⟩
  obtain ⟨hPA, hRounds⟩ := LinkSMPrivacy.real_verify chosen hQ hK hGT hH (Ne.symm hChord)
    rfl hZeta hW hFold adm.tomSpan hLinkOut
  let entry (e : Fin (C.stmt.commitments.length * cfg.reps)) :=
    let j := (finProdFinEquiv.symm e).1
    prepareTransferEntry cfg C.Y0 C.Y1 C.GT C.HT (w.m j) (w.s j) (rho j)
  let flat (e : Fin (C.stmt.commitments.length * cfg.reps)) :=
    chosen.transfer (finProdFinEquiv.symm e).1 (finProdFinEquiv.symm e).2
  obtain ⟨first, response, hFirst, hResponse, hEntries⟩ :=
    prepareTransferSet_success entry flat (prepareTransferSets_supported entry hSets hready) hReply
  let Kentry (j : Fin C.stmt.commitments.length) (i : Fin cfg.reps) := first (finProdFinEquiv (j, i))
  let rEntry (j : Fin C.stmt.commitments.length) (i : Fin cfg.reps) := response (finProdFinEquiv (j, i))
  have hTransfer (j : Fin C.stmt.commitments.length) (i : Fin cfg.reps) :
      TransferVerify cfg C.Y0 C.Y1 C.GT C.HT
        ⟨C.stmt.commitments.get j, T j, (Kentry j i).1, (Kentry j i).2⟩
        ((rEntry j i).response (chosen.transfer j i).val) := by
    let chal : Fin cfg.challengeBound := chosen.transfer j i
    have he : (Kentry j i, some (rEntry j i)) ∈ support (finalizeTransferEntry chal <$>
        prepareTransferEntry cfg C.Y0 C.Y1 C.GT C.HT (w.m j) (w.s j) (rho j)) := by
      simpa only [Kentry, rEntry, entry, flat, Equiv.symm_apply_apply, chal] using
        hEntries (finProdFinEquiv (j, i))
    rw [prepareTransferEntry_at cfg C.Y0 C.Y1 C.GT C.HT (w.m j) (w.s j) (rho j) chal] at he
    rw [support_eq_of_evalDistEq (transferObservedReal_sim C.Y0 C.Y1 C.GT C.HT (C.stmt.commitments.get j)
      (T j) (w.s j) (rho j) (adm.limbed j) chal.isLt (adm.bbsOpens j) rfl
      adm.bbsSpan adm.tomSpan)] at he
    exact transferObservedSim_verify (chosen.transfer j i).isLt he
  obtain ⟨a, r, hN, hT, hCW, hOCa, hOCr, hL, hLr, hSM, hTr, hV⟩ :=
    sharedBitBody_verifies (deviceSignatureRepresentative ∘ C.digest) C.Y0 C.Y1 C.GT C.HT
      (statementAt C T salt) chosen T K Kentry rEntry ocOut linkOut hBits hAllowed hCfg hCount hK
      hHash hX hTransfer hOCOut hPA hRounds
  have hSMa := congrArg (List.map Prod.fst) hSM
  have hSMr := congrArg (List.map Prod.snd) hSM
  simp only [List.map_ofFn] at hSMa hSMr
  change List.ofFn r.sm = linkOut.rounds.map Prod.snd at hSMr
  refine ⟨⟨a, r, hN, hT, ?_, ?_, hOCa, hCW, hL, hSMa, ?_, hV⟩⟩
  · rw [hLast, hFirst]
    apply congrArg some
    apply congrArg List.ofFn
    funext e
    have he := (hTr (finProdFinEquiv.symm e).1 (finProdFinEquiv.symm e).2).1
    simpa only [Kentry, Prod.eta, Equiv.apply_symm_apply] using he.symm
  · rw [hResponse]
    apply congrArg List.ofFn
    funext e
    have he := (hTr (finProdFinEquiv.symm e).1 (finProdFinEquiv.symm e).2).2
    simpa only [rEntry, Prod.eta, Equiv.apply_symm_apply] using he.symm
  · change some (ocOut.2, linkOut.link.2, linkOut.rounds.map Prod.snd) = _
    rw [hOCr, hLr]
    exact congrArg (fun rs => some (ocOut.2, linkOut.link.2, rs)) hSMr.symm

private abbrev RetryPrefix (C : Context G1 Tom cfg) := Rho C × TransferReady C × OnCurve.Prepared Tom

private noncomputable def prepareRetryPrefix (C : Context G1 Tom cfg) (w : Witness C) : ProbComp (RetryPrefix C) := do
  let rho ← $ᵗ Rho C
  let transfers ← prepareTransfers C w rho
  let oc ← prepareOC C w rho
  pure (rho, transfers, oc)

/-- The probability of a fresh-salt retry, conditional on the public Tom
commitments. The raw P-256 signer retains its exact private link scale. -/
noncomputable def retryFailure (C : Context G1 Tom cfg) (w : Witness C)
    (T : Fin C.stmt.commitments.length → Tom) : ℝ≥0∞ :=
  SignatureRetry.failureMass (saltedSignatureWithScale w.d (C.message T) C.digest)

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] in
/-- The capped signer loss at a fixed Tom state under the holder's digest policy. -/
theorem cappedRetryFailure_le (C : Context G1 Tom cfg) (w : Witness C) (hd : w.d ≠ 0)
    (T : Fin C.stmt.commitments.length → Tom) :
    let α := zeroRepresentativeMass (C.message T) C.digest
    retryFailure C w T ^ C.cap ≤ (α + SignatureRetry.chordBudget * (1 - α)) ^ C.cap :=
  pow_le_pow_left' (SignatureRetry.saltedSignatureWithScale_failure_le hd (C.message T) C.digest) C.cap

/-- The signer can succeed in every Tom state sampled by preparation, and the
cutoff tail in those states is bounded by the stated loss. -/
structure RetryBound (C : Context G1 Tom cfg) (w : Witness C) (tail : ℝ≥0∞) : Prop where
  positive : ∀ rho : Fin C.stmt.commitments.length → TomScalar, retryFailure C w (tomValues C w rho) < 1
  tail_le : ∀ rho : Fin C.stmt.commitments.length → TomScalar, retryFailure C w (tomValues C w rho) ^ C.cap ≤ tail

omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- The termination and tail premises can be checked using only the actual
zero-representative fractions of the reached tagged messages. -/
theorem retryBound_of_zeroRepresentativeMass (C : Context G1 Tom cfg) (w : Witness C) (hd : w.d ≠ 0)
    (tail : ℝ≥0∞)
    (positive : ∀ rho : Fin C.stmt.commitments.length → TomScalar,
      zeroRepresentativeMass (C.message (tomValues C w rho)) C.digest < 1)
    (bound : ∀ rho : Fin C.stmt.commitments.length → TomScalar,
      let α := zeroRepresentativeMass (C.message (tomValues C w rho)) C.digest
      (α + SignatureRetry.chordBudget * (1 - α)) ^ C.cap ≤ tail) : RetryBound C w tail where
  positive rho := SignatureRetry.saltedSignatureWithScale_positive hd _ _ (positive rho)
  tail_le rho := (cappedRetryFailure_le C w hd (tomValues C w rho)).trans (bound rho)

/-- The actual local preparation using fresh salts until the signer succeeds,
followed by the given continuation. The sampled transfer sets and on-curve
first message are kept across retries. -/
noncomputable def prepareEventualThen {Out : Type} [MeasurableSpace Out]
    (C : Context G1 Tom cfg) (w : Witness C)
    (next : PreparedInput G1 Tom cfg C.stmt.commitments.length → ProbComp Out) : Measure Out := by
  let : MeasurableSpace (RetryPrefix C) := ⊤
  let : MeasurableSpace (Option DeviceSignatureWithScale) := ⊤
  exact SignatureRetry.eventualThen (prepareRetryPrefix C w)
    (fun p => saltedSignatureWithScale w.d (C.message (tomValues C w p.1)) C.digest)
    (fun p reply => finishPrepared C w p.1 p.2.1 p.2.2 reply >>= next)

/-- Replacing the cutoff in the actual preparation costs at most a uniform
bound on the conditional tail. No assumptions on the continuation are needed. -/
theorem prepareEventualThen_tv {Out : Type} [MeasurableSpace Out]
    (C : Context G1 Tom cfg) (w : Witness C)
    (next : PreparedInput G1 Tom cfg C.stmt.commitments.length → ProbComp Out) (tail : ℝ≥0∞)
    (retry : RetryBound C w tail) :
    (𝒟[prepare C w >>= next]).statEDist (prepareEventualThen C w next) ≤ tail := by
  let : MeasurableSpace (RetryPrefix C) := ⊤
  let : MeasurableSpace (Option DeviceSignatureWithScale) := ⊤
  let attempt (p : RetryPrefix C) := saltedSignatureWithScale w.d (C.message (tomValues C w p.1)) C.digest
  let post (p : RetryPrefix C) reply := finishPrepared C w p.1 p.2.1 p.2.2 reply >>= next
  have he : (prepare C w >>= next) =
      (prepareRetryPrefix C w >>= fun p => cappedDeviceSignature (attempt p) C.cap >>= post p) := by
    simp only [prepare, prepareWithTransfers, prepareRetryPrefix, bind_assoc, pure_bind]
    rfl
  rw [he]
  change Measure.statEDist _ (SignatureRetry.eventualThen (prepareRetryPrefix C w) attempt post) ≤ tail
  refine (SignatureRetry.cappedThen_eventual_tv (prepareRetryPrefix C w) attempt post C.cap
    (ae_of_all _ fun p => retry.positive p.1)).trans ?_
  calc
    _ ≤ ∫⁻ _ : RetryPrefix C, tail ∂𝒟[prepareRetryPrefix C w] := lintegral_mono fun p => retry.tail_le p.1
    _ = tail := by rw [lintegral_const, evalDist_apply_univ_eq_one, mul_one]

/-- Positive success on the reached Tom states gives a complete local law. -/
theorem prepareEventualThen_univ {Out : Type} [MeasurableSpace Out]
    (C : Context G1 Tom cfg) (w : Witness C)
    (next : PreparedInput G1 Tom cfg C.stmt.commitments.length → ProbComp Out)
    (hSuccess : ∀ rho : Fin C.stmt.commitments.length → TomScalar,
      retryFailure C w (tomValues C w rho) < 1) :
    prepareEventualThen C w next Set.univ = 1 := by
  let : MeasurableSpace (RetryPrefix C) := ⊤
  let : MeasurableSpace (Option DeviceSignatureWithScale) := ⊤
  exact SignatureRetry.eventualThen_univ _ _ _ (ae_of_all _ fun p => hSuccess p.1)

/-- Read the fixed tape after preparation and return exactly the local view. -/
def finalize (C : Context G1 Tom cfg) (p : PreparedInput G1 Tom cfg C.stmt.commitments.length) :
    View G1 Tom C.stmt.commitments.length :=
  match p with
  | (T, none) => (T, none)
  | (T, some p) =>
    let tape := List.ofFn (C.tape T p.salt p.K)
    let tr := finalizeTransferSets p.transfers (sharedBitTransferTape tape)
    let chosen := selectedWords C tape tr
    (T, some (p.salt, p.K, tr, bodyView tr.selected.isSome
      (OnCurve.finalize (fieldChallenge chosen.onCurve : TomScalar) p.oc) (LinkSMPrivacy.finalize chosen p.link)))

/-- The exact preparation can be coupled to the native root lookup without
changing the real branch's fixed-tape law. -/
theorem real_eq_prepared (C : Context G1 Tom cfg) (w : Witness C) :
    real C w = finalize C <$> prepare C w := by
  unfold real prepare prepareWithTransfers
  simp only [map_bind]
  refine bind_congr fun rho => bind_congr fun transfers => bind_congr fun oc => bind_congr fun reply => ?_
  rcases reply with _ | ⟨salt, K, zeta⟩
  · simp [finishReal, finishPrepared, finalize]
  · simp [finishReal, finishPrepared, finalize]

/-- The actual local fixed-tape law with fresh salts until the signer succeeds. -/
noncomputable def realEventual (C : Context G1 Tom cfg) (w : Witness C) :
    letI : MeasurableSpace (View G1 Tom C.stmt.commitments.length) := ⊤
    Measure (View G1 Tom C.stmt.commitments.length) := by
  let : MeasurableSpace (View G1 Tom C.stmt.commitments.length) := ⊤
  exact prepareEventualThen C w (fun p => pure (finalize C p))

/-- The fixed-tape simulation for the original cutoff also simulates the
uncapped real call, with the conditional cutoff tail added to its loss. -/
theorem realEventual_sim_tv (C : Context G1 Tom cfg) (w : Witness C) (adm : Admitted C w)
    (tail : ℝ≥0∞) (retry : RetryBound C w tail) :
    letI : MeasurableSpace (View G1 Tom C.stmt.commitments.length) := ⊤
    (realEventual C w).statEDist (𝒟[sim C]) ≤
      tail + (C.cap * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) + 128 * (2 / ((p256Order - 1 : Nat) : ℝ≥0∞))) := by
  let : MeasurableSpace (View G1 Tom C.stmt.commitments.length) := ⊤
  have he := prepareEventualThen_tv C w (pure ∘ finalize C) tail retry
  rw [← map_eq_bind_pure_comp, ← real_eq_prepared, Measure.statEDist_comm] at he
  exact (Measure.statEDist_triangle _ (𝒟[real C w]) _).trans (add_le_add he (real_sim_tv C w adm))

/-- The public signature point from a prepared run, if the signature stage succeeded. -/
def preparedSignature {G1 Tom : Type} {cfg : TransferConfig} {limbs : Nat}
    (p : PreparedInput G1 Tom cfg limbs) : Option (DeviceSignatureSalt × P256Point) :=
  p.2.map fun st => (st.salt, st.K)

/-- Discarding the other preparation draws recovers the exact capped public
signature distribution, mixed only over the already sampled `T`. -/
theorem prepare_signature_projection (C : Context G1 Tom cfg) (w : Witness C) :
    preparedSignature <$> prepare C w =ᵈ
      (($ᵗ Rho C) >>= fun rho => cappedDeviceSignature
        (saltedSignatureAttempt (deviceSignaturePointAttempt w.d) (C.message (tomValues C w rho)) C.digest) C.cap) := by
  unfold prepare prepareWithTransfers
  simp only [map_bind]
  refine EvalDistEq.rfl.bind fun rho => ?_
  rw [← cappedDeviceSignatureWithScale_projection, map_eq_bind_pure_comp]
  refine (EvalDistEq.rfl.bind fun transfers => ?_).trans (OracleComp.EvalDistEq.bind_const _ _)
  refine (EvalDistEq.rfl.bind fun oc => ?_).trans (OracleComp.EvalDistEq.bind_const _ _)
  refine EvalDistEq.rfl.bind fun reply => ?_
  rcases reply with _ | ⟨salt, K, zeta⟩
  · simp [finishPrepared, preparedSignature]
  · simp only [finishPrepared, map_bind, map_pure, preparedSignature, Option.map_some]
    exact OracleComp.EvalDistEq.bind_const _ _

/-- A fixed prior list of points can match the fully prepared device prefix
only with the capped signature point's guessing probability. -/
theorem prepare_signature_known_le (C : Context G1 Tom cfg) (w : Witness C) (hd : w.d ≠ 0)
    (known : List P256Point) :
    Pr{let p ← prepare C w}[deviceSignaturePointIn known (preparedSignature p)] ≤
      known.length / ((p256Order - 5 : Nat) : ℝ≥0∞) + C.cap * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) := by
  have he := (prepare_signature_projection C w).prEvent_eq (deviceSignaturePointIn known)
  rw [prEvent_map] at he
  rw [he]
  exact prEvent_bind_le_of_forall_le _ _ _
    (fun rho => cappedDeviceSignaturePoint_known_le hd (C.message (tomValues C w rho)) C.digest known C.cap)

/-- A repeated first Tom coordinate in the actual prepared prefix has the
same birthday bound as the pre-sampled spare sets. Signature cap exhaustion
cannot produce a candidate with a duplicate address. -/
theorem prepare_marker_collision_le (C : Context G1 Tom cfg) (w : Witness C)
    (hHT : C.HT ≠ 0) (hEntries : 0 < C.stmt.commitments.length * cfg.reps) :
    Pr{let p ← prepare C w}[∃ st, p.2 = some st ∧ ¬ (st.transfers.map preparedTomMarker).Nodup] ≤
      ∑ j ∈ Finset.range C.sets, (j : ℝ≥0∞) * (tomOrder : ℝ≥0∞)⁻¹ := by
  unfold prepare
  refine prEvent_bind_le_of_forall_le _ _ _ (fun rho => ?_)
  refine (prEvent_bind_le_prEvent_of_support (prepareTransfers C w rho) (prepareWithTransfers C w rho)
    (fun tr => ¬ (tr.map preparedTomMarker).Nodup) _ ?_).trans ?_
  · intro tr _ hnodup
    refine prEvent_eq_zero_of_forall_mem_support _ _ fun out ho ⟨st, hs, hst⟩ => ?_
    unfold prepareWithTransfers at ho
    simp only [mem_support_bind_iff] at ho
    obtain ⟨oc, _, reply, _, ho⟩ := ho
    rcases reply with _ | ⟨salt, K, zeta⟩
    · simp [finishPrepared] at ho
      subst out
      cases hs
    · simp only [finishPrepared, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ho
      obtain ⟨link, _, rfl⟩ := ho
      have he := Option.some.inj hs
      rw [← he] at hst
      exact hnodup hst
  · exact prepareTransferSets_marker_collision_le C.Y0 C.Y1 C.GT C.HT
      (fun i => w.m (finProdFinEquiv.symm i).1) (fun i => w.s (finProdFinEquiv.symm i).1)
      (fun i => rho (finProdFinEquiv.symm i).1) hEntries hHT C.sets

private theorem mapM_support_length {A B : Type} (f : A → ProbComp B) (xs : List A) {ys : List B}
    (hy : ys ∈ support (xs.mapM f)) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, support_pure, Set.mem_singleton_iff] at hy
    simp [hy]
  | cons x tail ih =>
    simp only [List.mapM_cons, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hy
    obtain ⟨y, _, rest, hrest, rfl⟩ := hy
    simp only [List.length_cons, ih hrest]

/-- On signature success, the preparation contains precisely the configured
spare sets and all 128 round first messages, prior to any challenge. -/
theorem prepare_counts (C : Context G1 Tom cfg) (w : Witness C) {input : PreparedInput G1 Tom cfg C.stmt.commitments.length}
    (hi : input ∈ support (prepare C w)) {p : Prepared G1 Tom cfg C.stmt.commitments.length}
    (hp : input.2 = some p) : p.transfers.length = C.sets ∧ p.link.rounds.length = 128 := by
  unfold prepare prepareWithTransfers at hi
  simp only [mem_support_bind_iff] at hi
  obtain ⟨rho, _, tr, htr, oc, _, reply, _, hi⟩ := hi
  rcases reply with _ | ⟨salt, K, zeta⟩
  · simp [finishPrepared] at hi
    subst input
    cases hp
  · simp only [finishPrepared, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hi
    obtain ⟨link, hlink, rfl⟩ := hi
    obtain rfl := Option.some.inj hp
    constructor
    · unfold prepareTransfers prepareTransferSets at htr
      exact (mapM_support_length _ _ htr).trans List.length_replicate
    · unfold LinkSMPrivacy.prepare at hlink
      simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hlink
      obtain ⟨rw, _, pa, _, rounds, hrounds, rfl⟩ := hlink
      exact (mapM_support_length _ _ hrounds).trans List.length_replicate

/-- Even an arbitrary choice of replies cannot cause transfer abort when at
least one sampled set can answer every vector. This event also records capped
signer exhaustion. -/
def noGuaranteedReply {limbs : Nat} (input : PreparedInput G1 Tom cfg limbs) : Prop :=
  match input.2 with
  | none => True
  | some p => ∀ ready ∈ p.transfers, ¬ transferSetTotal ready

/-- The signer bound is conditioned on the Tom commitments already sampled by
the actual holder. Signer exhaustion and the independent private transfer
mask draws account for every preparation without a guaranteed reply. -/
theorem prepare_noGuaranteedReply_le (C : Context G1 Tom cfg) (w : Witness C)
    (hm : ∀ j, w.m j < 2 ^ cfg.bx) (signerTail : ℝ≥0∞)
    (hRetry : ∀ rho : Fin C.stmt.commitments.length → TomScalar,
      retryFailure C w (tomValues C w rho) ^ C.cap ≤ signerTail) :
    Pr{let p ← prepare C w}[noGuaranteedReply p] ≤ signerTail +
      (((C.stmt.commitments.length * cfg.reps : Nat) : ℝ≥0∞) * transferMaskLoss cfg) ^ C.sets := by
  refine (prEvent_mono _ _ (fun p => p.2 = none ∨
    ∃ st, p.2 = some st ∧ ∀ ready ∈ st.transfers, ¬ transferSetTotal ready) ?_).trans
    ((prEvent_or_le _ _ _).trans (add_le_add ?_ ?_))
  · rintro ⟨T, _ | p⟩ h
    · exact Or.inl rfl
    · exact Or.inr ⟨p, rfl, h⟩
  · unfold prepare prepareWithTransfers
    refine prEvent_bind_le_of_forall_le _ _ _ fun rho =>
      prEvent_bind_le_of_forall_le _ _ _ fun transfers =>
        prEvent_bind_le_of_forall_le _ _ _ fun oc => ?_
    have he : Pr{let p ← signature C w rho >>= finishPrepared C w rho transfers oc}[p.2 = none] =
        SignatureRetry.failureMass (signature C w rho) := by
      classical
      unfold SignatureRetry.failureMass
      rw [prEvent_bind_eq_tsum, prEvent_eq_tsum_ite (signature C w rho) (· = none)]
      refine tsum_congr fun reply => ?_
      rcases reply with _ | ⟨salt, K, zeta⟩
      · simp [finishPrepared]
      · have hz : Pr{let p ← finishPrepared C w rho transfers oc (some (salt, K, zeta))}[p.2 = none] = 0 := by
          refine prEvent_eq_zero_of_forall_mem_support _ _ fun p hp => ?_
          simp only [finishPrepared, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
          obtain ⟨link, _, rfl⟩ := hp
          simp
        simp [hz]
    rw [he, signature, cappedDeviceSignatureWithScale, SignatureRetry.capped_failureMass]
    exact hRetry rho
  · unfold prepare
    refine prEvent_bind_le_of_forall_le _ _ _ fun rho => ?_
    refine (prEvent_bind_le_prEvent_of_support (prepareTransfers C w rho) (prepareWithTransfers C w rho)
      (fun tr => ∀ ready ∈ tr, ¬ transferSetTotal ready) _ ?_).trans ?_
    · intro tr _ hTotal
      refine prEvent_eq_zero_of_forall_mem_support _ _ fun out ho ⟨st, hs, hst⟩ => ?_
      unfold prepareWithTransfers at ho
      simp only [mem_support_bind_iff] at ho
      obtain ⟨oc, _, reply, _, ho⟩ := ho
      rcases reply with _ | ⟨salt, K, zeta⟩
      · simp [finishPrepared] at ho
        subst out
        cases hs
      · simp only [finishPrepared, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at ho
        obtain ⟨link, _, rfl⟩ := ho
        rw [← Option.some.inj hs] at hst
        exact hTotal hst
    · exact prepareTransferSets_not_total_le cfg C.Y0 C.Y1 C.GT C.HT
        (fun i => w.m (finProdFinEquiv.symm i).1) (fun i => hm (finProdFinEquiv.symm i).1)
        (fun i => w.s (finProdFinEquiv.symm i).1) (fun i => rho (finProdFinEquiv.symm i).1) C.sets

end DeviceBinding.SharedBitLocalPrivacy
