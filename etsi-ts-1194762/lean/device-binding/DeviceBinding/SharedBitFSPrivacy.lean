-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedBitLocalPrivacy
import DeviceBinding.DeviceRootProgramming
import DeviceBinding.MixedRawChallenge

/-! # The prepared shared-bit device entry with a native raw-root cache

The oracle answers at each logical root address are `RawDeviceAnswer` tuples.
The parser reads the shared-bit projection of a tuple and the cache retains all
raw words. This is a native ideal oracle interface, with the encoding of its
logical addresses supplied by the caller.
-/

namespace DeviceBinding.SharedBitFSPrivacy

open OracleComp OracleSpec ENNReal MeasureTheory
open SharedBitLocalPrivacy

set_option exponentiation.threshold 1024

/-- Ordered public fields of one candidate binding address. -/
structure Frame (G1 Tom : Type) where
  message : ByteArray
  K : P256Point
  transfers : List (G1 × Tom)
  onCurve : OnCurve.First Tom
  linked : Tom × Tom
  link : PAAnnouncement Tom
  rounds : List (SMFirst Tom)

/-- The projections must agree with the point and first Tom transfer entry
in the address's canonical decoding. These are the only fields needed to
bound prior-name and repeated-candidate collisions. -/
structure Encoder (G1 Tom Address : Type) where
  address : Frame G1 Tom → Address
  point : Address → Option P256Point
  marker : Address → Option Tom
  pointReads : ∀ f, point (address f) = some f.K
  markerReads : ∀ f, marker (address f) = f.transfers.head?.map Prod.snd

/-- A typed logical interface with its decoder projections available directly. -/
def typedEncoder (G1 Tom : Type) : Encoder G1 Tom (Frame G1 Tom) :=
  ⟨id, fun f => some f.K, fun f => f.transfers.head?.map Prod.snd, fun _ => rfl, fun _ => rfl⟩

variable {G1 Tom Address : Type} {cfg : TransferConfig} [AddCommGroup G1] [Module BLSScalar G1]
  [AddCommGroup Tom] [Module TomScalar Tom] [DecidableEq Address]

private abbrev Words (C : Context G1 Tom cfg) := ChallengeWords .sharedBit C.stmt.commitments.length cfg.reps cfg.bc
private abbrev Raw (C : Context G1 Tom cfg) := RawDeviceAnswer C.stmt.commitments.length cfg.reps
private abbrev Tm (C : Context G1 Tom cfg) := Fin C.stmt.commitments.length → Tom
private abbrev Input (C : Context G1 Tom cfg) := PreparedInput G1 Tom cfg C.stmt.commitments.length
private abbrev Body (C : Context G1 Tom cfg) := Prepared G1 Tom cfg C.stmt.commitments.length
private abbrev Cache (C : Context G1 Tom cfg) (Address : Type) := Socket.Cache Address (Raw C)
private abbrev Chosen (C : Context G1 Tom cfg) := Words C × List TransferPayload

/-- The native raw words are projected exactly as in the shared-bit verifier. -/
def words (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (raw : Raw C) : Words C :=
  (projectDeviceTuple .sharedBit C.stmt.commitments.length cfg.reps cfg.bc hb raw).2

/-- The statistical comparison retains the output and all entered root
queries, together with the actual raw oracle cache. -/
structure Output (G1 Tom Address : Type) (cfg : TransferConfig) (limbs : Nat) where
  view : SharedBitLocalPrivacy.View G1 Tom limbs
  entered : List (Address × RawDeviceAnswer limbs cfg.reps)
  cache : Socket.Cache Address (RawDeviceAnswer limbs cfg.reps)

private def mkFrame (C : Context G1 Tom cfg) (T : Tm C) (salt : DeviceSignatureSalt) (K : P256Point)
    (first : List (G1 × Tom)) (oc : OnCurve.First Tom) (linked : Tom × Tom) (link : PAAnnouncement Tom)
    (rounds : List (SMFirst Tom)) : Frame G1 Tom :=
  ⟨C.message T salt, K, first, oc, linked, link, rounds⟩
private abbrev ReadySet (C : Context G1 Tom cfg) :=
  List (TransferPrepared G1 Tom (Fin (C.stmt.commitments.length * cfg.reps) → Fin cfg.challengeBound))

private def candidateAt (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (T : Tm C) (p : Body C) (ready : ReadySet C) : RootProgramming.Candidate Address (Raw C) (Chosen C) :=
  let key := enc.address (mkFrame C T p.salt p.K (ready.map Prod.fst) p.oc.1 p.link.C_W p.link.link.1
    (p.link.rounds.map Prod.fst))
  ⟨key, fun raw =>
    let c := words C hb raw
    let vector (i : Fin (C.stmt.commitments.length * cfg.reps)) :=
      c.transfer (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
    ((ready.map (finalizeTransferEntry vector)).mapM Prod.snd).map (c, ·)⟩

private def candidates (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (input : Input C) : List (RootProgramming.Candidate Address (Raw C) (Chosen C)) :=
  match input with
  | (_, none) => []
  | (T, some p) => p.transfers.map (candidateAt C hb enc T p)

private def bodyReadback (accepted : Bool) (oc : OnCurve.LocalTranscript Tom)
    (link : LinkSMPrivacy.Transcript Tom) : BodyView Tom :=
  ⟨oc.1, link.C_W, link.link.1, link.rounds.map Prod.fst,
    if accepted then some (oc.2, link.link.2, link.rounds.map Prod.snd) else none⟩

private def render (C : Context G1 Tom cfg) (input : Input C)
    (r : RootProgramming.Result Address (Raw C) (Chosen C)) : Output G1 Tom Address cfg C.stmt.commitments.length :=
  let view := match input with
    | (T, none) => (T, none)
    | (T, some p) =>
      let tr : TransferSelectionView G1 Tom :=
        ⟨(p.transfers.take r.entered.length).map (List.map Prod.fst), r.selected.map Prod.snd⟩
      let chosen := (r.selected.map Prod.fst).getD C.fallback
      (T, some (p.salt, p.K, tr, bodyReadback tr.selected.isSome
        (OnCurve.finalize (fieldChallenge chosen.onCurve : TomScalar) p.oc)
        (LinkSMPrivacy.finalize chosen p.link)))
  ⟨view, r.entered, r.cache⟩

/-- The real native FS device entry follows the actual lazy root cache. -/
noncomputable def real (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (w : Witness C) (cache : Cache C Address) : ProbComp (Output G1 Tom Address cfg C.stmt.commitments.length) := do
  let p ← SharedBitLocalPrivacy.prepare C w
  render C p <$> RootProgramming.lazy (candidates C hb enc p) cache

/-- Pre-sample one raw answer for each prepared candidate, and use cached
answers if instructed. This separates fresh coins from lookup order. -/
noncomputable def rootTapeRun (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (w : Witness C) (cache : Cache C Address) (reuse : Bool) :
    ProbComp (Output G1 Tom Address cfg C.stmt.commitments.length) := do
  let p ← SharedBitLocalPrivacy.prepare C w
  let cs := candidates C hb enc p
  (fun raw => render C p (RootProgramming.drive reuse cs raw cache)) <$> RootProgramming.tape cs.length

/-- Eager raw draws preserve the honest native lazy evaluation exactly when
old values still take precedence. -/
theorem real_eq_cachedTape (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (w : Witness C) (cache : Cache C Address) : real C hb enc w cache =ᵈ rootTapeRun C hb enc w cache true := by
  unfold real rootTapeRun
  refine EvalDistEq.rfl.bind fun p => ?_
  have he := (RootProgramming.drive_true_eq_lazy (candidates C hb enc p) cache).symm.map (render C p)
  rw [Functor.map_map] at he
  exact he

private def priorHit {A R : Type} (cache : Socket.Cache Address A)
    (cs : List (RootProgramming.Candidate Address A R)) : Prop := ∃ c ∈ cs, (cache c.key).isSome

private def repeated {A R : Type} (cs : List (RootProgramming.Candidate Address A R)) : Prop :=
  ¬ (cs.map RootProgramming.Candidate.key).Nodup

omit [DecidableEq Address] in
private theorem preparePriorHit_le (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (w : Witness C) (hd : w.d ≠ 0) (cache : Cache C Address) (prior : List Address)
    (hprior : ∀ a, (cache a).isSome → a ∈ prior) :
    Pr{let p ← SharedBitLocalPrivacy.prepare C w}[priorHit cache (candidates C hb enc p)] ≤
      prior.length / ((p256Order - 5 : Nat) : ℝ≥0∞) + C.cap * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) := by
  let known := prior.filterMap enc.point
  refine (prEvent_mono _ _ (fun p => deviceSignaturePointIn known (preparedSignature p)) ?_).trans ?_
  · rintro ⟨T, _ | p⟩ h
    · simp [candidates, priorHit] at h
    · obtain ⟨a, ha, hc⟩ := h
      obtain ⟨ready, _, rfl⟩ := (List.mem_map.mp ha)
      apply List.mem_filterMap.mpr
      exact ⟨(candidateAt C hb enc T p ready).key, hprior _ hc, enc.pointReads _⟩
  · refine (prepare_signature_known_le C w hd known).trans (add_le_add ?_ le_rfl)
    exact ENNReal.div_le_div_right (by exact_mod_cast List.length_filterMap_le enc.point prior) _

omit [DecidableEq Address] in
private theorem prepareRepeated_le (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (w : Witness C) (hHT : C.HT ≠ 0) (hEntries : 0 < C.stmt.commitments.length * cfg.reps) :
    Pr{let p ← SharedBitLocalPrivacy.prepare C w}[repeated (candidates C hb enc p)] ≤
      ∑ j ∈ Finset.range C.sets, (j : ℝ≥0∞) * (tomOrder : ℝ≥0∞)⁻¹ := by
  refine (prEvent_mono _ _ (fun p => ∃ st, p.2 = some st ∧ ¬ (st.transfers.map preparedTomMarker).Nodup) ?_).trans
    (prepare_marker_collision_le C w hHT hEntries)
  rintro ⟨T, _ | p⟩ h
  · simp [repeated, candidates] at h
  · refine ⟨p, rfl, fun hn => h ?_⟩
    have he : (((candidates C hb enc (T, some p)).map RootProgramming.Candidate.key).map enc.marker) =
        p.transfers.map preparedTomMarker := by
      simp only [candidates, List.map_map]
      congr 1
      funext ready
      simp only [Function.comp_apply, candidateAt, enc.markerReads, mkFrame, preparedTomMarker,
        List.head?_map, Option.map_map]
      rfl
    exact List.Nodup.of_map enc.marker (he.symm ▸ hn)

/-- The prior-address and same-presentation candidate birthday losses in the
native cache switch. The prior-address estimate charges the successful K
once across all candidate addresses. -/
noncomputable def rootLoss (C : Context G1 Tom cfg) (q : Nat) : ℝ≥0∞ :=
  q / ((p256Order - 5 : Nat) : ℝ≥0∞) + C.cap * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) +
    ∑ j ∈ Finset.range C.sets, (j : ℝ≥0∞) * (tomOrder : ℝ≥0∞)⁻¹

/-- Replacing the actual root cache lookups by fresh values programmed at the
prepared addresses changes the joint proof, query trace and raw cache by at
most the prior-address and candidate birthday losses. -/
theorem real_programmedTape_tv (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (w : Witness C) (hd : w.d ≠ 0) (hHT : C.HT ≠ 0) (hEntries : 0 < C.stmt.commitments.length * cfg.reps)
    (cache : Cache C Address) (prior : List Address) (hprior : ∀ a, (cache a).isSome → a ∈ prior) :
    letI : MeasurableSpace (Output G1 Tom Address cfg C.stmt.commitments.length) := ⊤
    measureETVDist (real C hb enc w cache) (rootTapeRun C hb enc w cache false) ≤ rootLoss C prior.length := by
  let : MeasurableSpace (Output G1 Tom Address cfg C.stmt.commitments.length) := ⊤
  let prep := SharedBitLocalPrivacy.prepare C w
  let packet (p : Input C) (raw : List (Raw C)) : RootProgramming.Prepared Address (Raw C) (Chosen C) (Input C) :=
    ⟨p, candidates C hb enc p, raw⟩
  let packed := prep >>= fun p => packet p <$> RootProgramming.tape (candidates C hb enc p).length
  let bad (p : Input C) := priorHit cache (candidates C hb enc p) ∨ repeated (candidates C hb enc p)
  let fullBad : RootProgramming.Prepared Address (Raw C) (Chosen C) (Input C) → Prop :=
    fun p => priorHit cache p.candidates ∨ repeated p.candidates
  have hbad : Pr{let p ← packed}[fullBad p] = Pr{let p ← prep}[bad p] := by
    unfold packed
    rw [prEvent_bind_eq_tsum]
    conv_rhs => rw [← bind_pure prep, prEvent_bind_eq_tsum]
    refine tsum_congr fun p => ?_
    congr 1
    rw [prEvent_map]
    change Pr{let _x ← RootProgramming.tape (candidates C hb enc p).length}[bad p] = Pr{let x ← pure p}[bad x]
    by_cases h : bad p <;> simp [h]
  have he (reuse : Bool) :
      (fun p : RootProgramming.Prepared Address (Raw C) (Chosen C) (Input C) =>
        render C p.parameter (RootProgramming.drive reuse p.candidates p.fresh cache)) <$> packed =
        rootTapeRun C hb enc w cache reuse := by
    unfold packed rootTapeRun
    simp only [map_bind, Functor.map_map]
    rfl
  rw [Socket.measureETVDist_congr (real_eq_cachedTape C hb enc w cache) EvalDistEq.rfl, ← he true, ← he false]
  refine (RootProgramming.drive_programmed_tv packed cache (render C)).trans ?_
  change Pr{let p ← packed}[fullBad p] ≤ _
  rw [hbad]
  exact (prEvent_or_le prep _ _).trans
    (add_le_add (preparePriorHit_le C hb enc w hd cache prior hprior) (prepareRepeated_le C hb enc w hHT hEntries))

private theorem selected_has_entered {A B Chal : Type} (ready : List (List (TransferPrepared A B Chal)))
    (cs : List Chal) (h : (finalizeTransferSets ready cs).selected.isSome) :
    0 < (finalizeTransferSets ready cs).entered.length := by
  rcases ready with _ | ⟨first, tail⟩
  · simp [finalizeTransferSets] at h
  rcases cs with _ | ⟨c, cs⟩
  · simp [finalizeTransferSets] at h
  cases hs : (first.map (finalizeTransferEntry c)).mapM Prod.snd <;> simp [finalizeTransferSets, hs]

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] in
private theorem drive_false_trace (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (T : Tm C) (p : Body C) (ready : List (ReadySet C)) (raw : List (Raw C)) (cache : Cache C Address) :
    let tape := raw.map (words C hb)
    let tr := finalizeTransferSets ready (sharedBitTransferTape tape)
    let r := RootProgramming.drive false (ready.map (candidateAt C hb enc T p)) raw cache
    tr.entered = (ready.take r.entered.length).map (List.map Prod.fst) ∧
      r.selected = tr.selected.map fun response => (selectedWords C tape tr, response) := by
  induction ready generalizing raw cache with
  | nil => simp [finalizeTransferSets, RootProgramming.drive]
  | cons ready rest ih =>
    cases raw with
    | nil => exact ⟨rfl, rfl⟩
    | cons a raw =>
      let c := words C hb a
      let vector (i : Fin (C.stmt.commitments.length * cfg.reps)) : Fin cfg.challengeBound :=
        c.transfer (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
      let addr := (candidateAt C hb enc T p ready).key
      let s := Function.update cache addr (some a)
      let reply := (ready.map (finalizeTransferEntry vector)).mapM Prod.snd
      let tape := raw.map (words C hb)
      let tr := finalizeTransferSets rest (sharedBitTransferTape tape)
      let rt := RootProgramming.drive false (rest.map (candidateAt C hb enc T p)) raw s
      have hc : (candidateAt C hb enc T p ready).respond a = reply.map (c, ·) := rfl
      have hvec : sharedBitTransferTape ((a :: raw).map (words C hb)) = vector :: sharedBitTransferTape tape := rfl
      obtain ⟨htr, hr⟩ := ih raw s
      change tr.entered = (rest.take rt.entered.length).map (List.map Prod.fst) at htr
      change rt.selected = tr.selected.map (fun response => (selectedWords C tape tr, response)) at hr
      dsimp only
      rw [hvec, List.map_cons]
      simp only [RootProgramming.drive, Bool.false_eq_true, ite_false, hc, finalizeTransferSets]
      have hReply : List.mapM Prod.snd (List.map (finalizeTransferEntry vector) ready) = reply := rfl
      rw [hReply]
      cases hreply : reply with
      | some responses =>
        simp [c, selectedWords]
      | none =>
        simp only [Option.map_none, RootProgramming.extend, List.length_cons,
          List.take_succ_cons, List.map_cons]
        change ready.map Prod.fst :: tr.entered = ready.map Prod.fst ::
          ((rest.take rt.entered.length).map (List.map Prod.fst)) ∧
          rt.selected = tr.selected.map (fun response =>
            (selectedWords C (c :: tape) ⟨ready.map Prod.fst :: tr.entered, tr.selected⟩, response))
        refine ⟨congrArg (ready.map Prod.fst :: ·) htr, hr.trans ?_⟩
        congr 1
        funext response
        congr 1
        unfold selectedWords
        by_cases hsel : tr.selected.isSome
        · have hp := selected_has_entered rest (sharedBitTransferTape tape) hsel
          change 0 < tr.entered.length at hp
          have he : tr.entered.length + 1 - 1 = (tr.entered.length - 1) + 1 :=
            (Nat.add_sub_cancel ..).trans (Nat.sub_add_cancel hp).symm
          simp only [hsel, ite_true, List.length_cons, he, List.getElem?_cons_succ]
        · simp [hsel]

omit [AddCommGroup Tom] [Module TomScalar Tom] in
private theorem finalizeLink_firsts {limbs reps bc : Nat} (c : ChallengeWords .sharedBit limbs reps bc)
    (p : LinkSMPrivacy.Prepared Tom) (hn : p.rounds.length = 128) :
    (LinkSMPrivacy.finalize c p).rounds.map Prod.fst = p.rounds.map Prod.fst := by
  have h (bits : List Bool) (rounds : List (SMPrivacy.Prepared Tom))
      (hlen : bits.length = rounds.length) :
      (bits.zipWith SMPrivacy.finalize rounds).map Prod.fst = rounds.map Prod.fst := by
    induction bits generalizing rounds with
    | nil =>
      cases rounds
      · rfl
      · simp at hlen
    | cons b bits ih =>
      cases rounds with
      | nil => simp at hlen
      | cons r rs =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp [SMPrivacy.finalize, ih _ hlen]
  exact h _ _ ((List.length_ofFn (f := c.smBit)).trans hn.symm)

/-- The addresses that were visible from the local trace, including rejected
transfer candidates but excluding every unentered spare set. -/
def enteredAddresses (C : Context G1 Tom cfg) (enc : Encoder G1 Tom Address)
    (v : SharedBitLocalPrivacy.View G1 Tom C.stmt.commitments.length) : List Address :=
  match v with
  | (_, none) => []
  | (T, some (salt, K, tr, body)) => tr.entered.map fun first =>
    enc.address (mkFrame C T salt K first body.onCurve body.linked body.link body.rounds)

/-- Attach the native public cache by installing the existing raw tape values
at the addresses determined by the simulator's first messages. -/
def programView (C : Context G1 Tom cfg) (enc : Encoder G1 Tom Address) (cache : Cache C Address)
    (raw : List (Raw C)) (v : SharedBitLocalPrivacy.View G1 Tom C.stmt.commitments.length) :
    Output G1 Tom Address cfg C.stmt.commitments.length :=
  let entered := (enteredAddresses C enc v).zip raw
  ⟨v, entered, RootProgramming.install cache entered⟩

private abbrev withTape (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (raw : List (Raw C)) : Context G1 Tom cfg :=
  { C with tape := fun _ _ _ i => words C hb (raw[i.val]?.getD default) }

private def witnessWithTape (C : Context G1 Tom cfg) (w : Witness C) (hb : cfg.bc ≤ 384) (raw : List (Raw C)) :
    Witness (withTape C hb raw) := ⟨w.m, w.s, w.d⟩

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] in
private theorem withTape_words (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (raw : List (Raw C))
    (hlen : raw.length = C.sets) (T : Tm C) (salt : DeviceSignatureSalt) (K : P256Point) :
    List.ofFn ((withTape C hb raw).tape T salt K) = raw.map (words C hb) := by
  apply List.ext_getElem (by simp [withTape, hlen])
  intro j hj hj'
  have hjr : j < raw.length := by simpa only [List.length_map] using hj'
  rw [List.getElem_ofFn, List.getElem_map]
  simp [withTape, List.getElem?_eq_getElem hjr]

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] in
private theorem programmed_render (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (input : Input C) (raw : List (Raw C)) (cache : Cache C Address) (hlen : raw.length = C.sets)
    (hn : ∀ p, input.2 = some p → p.link.rounds.length = 128) :
    render C input (RootProgramming.drive false (candidates C hb enc input) raw cache) =
      programView C enc cache raw (SharedBitLocalPrivacy.finalize (withTape C hb raw) input) := by
  rcases input with ⟨T, _ | p⟩
  · rfl
  let r := RootProgramming.drive false (candidates C hb enc (T, some p)) raw cache
  let tape := raw.map (words C hb)
  let tr := finalizeTransferSets p.transfers (sharedBitTransferTape tape)
  let chosen := selectedWords C tape tr
  obtain ⟨htr, hselect⟩ := drive_false_trace C hb enc T p p.transfers raw cache
  change tr.entered = (p.transfers.take r.entered.length).map (List.map Prod.fst) at htr
  change r.selected = tr.selected.map (fun response => (chosen, response)) at hselect
  have hrSelected : r.selected.map Prod.snd = tr.selected := by rw [hselect]; cases tr.selected <;> rfl
  have hrWords : (r.selected.map Prod.fst).getD C.fallback = chosen := by
    rw [hselect]
    unfold chosen selectedWords
    cases tr.selected <;> simp
  have hv : (render C (T, some p) r).view = SharedBitLocalPrivacy.finalize (withTape C hb raw) (T, some p) := by
    change (T, some (p.salt, p.K,
      (⟨(p.transfers.take r.entered.length).map (List.map Prod.fst), r.selected.map Prod.snd⟩ : TransferSelectionView G1 Tom),
      bodyReadback (r.selected.map Prod.snd).isSome
        (OnCurve.finalize (fieldChallenge ((r.selected.map Prod.fst).getD C.fallback).onCurve : TomScalar) p.oc)
        (LinkSMPrivacy.finalize ((r.selected.map Prod.fst).getD C.fallback) p.link))) = _
    rw [← htr, hrSelected, hrWords]
    simp only [SharedBitLocalPrivacy.finalize]
    rw [withTape_words C hb raw hlen T p.salt p.K]
    rfl
  have hkeys : enteredAddresses C enc (render C (T, some p) r).view =
      (((candidates C hb enc (T, some p)).map RootProgramming.Candidate.key).take r.entered.length) := by
    unfold render enteredAddresses
    simp only [candidates, List.map_map, List.map_take,
      bodyReadback, OnCurve.finalize, LinkSMPrivacy.finalize]
    have hb : ((List.ofFn ((r.selected.map Prod.fst).getD C.fallback).smBit).zipWith
          SMPrivacy.finalize p.link.rounds).map Prod.fst = p.link.rounds.map Prod.fst :=
      finalizeLink_firsts _ p.link (hn p rfl)
    simp only [hb]
    rfl
  have hq : r.entered = (enteredAddresses C enc (render C (T, some p) r).view).zip raw := by
    rw [hkeys]
    exact RootProgramming.drive_false_entered _ _ _
  have hs : r.cache = RootProgramming.install cache r.entered := RootProgramming.drive_cache _ _ _ _
  change render C (T, some p) r = _
  rw [← hv]
  change (⟨(render C (T, some p) r).view, r.entered, r.cache⟩ : Output G1 Tom Address cfg C.stmt.commitments.length) = _
  nth_rw 1 [hs]
  rw [hq]
  rfl

private noncomputable def fullTapeRun (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (w : Witness C) (cache : Cache C Address) : ProbComp (Output G1 Tom Address cfg C.stmt.commitments.length) := do
  let p ← SharedBitLocalPrivacy.prepare C w
  let raw ← RootProgramming.tape (Answer := Raw C) C.sets
  pure (render C p (RootProgramming.drive false (candidates C hb enc p) raw cache))

private theorem rootTape_eq_full (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (w : Witness C) (cache : Cache C Address) : rootTapeRun C hb enc w cache false =ᵈ fullTapeRun C hb enc w cache := by
  unfold rootTapeRun fullTapeRun
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun input hi => ?_
  rcases input with ⟨T, _ | p⟩
  · have hs : ∀ n : Nat, (fun raw : List (Raw C) => render C (T, none)
        (RootProgramming.drive false (candidates C hb enc (T, none)) raw cache)) <$> RootProgramming.tape n
          =ᵈ (pure ⟨(T, none), [], cache⟩ : ProbComp (Output G1 Tom Address cfg C.stmt.commitments.length)) := by
      intro n
      simp only [candidates, RootProgramming.drive, render]
      exact OracleComp.EvalDistEq.map_const _ _
    let f raw := render C (T, none) (RootProgramming.drive false (candidates C hb enc (T, none)) raw cache)
    change (f <$> RootProgramming.tape 0) =ᵈ (RootProgramming.tape C.sets >>= pure ∘ f)
    rw [← map_eq_bind_pure_comp]
    exact (hs 0).trans (hs C.sets).symm
  · have hlen : (candidates C hb enc (T, some p)).length = C.sets := by
      simp only [candidates, List.length_map]
      exact (prepare_counts C w hi rfl).1
    dsimp only
    rw [hlen, map_eq_bind_pure_comp]
    exact EvalDistEq.rfl

private theorem tape_length {A : Type} [SampleableType A] (n : Nat) {raw : List A}
    (ho : raw ∈ support (RootProgramming.tape n)) : raw.length = n := by
  induction n generalizing raw with
  | zero =>
    simp [RootProgramming.tape] at ho
    subst raw
    rfl
  | succ n ih =>
    simp only [RootProgramming.tape, List.replicate_succ, List.mapM_cons, mem_support_bind_iff,
      support_pure, Set.mem_singleton_iff] at ho
    obtain ⟨a, _, rest, hrest, rfl⟩ := ho
    simp only [List.length_cons, ih hrest]

private theorem fullTape_programView (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (w : Witness C) (cache : Cache C Address) : fullTapeRun C hb enc w cache =ᵈ
      (RootProgramming.tape (Answer := Raw C) C.sets >>= fun raw =>
        programView C enc cache raw <$> SharedBitLocalPrivacy.real (withTape C hb raw) (witnessWithTape C w hb raw)) := by
  unfold fullTapeRun
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun raw hr => ?_
  simp only [SharedBitLocalPrivacy.real_eq_prepared, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
  change ((SharedBitLocalPrivacy.prepare C w) >>= fun p => pure (render C p
    (RootProgramming.drive false (candidates C hb enc p) raw cache))) =ᵈ
    (SharedBitLocalPrivacy.prepare C w >>= fun p => pure (programView C enc cache raw
      (SharedBitLocalPrivacy.finalize (withTape C hb raw) p)))
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun p hp => ?_
  rw [programmed_render C hb enc p raw cache (tape_length C.sets hr) (fun ready hready =>
    (prepare_counts C w hp hready).2)]

/-- The native FS simulator samples raw tape values, simulates the entire
local public view against their projection and installs those raw values
at the addresses of the entered first messages. -/
noncomputable def sim (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (cache : Cache C Address) : ProbComp (Output G1 Tom Address cfg C.stmt.commitments.length) := do
  let raw ← RootProgramming.tape (Answer := Raw C) C.sets
  programView C enc cache raw <$> SharedBitLocalPrivacy.sim (withTape C hb raw)

/-- Rebuild the address of a typed proof, with transfers and rounds in the
same order as the prover's root call. -/
def proofAddress (C : Context G1 Tom cfg) (enc : Encoder G1 Tom Address) (salt : DeviceSignatureSalt)
    (first : DeviceAnnouncements G1 Tom C.stmt.commitments.length cfg.reps) : Address :=
  enc.address (mkFrame C first.tom salt first.noncePoint (List.ofFn fun e : Fin (C.stmt.commitments.length * cfg.reps) =>
    let (j, i) := finProdFinEquiv.symm e
    (first.transferG1 j i, first.transferTom j i)) first.onCurve first.linkedPoint first.link (List.ofFn first.sm))

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] in
private theorem install_last {A B : Type} [DecidableEq A] (cache : Socket.Cache A B)
    (xs : List (A × B)) {key : A} {reply : B} (h : xs.getLast? = some (key, reply)) :
    RootProgramming.install cache xs key = some reply := by
  induction xs using List.reverseRecOn with
  | nil => simp at h
  | append_singleton ys a _ =>
    have he : a = (key, reply) := by simpa using h
    subst a
    simp [RootProgramming.install, List.foldl_append]

private theorem zip_last {A B : Type} (xs : List A) (ys : List B)
    {a : A} {b : B} (hx : xs.getLast? = some a) (hy : ys[xs.length - 1]? = some b) :
    (xs.zip ys).getLast? = some (a, b) := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_some_iff] at hx
  rw [List.getElem?_eq_some_iff] at hy
  obtain ⟨hl, he⟩ := hx
  obtain ⟨hr, hf⟩ := hy
  have hlen : xs.length ≤ ys.length := by omega
  rw [List.getLast?_eq_getElem?, List.length_zip, Nat.min_eq_left hlen, List.getElem?_eq_some_iff]
  refine ⟨by simpa only [List.length_zip, Nat.min_eq_left hlen] using hl, ?_⟩
  rw [List.getElem_zip, he, hf]

/-- The selected native simulator output satisfies the exact parsed verifier.
The verifier's lookup at the successful proof address reads the very same
raw answer and projects its shared-bit challenge words. -/
theorem sim_success_verifies (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (cache : Cache C Address) (hGT : C.GT ≠ 0)
    (hBits : cfg.bx = C.stmt.limbBits) (hAllowed : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (hCfg : cfg.Valid) (hCount : C.stmt.commitments.length = 2 * ((256 + cfg.bx - 1) / cfg.bx))
    {out : Output G1 Tom Address cfg C.stmt.commitments.length} (ho : out ∈ support (sim C hb enc cache))
    {T : Tm C} {salt : DeviceSignatureSalt} {K : P256Point} {tr : TransferSelectionView G1 Tom} {body : BodyView Tom}
    {transfers : List TransferPayload} (hview : out.view = (T, some (salt, K, tr, body)))
    (hselected : tr.selected = some transfers) :
    ∃ (reply : Raw C) (ok : AcceptedView C T salt K tr transfers body (words C hb reply)),
      out.entered.getLast? = some (proofAddress C enc salt ok.first, reply) ∧
      out.cache (proofAddress C enc salt ok.first) = some reply := by
  unfold sim at ho
  simp only [mem_support_bind_iff, support_map, Set.mem_image] at ho
  obtain ⟨raw, hraw, v, hv, rfl⟩ := ho
  change v = (T, some (salt, K, tr, body)) at hview
  subst v
  obtain ⟨c, _, hc, ⟨ok⟩⟩ := SharedBitLocalPrivacy.sim_success_verifies (withTape C hb raw)
    hGT hBits hAllowed hCfg hCount hv hselected
  have hw := withTape_words C hb raw (tape_length C.sets hraw) T salt K
  rw [hw, List.getElem?_map] at hc
  cases hcell : raw[tr.entered.length - 1]? with
  | none => simp [hcell] at hc
  | some reply =>
    have he : words C hb reply = c := by simpa [hcell] using hc
    subst c
    let key := proofAddress C enc salt ok.first
    let publicView : SharedBitLocalPrivacy.View G1 Tom C.stmt.commitments.length := (T, some (salt, K, tr, body))
    have hk : (enteredAddresses C enc publicView).getLast? = some key := by
      change (tr.entered.map _).getLast? = some key
      rw [List.getLast?_map, ok.transferFirst]
      simp only [Option.map_some, key, proofAddress, ok.tom, ok.noncePoint, ok.onCurve, ok.linked, ok.link, ok.rounds]
    have hlen : (enteredAddresses C enc publicView).length = tr.entered.length := List.length_map _
    have hz := zip_last (enteredAddresses C enc publicView) raw hk (by rw [hlen]; exact hcell)
    let accepted : AcceptedView C T salt K tr transfers body (words C hb reply) :=
      ⟨ok.first, ok.response, ok.noncePoint, ok.tom, ok.transferFirst, ok.transferResponse, ok.onCurve,
        ok.linked, ok.link, ok.rounds, ok.responses, ok.verifies⟩
    exact ⟨reply, accepted, hz, install_last cache _ hz⟩

/-- Complete one-entry native shared-bit privacy. The joint output includes
success and failure, all entered lookup pairs and the final raw cache.
The ordinary local simulation loss and the native programming collision
loss are added. The digest function and the existing cache are fixed at
entry, so arbitrary public-context mixing can use the same pointwise bound. -/
theorem real_sim_tv (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (w : Witness C) (adm : Admitted C w) (hHT : C.HT ≠ 0) (hEntries : 0 < C.stmt.commitments.length * cfg.reps)
    (cache : Cache C Address) (prior : List Address) (hprior : ∀ a, (cache a).isSome → a ∈ prior) :
    letI : MeasurableSpace (Output G1 Tom Address cfg C.stmt.commitments.length) := ⊤
    measureETVDist (real C hb enc w cache) (sim C hb enc cache) ≤
      rootLoss C prior.length + (C.cap * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) +
        128 * (2 / ((p256Order - 1 : Nat) : ℝ≥0∞))) := by
  let : MeasurableSpace (Output G1 Tom Address cfg C.stmt.commitments.length) := ⊤
  let : MeasurableSpace (SharedBitLocalPrivacy.View G1 Tom C.stmt.commitments.length) := ⊤
  let : MeasurableSpace (List (Raw C)) := ⊤
  refine (measureETVDist_triangle _ (rootTapeRun C hb enc w cache false) _).trans
    (add_le_add (real_programmedTape_tv C hb enc w adm.secretNonzero hHT hEntries cache prior hprior) ?_)
  rw [Socket.measureETVDist_congr ((rootTape_eq_full C hb enc w cache).trans
    (fullTape_programView C hb enc w cache)) EvalDistEq.rfl]
  unfold sim
  refine (measureETVDist_bind_bind_le_lintegral _ _ _ Measurable.of_discrete Measurable.of_discrete
    (fun _ => C.cap * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) + 128 * (2 / ((p256Order - 1 : Nat) : ℝ≥0∞)))
    (ae_of_all _ fun raw => ?_)).trans ?_
  · have hAdm : Admitted (withTape C hb raw) (witnessWithTape C w hb raw) :=
      ⟨adm.secretNonzero, adm.limbed, adm.bbsOpens, adm.coordinates, adm.bbsSpan, adm.tomSpan⟩
    exact (measureETVDist_map_le
      (SharedBitLocalPrivacy.real (withTape C hb raw) (witnessWithTape C w hb raw))
      (SharedBitLocalPrivacy.sim (withTape C hb raw)) (programView C enc cache raw) Measurable.of_discrete).trans
      (SharedBitLocalPrivacy.real_sim_tv _ _ hAdm)
  · rw [lintegral_const]
    exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)

/-- The comparison survives any subsequent probabilistic observer with access
 to the presentation-stage view and final native oracle state. -/
theorem real_sim_observer_tv {Observed : Type} [MeasurableSpace Observed]
    (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (w : Witness C) (adm : Admitted C w) (hHT : C.HT ≠ 0) (hEntries : 0 < C.stmt.commitments.length * cfg.reps)
    (cache : Cache C Address) (prior : List Address) (hprior : ∀ a, (cache a).isSome → a ∈ prior)
    (observe : Output G1 Tom Address cfg C.stmt.commitments.length → ProbComp Observed) :
    measureETVDist (real C hb enc w cache >>= observe) (sim C hb enc cache >>= observe) ≤
      rootLoss C prior.length + (C.cap * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) +
        128 * (2 / ((p256Order - 1 : Nat) : ℝ≥0∞))) := by
  let : MeasurableSpace (Output G1 Tom Address cfg C.stmt.commitments.length) := ⊤
  exact (measureETVDist_bind_le _ _ observe Measurable.of_discrete).trans
    (real_sim_tv C hb enc w adm hHT hEntries cache prior hprior)

end DeviceBinding.SharedBitFSPrivacy
