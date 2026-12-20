-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedBitLocalPrivacy
import DeviceBinding.DeviceRootProgramming
import DeviceBinding.DeviceSeparateLookup
import DeviceBinding.DerivedQueryBound
import Socket.Proofs.S3.Cache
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
structure Output (G1 Tom Address : Type) (cfg : TransferConfig) (limbs : Nat)
    (Answer : Type := RawDeviceAnswer limbs cfg.reps) where
  view : SharedBitLocalPrivacy.View G1 Tom limbs
  entered : List (Address × Answer)
  cache : Socket.Cache Address Answer

private def mkFrame (C : Context G1 Tom cfg) (T : Tm C) (salt : DeviceSignatureSalt) (K : P256Point)
    (first : List (G1 × Tom)) (oc : OnCurve.First Tom) (linked : Tom × Tom) (link : PAAnnouncement Tom)
    (rounds : List (SMFirst Tom)) : Frame G1 Tom :=
  ⟨C.message T salt, K, first, oc, linked, link, rounds⟩
private abbrev ReadySet (C : Context G1 Tom cfg) :=
  List (TransferPrepared G1 Tom (Fin (C.stmt.commitments.length * cfg.reps) → Fin cfg.challengeBound))

private def candidateWith {Answer : Type} (C : Context G1 Tom cfg) (enc : Encoder G1 Tom Address)
    (project : Answer → Words C) (T : Tm C) (p : Body C) (ready : ReadySet C) :
    RootProgramming.Candidate Address Answer (Chosen C) :=
  let key := enc.address (mkFrame C T p.salt p.K (ready.map Prod.fst) p.oc.1 p.link.C_W p.link.link.1
    (p.link.rounds.map Prod.fst))
  ⟨key, fun raw =>
    let c := project raw
    let vector (i : Fin (C.stmt.commitments.length * cfg.reps)) :=
      c.transfer (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
    ((ready.map (finalizeTransferEntry vector)).mapM Prod.snd).map (c, ·)⟩

private abbrev candidateAt (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address) :=
  candidateWith C enc (words C hb)

private def projectedCandidates {Answer : Type} (C : Context G1 Tom cfg) (enc : Encoder G1 Tom Address)
    (project : Answer → Words C) (input : Input C) : List (RootProgramming.Candidate Address Answer (Chosen C)) :=
  match input with
  | (_, none) => []
  | (T, some p) => p.transfers.map (candidateWith C enc project T p)

private def candidates (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (input : Input C) : List (RootProgramming.Candidate Address (Raw C) (Chosen C)) :=
  match input with
  | (_, none) => []
  | (T, some p) => p.transfers.map (candidateAt C hb enc T p)

private def bodyReadback (accepted : Bool) (oc : OnCurve.LocalTranscript Tom)
    (link : LinkSMPrivacy.Transcript Tom) : BodyView Tom :=
  ⟨oc.1, link.C_W, link.link.1, link.rounds.map Prod.fst,
    if accepted then some (oc.2, link.link.2, link.rounds.map Prod.snd) else none⟩

private def readView (C : Context G1 Tom cfg) (input : Input C)
    (entered : Nat) (selected : Option (Chosen C)) : SharedBitLocalPrivacy.View G1 Tom C.stmt.commitments.length :=
  match input with
  | (T, none) => (T, none)
  | (T, some p) =>
    let tr : TransferSelectionView G1 Tom := ⟨(p.transfers.take entered).map (List.map Prod.fst), selected.map Prod.snd⟩
    let chosen := (selected.map Prod.fst).getD C.fallback
    (T, some (p.salt, p.K, tr, bodyReadback tr.selected.isSome
      (OnCurve.finalize (fieldChallenge chosen.onCurve : TomScalar) p.oc)
      (LinkSMPrivacy.finalize chosen p.link)))

private def render {Answer : Type} (C : Context G1 Tom cfg) (input : Input C)
    (r : RootProgramming.Result Address Answer (Chosen C)) : Output G1 Tom Address cfg C.stmt.commitments.length Answer :=
  ⟨readView C input r.entered.length r.selected, r.entered, r.cache⟩

/-- The real native FS device entry follows the actual lazy root cache. -/
noncomputable def real (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (w : Witness C) (cache : Cache C Address) : ProbComp (Output G1 Tom Address cfg C.stmt.commitments.length) := do
  let p ← SharedBitLocalPrivacy.prepare C w
  render C p <$> RootProgramming.lazy (candidates C hb enc p) cache

/-- The original shared-bit producer with challenge words read directly from a
shared cache answer. The output retains the entire answer used at each key. -/
noncomputable def realProjected {Answer : Type} [SampleableType Answer]
    (C : Context G1 Tom cfg) (enc : Encoder G1 Tom Address) (project : Answer → Words C)
    (w : Witness C) (cache : Socket.Cache Address Answer) :
    ProbComp (Output G1 Tom Address cfg C.stmt.commitments.length Answer) := do
  let p ← SharedBitLocalPrivacy.prepare C w
  render C p <$> RootProgramming.lazy (projectedCandidates C enc project p) cache

/-- The signer cap was exhausted or no transfer set passed its response check. -/
def aborts {limbs : Nat} (view : SharedBitLocalPrivacy.View G1 Tom limbs) : Prop :=
  match view.2 with
  | none => True
  | some (_, _, tr, _) => tr.selected = none

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] in
private theorem lazy_selected_of_total {A R : Type} [SampleableType A]
    (cs : List (RootProgramming.Candidate Address A R)) (cache : Socket.Cache Address A)
    (h : ∃ c ∈ cs, ∀ a, (c.respond a).isSome) {out : RootProgramming.Result Address A R}
    (hout : out ∈ support (RootProgramming.lazy cs cache)) : out.selected.isSome := by
  induction cs generalizing cache out with
  | nil => simp at h
  | cons c tail ih =>
    let lookup : ProbComp A := match cache c.key with
      | none => $ᵗ A
      | some a => pure a
    have hrun : RootProgramming.lazy (c :: tail) cache = (lookup >>= fun a =>
        let next := Function.update cache c.key (some a)
        match c.respond a with
        | none => RootProgramming.extend c a <$> RootProgramming.lazy tail next
        | some ans => pure ⟨next, [(c.key, a)], some ans⟩) := by
      rw [RootProgramming.lazy]
      unfold lookup
      cases cache c.key <;> rfl
    rw [hrun, mem_support_bind_iff] at hout
    obtain ⟨a, _, hout⟩ := hout
    cases ha : c.respond a with
    | none =>
      have ht : ∃ x ∈ tail, ∀ a, (x.respond a).isSome := by
        obtain ⟨x, hx, hr⟩ := h
        rcases List.mem_cons.mp hx with he | hx
        · subst x
          have hh := hr a
          simp [ha] at hh
        · exact ⟨x, hx, hr⟩
      rw [ha, support_map] at hout
      obtain ⟨o, ho, rfl⟩ := hout
      exact ih _ ht (out := o) ho
    | some ans =>
      simp only [ha, support_pure, Set.mem_singleton_iff] at hout
      subst out
      rfl

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] [DecidableEq Address] in
private theorem candidateWith_total {Answer : Type} (C : Context G1 Tom cfg) (enc : Encoder G1 Tom Address)
    (project : Answer → Words C) (T : Tm C) (p : Body C) (ready : ReadySet C)
    (h : transferSetTotal ready) (raw : Answer) :
    ((candidateWith C enc project T p ready).respond raw).isSome := by
  simp only [candidateWith, Option.isSome_map]
  exact transferSetTotal_replies h _

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] [DecidableEq Address] in
private theorem candidateAt_total (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (T : Tm C) (p : Body C) (ready : ReadySet C) (h : transferSetTotal ready) (raw : Raw C) :
    ((candidateAt C hb enc T p ready).respond raw).isSome :=
  candidateWith_total C enc (words C hb) T p ready h raw

/-- The signer and transfer abort bound holds for every reached cache and
any function projecting the challenge words from its lookup answers. -/
theorem realProjected_abort_le {Answer : Type} [SampleableType Answer]
    (C : Context G1 Tom cfg) (enc : Encoder G1 Tom Address) (project : Answer → Words C)
    (w : Witness C) (cache : Socket.Cache Address Answer) (hm : ∀ j, w.m j < 2 ^ cfg.bx) (signerTail : ℝ≥0∞)
    (hRetry : ∀ rho : Fin C.stmt.commitments.length → TomScalar,
      retryFailure C w (tomValues C w rho) ^ C.cap ≤ signerTail) :
    Pr{let o ← realProjected C enc project w cache}[aborts o.view] ≤ signerTail +
      (((C.stmt.commitments.length * cfg.reps : Nat) : ℝ≥0∞) * transferMaskLoss cfg) ^ C.sets := by
  unfold realProjected
  refine (prEvent_bind_le_prEvent_of_support _ _ noGuaranteedReply _ ?_).trans
    (prepare_noGuaranteedReply_le C w hm signerTail hRetry)
  rintro ⟨T, _ | p⟩ _ hguaranteed
  · exact (hguaranteed trivial).elim
  · have hs : ∃ ready ∈ p.transfers, transferSetTotal ready := by
      classical
      simpa only [noGuaranteedReply, not_forall, not_imp, not_not, exists_prop] using hguaranteed
    rw [prEvent_map]
    refine prEvent_eq_zero_of_forall_mem_support _ _ fun out hout => ?_
    have he := lazy_selected_of_total _ cache (out := out) ?_ hout
    · simpa [aborts, render, readView, Option.isSome_iff_ne_none] using he
    · obtain ⟨ready, hmem, htotal⟩ := hs
      exact ⟨candidateWith C enc project T p ready, List.mem_map_of_mem hmem,
        candidateWith_total C enc project T p ready htotal⟩

/-- The device-only native cache has the same reached-state abort bound. -/
theorem real_abort_le (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (w : Witness C) (cache : Cache C Address) (hm : ∀ j, w.m j < 2 ^ cfg.bx) (signerTail : ℝ≥0∞)
    (hRetry : ∀ rho : Fin C.stmt.commitments.length → TomScalar,
      retryFailure C w (tomValues C w rho) ^ C.cap ≤ signerTail) :
    Pr{let o ← real C hb enc w cache}[aborts o.view] ≤ signerTail +
      (((C.stmt.commitments.length * cfg.reps : Nat) : ℝ≥0∞) * transferMaskLoss cfg) ^ C.sets :=
  realProjected_abort_le C enc (words C hb) w cache hm signerTail hRetry

private noncomputable def projectedRootTapeRun {Answer : Type} [SampleableType Answer]
    (C : Context G1 Tom cfg) (enc : Encoder G1 Tom Address) (project : Answer → Words C)
    (w : Witness C) (cache : Socket.Cache Address Answer) (reuse : Bool) :
    ProbComp (Output G1 Tom Address cfg C.stmt.commitments.length Answer) := do
  let p ← SharedBitLocalPrivacy.prepare C w
  let cs := projectedCandidates C enc project p
  (fun raw => render C p (RootProgramming.drive reuse cs raw cache)) <$> RootProgramming.tape cs.length

private theorem realProjected_eq_cachedTape {Answer : Type} [SampleableType Answer]
    (C : Context G1 Tom cfg) (enc : Encoder G1 Tom Address) (project : Answer → Words C)
    (w : Witness C) (cache : Socket.Cache Address Answer) :
    realProjected C enc project w cache =ᵈ projectedRootTapeRun C enc project w cache true := by
  unfold realProjected projectedRootTapeRun
  refine EvalDistEq.rfl.bind fun p => ?_
  have he := (RootProgramming.drive_true_eq_lazy (projectedCandidates C enc project p) cache).symm.map (render C p)
  rw [Functor.map_map] at he
  exact he

/-- Pre-sample one raw answer for each prepared candidate, and use cached
answers if instructed. This separates fresh coins from lookup order. -/
noncomputable def rootTapeRun (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (w : Witness C) (cache : Cache C Address) (reuse : Bool) :
    ProbComp (Output G1 Tom Address cfg C.stmt.commitments.length) :=
  projectedRootTapeRun C enc (words C hb) w cache reuse

/-- Eager raw draws preserve the honest native lazy evaluation exactly when
old values still take precedence. -/
theorem real_eq_cachedTape (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (w : Witness C) (cache : Cache C Address) : real C hb enc w cache =ᵈ rootTapeRun C hb enc w cache true :=
  realProjected_eq_cachedTape C enc (words C hb) w cache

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
private theorem prepareRepeated_le {Answer : Type} (C : Context G1 Tom cfg) (enc : Encoder G1 Tom Address)
    (project : Answer → Words C)
    (w : Witness C) (hHT : C.HT ≠ 0) (hEntries : 0 < C.stmt.commitments.length * cfg.reps) :
    Pr{let p ← SharedBitLocalPrivacy.prepare C w}[repeated (projectedCandidates C enc project p)] ≤
      ∑ j ∈ Finset.range C.sets, (j : ℝ≥0∞) * (tomOrder : ℝ≥0∞)⁻¹ := by
  refine (prEvent_mono _ _ (fun p => ∃ st, p.2 = some st ∧ ¬ (st.transfers.map preparedTomMarker).Nodup) ?_).trans
    (prepare_marker_collision_le C w hHT hEntries)
  rintro ⟨T, _ | p⟩ h
  · simp [repeated, projectedCandidates] at h
  · refine ⟨p, rfl, fun hn => h ?_⟩
    have he : (((projectedCandidates C enc project (T, some p)).map RootProgramming.Candidate.key).map enc.marker) =
        p.transfers.map preparedTomMarker := by
      simp only [projectedCandidates, List.map_map]
      congr 1
      funext ready
      simp only [Function.comp_apply, candidateWith, enc.markerReads, mkFrame, preparedTomMarker,
        List.head?_map, Option.map_map]
      rfl
    exact List.Nodup.of_map enc.marker (he.symm ▸ hn)

/-- At most one birthday term per candidate pair, via its first Tom transfer point. -/
noncomputable def candidateCollisionLoss (sets : Nat) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range sets, (j : ℝ≥0∞) * (tomOrder : ℝ≥0∞)⁻¹

/-- The prior-address and same-presentation candidate birthday losses in the
native cache switch. The prior-address estimate charges the successful K
once across all candidate addresses. -/
noncomputable def rootLoss (C : Context G1 Tom cfg) (q : Nat) : ℝ≥0∞ :=
  q / ((p256Order - 5 : Nat) : ℝ≥0∞) + C.cap * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) +
    ∑ j ∈ Finset.range C.sets, (j : ℝ≥0∞) * (tomOrder : ℝ≥0∞)⁻¹

private theorem realProjected_programmedTape_tv {Answer : Type} [SampleableType Answer]
    (C : Context G1 Tom cfg) (enc : Encoder G1 Tom Address) (project : Answer → Words C)
    (w : Witness C) (hHT : C.HT ≠ 0) (hEntries : 0 < C.stmt.commitments.length * cfg.reps)
    (cache : Socket.Cache Address Answer) (hitLoss : ℝ≥0∞)
    (hitBound : Pr{let p ← SharedBitLocalPrivacy.prepare C w}[priorHit cache (projectedCandidates C enc project p)]
      ≤ hitLoss) :
    letI : MeasurableSpace (Output G1 Tom Address cfg C.stmt.commitments.length Answer) := ⊤
    measureETVDist (realProjected C enc project w cache) (projectedRootTapeRun C enc project w cache false) ≤
      hitLoss + candidateCollisionLoss C.sets := by
  let : MeasurableSpace (Output G1 Tom Address cfg C.stmt.commitments.length Answer) := ⊤
  let prep := SharedBitLocalPrivacy.prepare C w
  let packet (p : Input C) (raw : List Answer) : RootProgramming.Prepared Address Answer (Chosen C) (Input C) :=
    ⟨p, projectedCandidates C enc project p, raw⟩
  let packed := prep >>= fun p => packet p <$> RootProgramming.tape (projectedCandidates C enc project p).length
  let bad (p : Input C) := priorHit cache (projectedCandidates C enc project p) ∨ repeated (projectedCandidates C enc project p)
  let fullBad : RootProgramming.Prepared Address Answer (Chosen C) (Input C) → Prop :=
    fun p => priorHit cache p.candidates ∨ repeated p.candidates
  have hbad : Pr{let p ← packed}[fullBad p] = Pr{let p ← prep}[bad p] := by
    unfold packed
    rw [prEvent_bind_eq_tsum]
    conv_rhs => rw [← bind_pure prep, prEvent_bind_eq_tsum]
    refine tsum_congr fun p => ?_
    congr 1
    rw [prEvent_map]
    change Pr{let _x ← RootProgramming.tape (projectedCandidates C enc project p).length}[bad p] = Pr{let x ← pure p}[bad x]
    by_cases h : bad p <;> simp [h]
  have he (reuse : Bool) :
      (fun p : RootProgramming.Prepared Address Answer (Chosen C) (Input C) =>
        render C p.parameter (RootProgramming.drive reuse p.candidates p.fresh cache)) <$> packed =
        projectedRootTapeRun C enc project w cache reuse := by
    unfold packed projectedRootTapeRun
    simp only [map_bind, Functor.map_map]
    rfl
  rw [Socket.measureETVDist_congr (realProjected_eq_cachedTape C enc project w cache) EvalDistEq.rfl, ← he true, ← he false]
  refine (RootProgramming.drive_programmed_tv packed cache (render C)).trans ?_
  change Pr{let p ← packed}[fullBad p] ≤ _
  rw [hbad]
  exact (prEvent_or_le prep _ _).trans
    (add_le_add hitBound (prepareRepeated_le C enc project w hHT hEntries))

/-- Replacing the actual root cache lookups by fresh values programmed at the
prepared addresses changes the joint proof, query trace and raw cache by at
most the prior-address and candidate birthday losses. -/
theorem real_programmedTape_tv (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (w : Witness C) (hd : w.d ≠ 0) (hHT : C.HT ≠ 0) (hEntries : 0 < C.stmt.commitments.length * cfg.reps)
    (cache : Cache C Address) (prior : List Address) (hprior : ∀ a, (cache a).isSome → a ∈ prior) :
    letI : MeasurableSpace (Output G1 Tom Address cfg C.stmt.commitments.length) := ⊤
    measureETVDist (real C hb enc w cache) (rootTapeRun C hb enc w cache false) ≤ rootLoss C prior.length :=
  realProjected_programmedTape_tv C enc (words C hb) w hHT hEntries cache _
    (preparePriorHit_le C hb enc w hd cache prior hprior)

private theorem selected_has_entered {A B Chal : Type} (ready : List (List (TransferPrepared A B Chal)))
    (cs : List Chal) (h : (finalizeTransferSets ready cs).selected.isSome) :
    0 < (finalizeTransferSets ready cs).entered.length := by
  rcases ready with _ | ⟨first, tail⟩
  · simp [finalizeTransferSets] at h
  rcases cs with _ | ⟨c, cs⟩
  · simp [finalizeTransferSets] at h
  cases hs : (first.map (finalizeTransferEntry c)).mapM Prod.snd <;> simp [finalizeTransferSets, hs]

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] in
private theorem drive_false_trace {Answer : Type} (C : Context G1 Tom cfg) (enc : Encoder G1 Tom Address)
    (project : Answer → Words C)
    (T : Tm C) (p : Body C) (ready : List (ReadySet C)) (raw : List Answer)
    (cache : Socket.Cache Address Answer) :
    let tape := raw.map project
    let tr := finalizeTransferSets ready (sharedBitTransferTape tape)
    let r := RootProgramming.drive false (ready.map (candidateWith C enc project T p)) raw cache
    tr.entered = (ready.take r.entered.length).map (List.map Prod.fst) ∧
      r.selected = tr.selected.map fun response => (selectedWords C tape tr, response) := by
  induction ready generalizing raw cache with
  | nil => simp [finalizeTransferSets, RootProgramming.drive]
  | cons ready rest ih =>
    cases raw with
    | nil => exact ⟨rfl, rfl⟩
    | cons a raw =>
      let c := project a
      let vector (i : Fin (C.stmt.commitments.length * cfg.reps)) : Fin cfg.challengeBound :=
        c.transfer (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
      let addr := (candidateWith C enc project T p ready).key
      let s := Function.update cache addr (some a)
      let reply := (ready.map (finalizeTransferEntry vector)).mapM Prod.snd
      let tape := raw.map project
      let tr := finalizeTransferSets rest (sharedBitTransferTape tape)
      let rt := RootProgramming.drive false (rest.map (candidateWith C enc project T p)) raw s
      have hc : (candidateWith C enc project T p ready).respond a = reply.map (c, ·) := rfl
      have hvec : sharedBitTransferTape ((a :: raw).map project) = vector :: sharedBitTransferTape tape := rfl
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

/-- Attach the native public cache by installing the existing tape values
at the addresses determined by the simulator's first messages. -/
def programProjectedView {Answer : Type} (C : Context G1 Tom cfg) (enc : Encoder G1 Tom Address)
    (cache : Socket.Cache Address Answer) (raw : List Answer)
    (v : SharedBitLocalPrivacy.View G1 Tom C.stmt.commitments.length) :
    Output G1 Tom Address cfg C.stmt.commitments.length Answer :=
  let entered := (enteredAddresses C enc v).zip raw
  ⟨v, entered, RootProgramming.install cache entered⟩

/-- Attach the native raw cache values to their entered public addresses. -/
def programView (C : Context G1 Tom cfg) (enc : Encoder G1 Tom Address) (cache : Cache C Address)
    (raw : List (Raw C)) (v : SharedBitLocalPrivacy.View G1 Tom C.stmt.commitments.length) :
    Output G1 Tom Address cfg C.stmt.commitments.length :=
  programProjectedView C enc cache raw v

private abbrev withProjectedTape {Answer : Type} (C : Context G1 Tom cfg) (project : Answer → Words C)
    (fallback : Words C) (raw : List Answer) : Context G1 Tom cfg :=
  { C with tape := fun _ _ _ i => (raw[i.val]?.map project).getD fallback }

private abbrev withTape (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (raw : List (Raw C)) : Context G1 Tom cfg :=
  withProjectedTape C (words C hb) (words C hb default) raw

private def witnessWithProjectedTape {Answer : Type} (C : Context G1 Tom cfg) (w : Witness C)
    (project : Answer → Words C) (fallback : Words C) (raw : List Answer) :
    Witness (withProjectedTape C project fallback raw) := ⟨w.m, w.s, w.d⟩

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] in
private theorem withProjectedTape_words {Answer : Type} (C : Context G1 Tom cfg) (project : Answer → Words C)
    (fallback : Words C) (raw : List Answer)
    (hlen : raw.length = C.sets) (T : Tm C) (salt : DeviceSignatureSalt) (K : P256Point) :
    List.ofFn ((withProjectedTape C project fallback raw).tape T salt K) = raw.map project := by
  apply List.ext_getElem (by simp [withProjectedTape, hlen])
  intro j hj hj'
  have hjr : j < raw.length := by simpa only [List.length_map] using hj'
  rw [List.getElem_ofFn, List.getElem_map]
  simp [withProjectedTape, List.getElem?_eq_getElem hjr]

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] in
private theorem programmed_render {Answer : Type} (C : Context G1 Tom cfg) (enc : Encoder G1 Tom Address)
    (project : Answer → Words C) (fallback : Words C)
    (input : Input C) (raw : List Answer) (cache : Socket.Cache Address Answer) (hlen : raw.length = C.sets)
    (hn : ∀ p, input.2 = some p → p.link.rounds.length = 128) :
    render C input (RootProgramming.drive false (projectedCandidates C enc project input) raw cache) =
      programProjectedView C enc cache raw (SharedBitLocalPrivacy.finalize (withProjectedTape C project fallback raw) input) := by
  rcases input with ⟨T, _ | p⟩
  · rfl
  let r := RootProgramming.drive false (projectedCandidates C enc project (T, some p)) raw cache
  let tape := raw.map project
  let tr := finalizeTransferSets p.transfers (sharedBitTransferTape tape)
  let chosen := selectedWords C tape tr
  obtain ⟨htr, hselect⟩ := drive_false_trace C enc project T p p.transfers raw cache
  change tr.entered = (p.transfers.take r.entered.length).map (List.map Prod.fst) at htr
  change r.selected = tr.selected.map (fun response => (chosen, response)) at hselect
  have hrSelected : r.selected.map Prod.snd = tr.selected := by rw [hselect]; cases tr.selected <;> rfl
  have hrWords : (r.selected.map Prod.fst).getD C.fallback = chosen := by
    rw [hselect]
    unfold chosen selectedWords
    cases tr.selected <;> simp
  have hv : (render C (T, some p) r).view = SharedBitLocalPrivacy.finalize (withProjectedTape C project fallback raw) (T, some p) := by
    change (T, some (p.salt, p.K,
      (⟨(p.transfers.take r.entered.length).map (List.map Prod.fst), r.selected.map Prod.snd⟩ : TransferSelectionView G1 Tom),
      bodyReadback (r.selected.map Prod.snd).isSome
        (OnCurve.finalize (fieldChallenge ((r.selected.map Prod.fst).getD C.fallback).onCurve : TomScalar) p.oc)
        (LinkSMPrivacy.finalize ((r.selected.map Prod.fst).getD C.fallback) p.link))) = _
    rw [← htr, hrSelected, hrWords]
    simp only [SharedBitLocalPrivacy.finalize]
    rw [withProjectedTape_words C project fallback raw hlen T p.salt p.K]
    rfl
  have hkeys : enteredAddresses C enc (render C (T, some p) r).view =
      (((projectedCandidates C enc project (T, some p)).map RootProgramming.Candidate.key).take r.entered.length) := by
    unfold render readView enteredAddresses
    simp only [projectedCandidates, List.map_map, List.map_take,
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
  change (⟨(render C (T, some p) r).view, r.entered, r.cache⟩ : Output G1 Tom Address cfg C.stmt.commitments.length Answer) = _
  nth_rw 1 [hs]
  rw [hq]
  rfl

private noncomputable def fullTapeRun {Answer : Type} [SampleableType Answer]
    (C : Context G1 Tom cfg) (enc : Encoder G1 Tom Address) (project : Answer → Words C)
    (w : Witness C) (cache : Socket.Cache Address Answer) : ProbComp (Output G1 Tom Address cfg C.stmt.commitments.length Answer) := do
  let p ← SharedBitLocalPrivacy.prepare C w
  let raw ← RootProgramming.tape (Answer := Answer) C.sets
  pure (render C p (RootProgramming.drive false (projectedCandidates C enc project p) raw cache))

private theorem rootTape_eq_full {Answer : Type} [SampleableType Answer]
    (C : Context G1 Tom cfg) (enc : Encoder G1 Tom Address) (project : Answer → Words C)
    (w : Witness C) (cache : Socket.Cache Address Answer) : projectedRootTapeRun C enc project w cache false =ᵈ fullTapeRun C enc project w cache := by
  unfold projectedRootTapeRun fullTapeRun
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun input hi => ?_
  rcases input with ⟨T, _ | p⟩
  · have hs : ∀ n : Nat, (fun raw : List Answer => render C (T, none)
        (RootProgramming.drive false (projectedCandidates C enc project (T, none)) raw cache)) <$> RootProgramming.tape n
          =ᵈ (pure ⟨(T, none), [], cache⟩ : ProbComp (Output G1 Tom Address cfg C.stmt.commitments.length Answer)) := by
      intro n
      simp only [projectedCandidates, RootProgramming.drive, render, readView]
      exact OracleComp.EvalDistEq.map_const _ _
    let f raw := render C (T, none) (RootProgramming.drive false (projectedCandidates C enc project (T, none)) raw cache)
    change (f <$> RootProgramming.tape 0) =ᵈ (RootProgramming.tape C.sets >>= pure ∘ f)
    rw [← map_eq_bind_pure_comp]
    exact (hs 0).trans (hs C.sets).symm
  · have hlen : (projectedCandidates C enc project (T, some p)).length = C.sets := by
      simp only [projectedCandidates, List.length_map]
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

private theorem fullTape_programView {Answer : Type} [SampleableType Answer]
    (C : Context G1 Tom cfg) (enc : Encoder G1 Tom Address) (project : Answer → Words C) (fallback : Words C)
    (w : Witness C) (cache : Socket.Cache Address Answer) : fullTapeRun C enc project w cache =ᵈ
      (RootProgramming.tape (Answer := Answer) C.sets >>= fun raw =>
        programProjectedView C enc cache raw <$>
          SharedBitLocalPrivacy.real (withProjectedTape C project fallback raw)
            (witnessWithProjectedTape C w project fallback raw)) := by
  unfold fullTapeRun
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun raw hr => ?_
  simp only [SharedBitLocalPrivacy.real_eq_prepared, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]
  change ((SharedBitLocalPrivacy.prepare C w) >>= fun p => pure (render C p
    (RootProgramming.drive false (projectedCandidates C enc project p) raw cache))) =ᵈ
    (SharedBitLocalPrivacy.prepare C w >>= fun p => pure (programProjectedView C enc cache raw
      (SharedBitLocalPrivacy.finalize (withProjectedTape C project fallback raw) p)))
  refine OracleComp.EvalDistEq.bind_congr_of_support _ fun p hp => ?_
  rw [programmed_render C enc project fallback p raw cache (tape_length C.sets hr) (fun ready hready =>
    (prepare_counts C w hp hready).2)]

/-- Draw a complete tape of shared-oracle answers. The local simulator
reads their device words and installs each whole answer at its entered address. -/
noncomputable def simProjected {Answer : Type} [SampleableType Answer]
    (C : Context G1 Tom cfg) (enc : Encoder G1 Tom Address) (project : Answer → Words C)
    (fallback : Words C) (cache : Socket.Cache Address Answer) :
    ProbComp (Output G1 Tom Address cfg C.stmt.commitments.length Answer) := do
  let raw ← RootProgramming.tape (Answer := Answer) C.sets
  programProjectedView C enc cache raw <$> SharedBitLocalPrivacy.sim (withProjectedTape C project fallback raw)

/-- The native FS simulator with raw tape values. -/
noncomputable def sim (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (cache : Cache C Address) : ProbComp (Output G1 Tom Address cfg C.stmt.commitments.length) :=
  simProjected C enc (words C hb) (words C hb default) cache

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
  unfold sim simProjected at ho
  simp only [mem_support_bind_iff, support_map, Set.mem_image] at ho
  obtain ⟨raw, hraw, v, hv, rfl⟩ := ho
  change v = (T, some (salt, K, tr, body)) at hview
  subst v
  obtain ⟨c, _, hc, ⟨ok⟩⟩ := SharedBitLocalPrivacy.sim_success_verifies (withTape C hb raw)
    hGT hBits hAllowed hCfg hCount hv hselected
  have hw := withProjectedTape_words C (words C hb) (words C hb default) raw (tape_length C.sets hraw) T salt K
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

/-- A producer only changes the cache at its own binding addresses. -/
theorem realProjected_preserves {Answer : Type} [SampleableType Answer]
    (C : Context G1 Tom cfg) (enc : Encoder G1 Tom Address) (project : Answer → Words C)
    (w : Witness C) (cache : Socket.Cache Address Answer)
    {out : Output G1 Tom Address cfg C.stmt.commitments.length Answer}
    (ho : out ∈ support (realProjected C enc project w cache)) (key : Address)
    (hKey : ∀ frame, key ≠ enc.address frame) : out.cache key = cache key := by
  simp only [realProjected, mem_support_bind_iff, support_map, Set.mem_image] at ho
  obtain ⟨⟨T, input⟩, _, r, hr, rfl⟩ := ho
  apply RootProgramming.lazy_preserves _ _ hr key
  rcases input with _ | p
  · simp [projectedCandidates]
  · intro c hc
    change c ∈ p.transfers.map (candidateWith C enc project T p) at hc
    obtain ⟨ready, _, rfl⟩ := List.mem_map.mp hc
    exact hKey _

/-- The final selected cache answer supplies the precise words accepted by the
parsed verifier. Projecting the device words leaves the whole answer available. -/
theorem realProjected_success_verifies {Answer : Type} [SampleableType Answer]
    (C : Context G1 Tom cfg) (enc : Encoder G1 Tom Address) (project : Answer → Words C)
    (w : Witness C) (adm : Admitted C w) (cache : Socket.Cache Address Answer) (hGT : C.GT ≠ 0)
    (hBits : cfg.bx = C.stmt.limbBits) (hAllowed : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (hCfg : cfg.Valid) (hCount : C.stmt.commitments.length = 2 * ((256 + cfg.bx - 1) / cfg.bx))
    {out : Output G1 Tom Address cfg C.stmt.commitments.length Answer}
    (ho : out ∈ support (realProjected C enc project w cache))
    {T : Tm C} {salt : DeviceSignatureSalt} {K : P256Point} {tr : TransferSelectionView G1 Tom} {body : BodyView Tom}
    {transfers : List TransferPayload} (hview : out.view = (T, some (salt, K, tr, body)))
    (hselected : tr.selected = some transfers) :
    ∃ (reply : Answer) (ok : AcceptedView C T salt K tr transfers body (project reply)),
      out.entered.getLast? = some (proofAddress C enc salt ok.first, reply) ∧
      out.cache (proofAddress C enc salt ok.first) = some reply := by
  simp only [realProjected, mem_support_bind_iff, support_map, Set.mem_image] at ho
  obtain ⟨⟨T0, input⟩, hInput, r, hr, rfl⟩ := ho
  rcases input with _ | p
  · simp [render, readView] at hview
  rcases hv : r.selected with _ | ⟨chosen, rs⟩
  · simp only [render, readView, hv, Option.map_none, Option.getD_none] at hview
    cases hview
    cases hselected
  · let tr' : TransferSelectionView G1 Tom := ⟨(p.transfers.take r.entered.length).map (List.map Prod.fst), some rs⟩
    have he : (render C (T0, some p) r).view = (T0, some (p.salt, p.K, tr',
        bodyView true (OnCurve.finalize (fieldChallenge chosen.onCurve : TomScalar) p.oc)
          (LinkSMPrivacy.finalize chosen p.link))) := by
      simp only [render, readView, hv, Option.map_some, Option.getD_some, tr']
      rfl
    simp only [he, Prod.mk.injEq, Option.some.injEq] at hview
    obtain ⟨hT, hSalt, hPoint, hTr, hBody⟩ := hview
    subst T
    subst salt
    subst K
    subst tr
    subst body
    have hrs : rs = transfers := Option.some.inj hselected
    subst transfers
    obtain ⟨i, raw, hi, hResponse, hTrace, hCache⟩ := RootProgramming.lazy_success _ _ hr hv
    let j : Fin p.transfers.length := ⟨i.val, by simpa only [projectedCandidates, List.length_map] using i.isLt⟩
    let ready : ReadySet C := p.transfers[j]
    let candidate := candidateWith C enc project T0 p ready
    have hCandidate : (projectedCandidates C enc project (T0, some p))[i] = candidate := by
      change (p.transfers.map (candidateWith C enc project T0 p))[i.val] = candidate
      rw [List.getElem_map]
      rfl
    rw [hCandidate] at hResponse hTrace hCache
    let vector (e : Fin (C.stmt.commitments.length * cfg.reps)) : Fin cfg.challengeBound :=
      (project raw).transfer (finProdFinEquiv.symm e).1 (finProdFinEquiv.symm e).2
    change ((ready.map (finalizeTransferEntry vector)).mapM Prod.snd).map (project raw, ·) =
      some (chosen, rs) at hResponse
    have hMap : (ready.map (finalizeTransferEntry vector)).mapM Prod.snd = some rs ∧ project raw = chosen := by
      generalize h : (ready.map (finalizeTransferEntry vector)).mapM Prod.snd = response at hResponse ⊢
      cases response with
      | none => cases hResponse
      | some found =>
        obtain ⟨hw, hr⟩ := Prod.mk.inj (Option.some.inj hResponse)
        exact ⟨congrArg some hr, hw⟩
    obtain ⟨hReply, hWords⟩ := hMap
    subst chosen
    have hLast : tr'.entered.getLast? = some (ready.map Prod.fst) := by
      change ((p.transfers.take r.entered.length).map (List.map Prod.fst)).getLast? = _
      rw [← hi, List.take_add_one, List.getElem?_eq_getElem j.isLt, Option.toList_some, List.map_append]
      exact List.getLast?_eq_some_iff.mpr ⟨_, rfl⟩
    obtain ⟨ok⟩ := prepared_success_verifies C w adm hGT hBits hAllowed hCfg hCount hInput
      (List.getElem_mem _) (project raw) hLast hReply
    have hRoundCount := (prepare_counts C w hInput rfl).2
    have hTransfer : ready.map Prod.fst = List.ofFn (fun e : Fin (C.stmt.commitments.length * cfg.reps) =>
        let (j, i) := finProdFinEquiv.symm e
        (ok.first.transferG1 j i, ok.first.transferTom j i)) :=
      Option.some.inj (hLast.symm.trans ok.transferFirst)
    have hAddr : proofAddress C enc p.salt ok.first = candidate.key := by
      unfold proofAddress
      rw [ok.tom, ok.noncePoint, ← hTransfer, ok.onCurve, ok.linked, ok.link, ok.rounds]
      change enc.address (mkFrame C T0 p.salt p.K (ready.map Prod.fst) p.oc.1 p.link.C_W p.link.link.1
        ((LinkSMPrivacy.finalize (project raw) p.link).rounds.map Prod.fst)) = candidate.key
      rw [finalizeLink_firsts _ _ hRoundCount]
      rfl
    exact ⟨raw, ok, hAddr.symm ▸ hTrace, hAddr.symm ▸ hCache⟩

/-- The raw device-only cache is the specialization of the shared producer
that decodes the native device tuple itself. -/
theorem real_success_verifies (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (w : Witness C) (adm : Admitted C w) (cache : Cache C Address) (hGT : C.GT ≠ 0)
    (hBits : cfg.bx = C.stmt.limbBits) (hAllowed : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (hCfg : cfg.Valid) (hCount : C.stmt.commitments.length = 2 * ((256 + cfg.bx - 1) / cfg.bx))
    {out : Output G1 Tom Address cfg C.stmt.commitments.length} (ho : out ∈ support (real C hb enc w cache))
    {T : Tm C} {salt : DeviceSignatureSalt} {K : P256Point} {tr : TransferSelectionView G1 Tom} {body : BodyView Tom}
    {transfers : List TransferPayload} (hview : out.view = (T, some (salt, K, tr, body)))
    (hselected : tr.selected = some transfers) :
    ∃ (reply : Raw C) (ok : AcceptedView C T salt K tr transfers body (words C hb reply)),
      out.entered.getLast? = some (proofAddress C enc salt ok.first, reply) ∧
      out.cache (proofAddress C enc salt ok.first) = some reply :=
  realProjected_success_verifies C enc (words C hb) w adm cache hGT hBits hAllowed hCfg hCount ho hview hselected

/-- The local simulation cost for signatures and scalar multiplication. -/
noncomputable def localSimulationLoss (cap : Nat) : ℝ≥0∞ :=
  cap * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) + 128 * (2 / ((p256Order - 1 : Nat) : ℝ≥0∞))

private theorem projectedTape_simProjected_tv {Answer : Type} [SampleableType Answer]
    (C : Context G1 Tom cfg) (enc : Encoder G1 Tom Address) (project : Answer → Words C)
    (fallback : Words C) (w : Witness C) (adm : Admitted C w) (cache : Socket.Cache Address Answer) :
    letI : MeasurableSpace (Output G1 Tom Address cfg C.stmt.commitments.length Answer) := ⊤
    measureETVDist (projectedRootTapeRun C enc project w cache false) (simProjected C enc project fallback cache) ≤
      localSimulationLoss C.cap := by
  let : MeasurableSpace (Output G1 Tom Address cfg C.stmt.commitments.length Answer) := ⊤
  let : MeasurableSpace (SharedBitLocalPrivacy.View G1 Tom C.stmt.commitments.length) := ⊤
  let : MeasurableSpace (List Answer) := ⊤
  rw [Socket.measureETVDist_congr ((rootTape_eq_full C enc project w cache).trans
    (fullTape_programView C enc project fallback w cache)) EvalDistEq.rfl]
  unfold simProjected
  refine (measureETVDist_bind_bind_le_lintegral _ _ _ Measurable.of_discrete Measurable.of_discrete
    (fun _ => C.cap * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) + 128 * (2 / ((p256Order - 1 : Nat) : ℝ≥0∞)))
    (ae_of_all _ fun raw => ?_)).trans ?_
  · have hAdm : Admitted (withProjectedTape C project fallback raw) (witnessWithProjectedTape C w project fallback raw) :=
      ⟨adm.secretNonzero, adm.limbed, adm.bbsOpens, adm.coordinates, adm.bbsSpan, adm.tomSpan⟩
    exact (measureETVDist_map_le
      (SharedBitLocalPrivacy.real (withProjectedTape C project fallback raw) (witnessWithProjectedTape C w project fallback raw))
      (SharedBitLocalPrivacy.sim (withProjectedTape C project fallback raw)) (programProjectedView C enc cache raw) Measurable.of_discrete).trans
      (SharedBitLocalPrivacy.real_sim_tv _ _ hAdm)
  · rw [lintegral_const]
    exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)

/-- When all addresses the device can form are fresh at entry, the complete
final device view, entered lookup pairs, and cache are close to simulation. -/
theorem realProjected_simProjected_tv_of_fresh {Answer : Type} [SampleableType Answer]
    (C : Context G1 Tom cfg) (enc : Encoder G1 Tom Address) (project : Answer → Words C)
    (fallback : Words C) (w : Witness C) (adm : Admitted C w) (hHT : C.HT ≠ 0)
    (hEntries : 0 < C.stmt.commitments.length * cfg.reps) (cache : Socket.Cache Address Answer)
    (hFresh : ∀ f, cache (enc.address f) = none) :
    letI : MeasurableSpace (Output G1 Tom Address cfg C.stmt.commitments.length Answer) := ⊤
    measureETVDist (realProjected C enc project w cache) (simProjected C enc project fallback cache) ≤
      candidateCollisionLoss C.sets + localSimulationLoss C.cap := by
  let : MeasurableSpace (Output G1 Tom Address cfg C.stmt.commitments.length Answer) := ⊤
  have hHit : Pr{let p ← SharedBitLocalPrivacy.prepare C w}[priorHit cache (projectedCandidates C enc project p)]
      ≤ 0 := by
    have noHit (p : Input C) : ¬ priorHit cache (projectedCandidates C enc project p) := by
      rcases p with ⟨T, _ | p⟩
      · simp [priorHit, projectedCandidates]
      · rintro ⟨c, hc, hp⟩
        obtain ⟨ready, _, rfl⟩ := List.mem_map.mp hc
        rw [show (candidateWith C enc project T p ready).key = enc.address _ from rfl, hFresh] at hp
        simp at hp
    rw [prEvent_congr _ _ (fun _ => False) (fun p => iff_false_intro (noHit p))]
    simp
  refine (measureETVDist_triangle _ (projectedRootTapeRun C enc project w cache false) _).trans ?_
  simpa only [zero_add] using add_le_add (realProjected_programmedTape_tv C enc project w hHT hEntries cache 0 hHit)
    (projectedTape_simProjected_tv C enc project fallback w adm cache)

/-- A prior list need only cover occupied keys that can be device
addresses. The extra charge is for one previously known signing point
across all candidates, regardless of the other occupied cache keys. -/
theorem realProjected_simProjected_tv_of_prior {Answer : Type} [SampleableType Answer]
    (C : Context G1 Tom cfg) (enc : Encoder G1 Tom Address) (project : Answer → Words C)
    (fallback : Words C) (w : Witness C) (adm : Admitted C w) (hHT : C.HT ≠ 0)
    (hEntries : 0 < C.stmt.commitments.length * cfg.reps) (cache : Socket.Cache Address Answer)
    (prior : List Address) (cover : ∀ f, (cache (enc.address f)).isSome → enc.address f ∈ prior) :
    letI : MeasurableSpace (Output G1 Tom Address cfg C.stmt.commitments.length Answer) := ⊤
    measureETVDist (realProjected C enc project w cache) (simProjected C enc project fallback cache) ≤
      rootLoss C prior.length + localSimulationLoss C.cap := by
  let : MeasurableSpace (Output G1 Tom Address cfg C.stmt.commitments.length Answer) := ⊤
  have hit : Pr{let p ← SharedBitLocalPrivacy.prepare C w}[priorHit cache (projectedCandidates C enc project p)] ≤
      prior.length / ((p256Order - 5 : Nat) : ℝ≥0∞) + C.cap * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) := by
    let known := prior.filterMap enc.point
    refine (prEvent_mono _ _ (fun p => deviceSignaturePointIn known (preparedSignature p)) ?_).trans ?_
    · rintro ⟨T, _ | p⟩ h
      · simp [projectedCandidates, priorHit] at h
      · obtain ⟨a, ha, hc⟩ := h
        obtain ⟨ready, _, rfl⟩ := List.mem_map.mp ha
        exact List.mem_filterMap.mpr
          ⟨(candidateWith C enc project T p ready).key, cover _ hc, enc.pointReads _⟩
    · refine (prepare_signature_known_le C w adm.secretNonzero known).trans (add_le_add ?_ le_rfl)
      exact ENNReal.div_le_div_right (by exact_mod_cast List.length_filterMap_le enc.point prior) _
  exact (measureETVDist_triangle _ (projectedRootTapeRun C enc project w cache false) _).trans
    (add_le_add (realProjected_programmedTape_tv C enc project w hHT hEntries cache _ hit)
      (projectedTape_simProjected_tv C enc project fallback w adm cache))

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
  exact (measureETVDist_triangle _ (rootTapeRun C hb enc w cache false) _).trans
    (add_le_add (real_programmedTape_tv C hb enc w adm.secretNonzero hHT hEntries cache prior hprior)
      (projectedTape_simProjected_tv C enc (words C hb) (words C hb default) w adm cache))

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

/-- The native entry with the actual first-success signature law. Candidate
selection, proof readback, the raw lookup trace, and the final cache use
exactly the original continuation. -/
noncomputable def realEventualThen {Observed : Type} [MeasurableSpace Observed]
    (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (w : Witness C) (cache : Cache C Address)
    (observe : Output G1 Tom Address cfg C.stmt.commitments.length → ProbComp Observed) : Measure Observed :=
  prepareEventualThen C w fun p =>
    (render C p <$> RootProgramming.lazy (candidates C hb enc p) cache) >>= observe

/-- The only extra loss for replacing the cap in the native entry is the
cutoff tail. The observer retains all original cache and failure effects. -/
theorem realEventualThen_tv {Observed : Type} [MeasurableSpace Observed]
    (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (w : Witness C) (cache : Cache C Address)
    (observe : Output G1 Tom Address cfg C.stmt.commitments.length → ProbComp Observed)
    (tail : ℝ≥0∞) (retry : RetryBound C w tail) :
    (𝒟[real C hb enc w cache >>= observe]).statEDist (realEventualThen C hb enc w cache observe) ≤ tail := by
  simpa only [real, bind_assoc, realEventualThen] using
    prepareEventualThen_tv C w (fun p =>
      (render C p <$> RootProgramming.lazy (candidates C hb enc p) cache) >>= observe) tail retry

/-- Almost-sure signature success yields a complete native observed law. -/
theorem realEventualThen_univ {Observed : Type} [MeasurableSpace Observed]
    (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (w : Witness C) (cache : Cache C Address)
    (observe : Output G1 Tom Address cfg C.stmt.commitments.length → ProbComp Observed)
    (tail : ℝ≥0∞) (retry : RetryBound C w tail) :
    realEventualThen C hb enc w cache observe Set.univ = 1 :=
  prepareEventualThen_univ C w _ retry.positive

/-- The existing native simulator also covers the uncapped real device,
with the conditional cutoff tail added to the observed privacy bound. -/
theorem realEventual_sim_observer_tv {Observed : Type} [MeasurableSpace Observed]
    (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (w : Witness C) (adm : Admitted C w) (hHT : C.HT ≠ 0) (hEntries : 0 < C.stmt.commitments.length * cfg.reps)
    (cache : Cache C Address) (prior : List Address) (hprior : ∀ a, (cache a).isSome → a ∈ prior)
    (observe : Output G1 Tom Address cfg C.stmt.commitments.length → ProbComp Observed)
    (tail : ℝ≥0∞) (retry : RetryBound C w tail) :
    (realEventualThen C hb enc w cache observe).statEDist (𝒟[sim C hb enc cache >>= observe]) ≤
      tail + (rootLoss C prior.length + (C.cap * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) +
        128 * (2 / ((p256Order - 1 : Nat) : ℝ≥0∞)))) := by
  have h := realEventualThen_tv C hb enc w cache observe tail retry
  rw [Measure.statEDist_comm] at h
  exact (Measure.statEDist_triangle _ (𝒟[real C hb enc w cache >>= observe]) _).trans
    (add_le_add h (real_sim_observer_tv C hb enc w adm hHT hEntries cache prior hprior observe))

section Separate

open Socket.Derived

private abbrev Index (C : Context G1 Tom cfg) := DeviceDerivationAddress C.stmt.commitments.length cfg.reps
private abbrev Two (C : Context G1 Tom cfg) (Address : Type) := Socket.TwoSpec Address BindingDigest (Index C) FieldWord
private abbrev Shadow (C : Context G1 Tom cfg) :=
  Socket.Cache BindingDigest (Index C → FieldWord) × Socket.Cache (BindingDigest × Index C) FieldWord
private abbrev Trace (C : Context G1 Tom cfg) (Address : Type) := List Address × Option (Chosen C)

/-- The device's public phase output before one exposes any oracle implementation state. -/
abbrev PublicOutput (G1 Tom Address : Type) (limbs : Nat) := SharedBitLocalPrivacy.View G1 Tom limbs × List Address

/-- Forget native oracle internals while keeping the entered candidate addresses. -/
def Output.public {limbs : Nat} (o : Output G1 Tom Address cfg limbs) : PublicOutput G1 Tom Address limbs :=
  (o.view, o.entered.map Prod.fst)

private def transferIndices (C : Context G1 Tom cfg) : List (Index C) :=
  List.ofFn fun e : Fin (C.stmt.commitments.length * cfg.reps) => .inl (finProdFinEquiv.symm e)

private def bodyIndices (C : Context G1 Tom cfg) : List (Index C) :=
  [.inr (.inl ()), .inr (.inr (.inl ())), .inr (.inr (.inr (.inl ())))]

private def partialRow (C : Context G1 Tom cfg) (transfer body : List FieldWord) : Index C → FieldWord
  | .inl ji => transfer[(finProdFinEquiv ji).val]?.getD 0
  | .inr (.inl ()) => body[0]?.getD 0
  | .inr (.inr (.inl ())) => body[1]?.getD 0
  | .inr (.inr (.inr (.inl ()))) => body[2]?.getD 0
  | .inr (.inr (.inr (.inr _))) => 0

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] in
private theorem partialRow_transfer (C : Context G1 Tom cfg) (d : Index C → FieldWord)
    (body : List FieldWord) (ji : Fin C.stmt.commitments.length × Fin cfg.reps) :
    partialRow C ((transferIndices C).map d) body (.inl ji) = d (.inl ji) := by
  have hi : (finProdFinEquiv ji).val < ((transferIndices C).map d).length := by
    simpa only [List.length_map, transferIndices, List.length_ofFn] using (finProdFinEquiv ji).isLt
  change ((transferIndices C).map d)[(finProdFinEquiv ji).val]?.getD 0 = _
  rw [List.getElem?_eq_getElem hi]
  unfold transferIndices
  simp only [List.map_ofFn, List.getElem_ofFn]
  simp only [Option.getD_some, Function.comp_apply]
  change d (.inl (finProdFinEquiv.symm (finProdFinEquiv ji))) = _
  rw [Equiv.symm_apply_apply]

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] in
private theorem words_partialRow (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (raw : Raw C) :
    words C hb (raw.1, partialRow C ((transferIndices C).map raw.2) ((bodyIndices C).map raw.2)) = words C hb raw := by
  let reconstructed := partialRow C ((transferIndices C).map raw.2) ((bodyIndices C).map raw.2)
  have he : (words C hb (raw.1, reconstructed)).transfer = (words C hb raw).transfer := by
    funext j i
    change (splitRawWord cfg.bc hb (reconstructed (.inl (j, i)))).1 = _
    rw [show reconstructed (.inl (j, i)) = raw.2 (.inl (j, i)) from partialRow_transfer C _ _ _]
    rfl
  exact congrArg (fun transfer => { words C hb raw with transfer := transfer }) he

private def transferReplies (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (ready : ReadySet C)
    (raw : Raw C) : Option (List TransferPayload) :=
  let c := words C hb raw
  let vector (i : Fin (C.stmt.commitments.length * cfg.reps)) : Fin cfg.challengeBound :=
    c.transfer (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  (ready.map (finalizeTransferEntry vector)).mapM Prod.snd

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] [DecidableEq Address] in
private theorem candidateAt_response (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (T : Tm C) (p : Body C) (ready : ReadySet C) (raw : Raw C) :
    (candidateAt C hb enc T p ready).respond raw = (transferReplies C hb ready raw).map (words C hb raw, ·) := rfl

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] in
private theorem transferReplies_partialRow (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (ready : ReadySet C)
    (raw : Raw C) (body : List FieldWord) :
    transferReplies C hb ready (raw.1, partialRow C ((transferIndices C).map raw.2) body) =
      transferReplies C hb ready raw := by
  unfold transferReplies
  apply congrArg (fun vector : Fin (C.stmt.commitments.length * cfg.reps) → Fin cfg.challengeBound =>
    (ready.map (finalizeTransferEntry vector)).mapM Prod.snd)
  funext e
  change (splitRawWord cfg.bc hb (partialRow C _ _ _)).1 = _
  rw [partialRow_transfer]
  rfl

private def rootAsk (C : Context G1 Tom cfg) (a : Address) : OracleComp (Two C Address) BindingDigest :=
  (Two C Address).query (.inl (.inr a))

private def selectionPlan (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (T : Tm C) (p : Body C) :
    SeparateLookup.Plan Address BindingDigest (Index C) FieldWord (ReadySet C) (List TransferPayload) (Chosen C) where
  key ready := (candidateAt C hb enc T p ready).key
  selectionIndices := transferIndices C
  finishIndices := bodyIndices C
  select ready root transfer := transferReplies C hb ready (root, partialRow C transfer [])
  finish root transfer body responses := (words C hb (root, partialRow C transfer body), responses)

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] [DecidableEq Address] in
private theorem selectionPlan_candidate (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (T : Tm C) (p : Body C) (ready : ReadySet C) :
    (selectionPlan C hb enc T p).candidate ready = candidateAt C hb enc T p ready := by
  let source := candidateAt C hb enc T p ready
  have h : ((selectionPlan C hb enc T p).candidate ready).respond = source.respond := by
    funext raw
    change (transferReplies C hb ready (raw.1, partialRow C ((transferIndices C).map raw.2) [])).map
      (fun r => (words C hb (raw.1, partialRow C ((transferIndices C).map raw.2) ((bodyIndices C).map raw.2)), r)) = _
    rw [transferReplies_partialRow, words_partialRow, candidateAt_response]
  exact congrArg (RootProgramming.Candidate.mk source.key) h

private abbrev separateDrive (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (T : Tm C) (p : Body C) : List (ReadySet C) → OracleComp (Two C Address) (Trace C Address) :=
  SeparateLookup.drive (selectionPlan C hb enc T p)

private def readSeparate (C : Context G1 Tom cfg) (input : Input C) (tr : Trace C Address) :
    PublicOutput G1 Tom Address C.stmt.commitments.length :=
  (readView C input tr.1.length tr.2, tr.1)

/-- Honest evaluation with separate ideal binding-root and derivation oracles.
A rejected transfer set reads only its transfer words. The sole successful
set also reads the on-curve, link and SM words. A repeated transfer read for
the selected root is coalesced because the separate derivation oracle is lazy
and consistent. The unused profile PA words need no calls. -/
noncomputable def separateProve (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (w : Witness C) : OracleComp (Two C Address) (PublicOutput G1 Tom Address C.stmt.commitments.length) := do
  let input ← liftComp (SharedBitLocalPrivacy.prepare C w) (Two C Address)
  match input with
  | (T, none) => pure ((T, none), [])
  | (T, some p) => readSeparate C input <$> separateDrive C hb enc T p p.transfers

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] [DecidableEq Address] in
private theorem render_public_of_trace (C : Context G1 Tom cfg) (input : Input C)
    (r : RootProgramming.Result Address (Raw C) (Chosen C)) :
    readSeparate C input (r.entered.map Prod.fst, r.selected) = (render C input r).public := by
  simp only [readSeparate, render, Output.public, List.length_map]

private abbrev seenRows (C : Context G1 Tom cfg) (shadow : Shadow C) (entered : List (Address × Raw C)) : Shadow C :=
  SeparateLookup.seenRows shadow entered

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] in
private theorem separateDrive_comp (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (T : Tm C) (p : Body C) (transfers : List (ReadySet C)) (shadow : Shadow C) (cache : Cache C Address) :
    (simulateQ compImpl (separateDrive C hb enc T p transfers)).run (shadow, cache) =ᵈ
      (fun r => ((r.entered.map Prod.fst, r.selected), (seenRows C shadow r.entered, r.cache))) <$>
        RootProgramming.lazy (transfers.map (candidateAt C hb enc T p)) cache := by
  have hPlan : (selectionPlan C hb enc T p).candidate = candidateAt C hb enc T p :=
    funext (selectionPlan_candidate C hb enc T p)
  rw [← hPlan]
  let tableSample : SampleableType (Index C → FieldWord) := instSampleableTypePiFintype
  let rawSample : SampleableType (Raw C) := @instSampleableTypeProd _ _ inferInstance tableSample
  let result := fun r : RootProgramming.Result Address (Raw C) (Chosen C) =>
    ((r.entered.map Prod.fst, r.selected), (seenRows C shadow r.entered, r.cache))
  have he : (simulateQ compImpl (separateDrive C hb enc T p transfers)).run (shadow, cache) =
      result <$> @RootProgramming.lazy _ _ _ _ rawSample (transfers.map (selectionPlan C hb enc T p).candidate) cache :=
    SeparateLookup.drive_comp (selectionPlan C hb enc T p) transfers shadow cache
  rw [he]
  have hSame := RootProgramming.lazy_sampleable_irrel (Key := Address) (Answer := Raw C) (Proof := Chosen C)
    rawSample (@instSampleableTypeProd BindingDigest (Index C → FieldWord) inferInstance instSampleableTypeFunc)
    (transfers.map (selectionPlan C hb enc T p).candidate) cache
  exact hSame.map result

private def counted (C : Context G1 Tom cfg) (roots : Bool) (q : (Two C Address).Domain) : Prop :=
  match q with
  | .inl (.inl _) => False
  | .inl (.inr _) => roots = true
  | .inr _ => roots = false

private instance counted_decidable (C : Context G1 Tom cfg) (roots : Bool) :
    DecidablePred (counted (Address := Address) C roots) := fun q => by
  rcases q with (n | h) | r <;> unfold counted <;> infer_instance

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] [DecidableEq Address] in
private theorem separate_coins_bound {A : Type} (C : Context G1 Tom cfg) (roots : Bool) (p : ProbComp A) :
    IsQueryBoundP (liftComp p (Two C Address)) (counted C roots) 0 := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind n next ih =>
    simp only [liftComp_bind, liftComp_query]
    change IsQueryBoundP (liftM ((Two C Address).query (.inl (.inl n))) >>= _) _ 0
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl (by simp [counted]), fun u => by simpa using ih u⟩

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] [DecidableEq Address] in
private theorem derivs_bound (C : Context G1 Tom cfg) (roots : Bool) (r : BindingDigest) (js : List (Index C)) :
    IsQueryBoundP (derivs (H := Address) (SubI := FieldWord) r js) (counted C roots) (if roots then 0 else js.length) := by
  induction js with
  | nil => simp [derivs]
  | cons j js ih =>
    simp only [derivs, List.mapM_cons]
    have hq : IsQueryBoundP (liftM ((Two C Address).query (.inr (r, j))) : OracleComp (Two C Address) FieldWord)
        (counted C roots) (if roots then 0 else 1) := by
      apply (isQueryBoundP_query_iff _ _ _).mpr
      cases roots <;> simp [counted]
    refine (isQueryBoundP_bind hq fun _ _ =>
      isQueryBoundP_bind ih fun _ _ => isQueryBoundP_pure _ _ 0).mono ?_
    cases roots <;> simp [Nat.add_comm]

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] [DecidableEq Address] in
private theorem separateDrive_bound (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (T : Tm C) (p : Body C) (roots : Bool) (ready : List (ReadySet C)) :
    IsQueryBoundP (separateDrive C hb enc T p ready) (counted C roots)
      (if roots then ready.length else ready.length * (C.stmt.commitments.length * cfg.reps) + 3) := by
  let n := C.stmt.commitments.length * cfg.reps
  induction ready with
  | nil => simp [separateDrive, SeparateLookup.drive]
  | cons first tail ih =>
    simp only [separateDrive, SeparateLookup.drive, selectionPlan]
    have hRoot : IsQueryBoundP (rootAsk C (candidateAt C hb enc T p first).key)
        (counted C roots) (if roots then 1 else 0) := by
      apply (isQueryBoundP_query_iff _ _ _).mpr
      cases roots <;> simp [counted]
    have hTransfer (r : BindingDigest) : IsQueryBoundP (derivs (H := Address) (SubI := FieldWord) r (transferIndices C))
        (counted C roots) (if roots then 0 else n) := by
      simpa only [transferIndices, List.length_ofFn] using derivs_bound (Address := Address) C roots r (transferIndices C)
    have hBody (r : BindingDigest) : IsQueryBoundP (derivs (H := Address) (SubI := FieldWord) r (bodyIndices C))
        (counted C roots) (if roots then 0 else 3) := derivs_bound C roots r (bodyIndices C)
    refine (isQueryBoundP_bind hRoot (m := (if roots then 0 else n) +
      (if roots then tail.length else tail.length * n + 3)) fun r _ => ?_).mono ?_
    · refine isQueryBoundP_bind (hTransfer r) fun transfer _ => ?_
      cases transferReplies C hb first (r, partialRow C transfer []) with
      | none => exact isQueryBoundP_bind ih fun _ _ => isQueryBoundP_pure _ _ 0
      | some responses =>
        refine (isQueryBoundP_bind (hBody r) fun _ _ => isQueryBoundP_pure _ _ 0).mono ?_
        cases roots <;> simp
    · cases roots <;> simp only [Bool.false_eq_true, ite_false, ite_true, zero_add, List.length_cons]
      · dsimp only [n]
        rw [Nat.add_mul, Nat.one_mul]
        omega
      · omega

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] [DecidableEq Address] in
private theorem separate_coins_support {A : Type} (C : Context G1 Tom cfg) (p : ProbComp A) :
    support (liftComp p (Two C Address)) = support p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind n next ih =>
    rw [liftComp_bind]
    change support ((liftM ((Two C Address).query (.inl (.inl n))) : OracleComp (Two C Address) _) >>= fun a =>
      liftComp (next a) (Two C Address)) = support _
    ext out
    simp only [mem_support_bind_iff, support_query, Set.mem_univ, true_and, ih]
    rfl

omit [DecidableEq Address] in
private theorem separateProve_bound (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (w : Witness C) (roots : Bool) :
    IsQueryBoundP (separateProve C hb enc w) (counted C roots)
      (if roots then C.sets else C.sets * (C.stmt.commitments.length * cfg.reps) + 3) := by
  unfold separateProve
  rw [← Nat.zero_add (if roots then C.sets else C.sets * (C.stmt.commitments.length * cfg.reps) + 3)]
  refine isQueryBoundP_bind (separate_coins_bound (Address := Address) C roots (SharedBitLocalPrivacy.prepare C w))
    fun input hi => ?_
  rcases input with ⟨T, _ | p⟩
  · simp
  · have he := separate_coins_support (Address := Address) C (SharedBitLocalPrivacy.prepare C w)
    have hp : (T, some p) ∈ support (SharedBitLocalPrivacy.prepare C w) := he ▸ hi
    have hlen := (prepare_counts C w hp rfl).1
    have hb' := separateDrive_bound C hb enc T p roots p.transfers
    rw [hlen] at hb'
    exact (isQueryBoundP_map_iff _ _ _).mpr hb'

omit [DecidableEq Address] in
/-- At most one binding-root call for each of the prepared transfer sets. -/
theorem separateProve_root_bound (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (w : Witness C) : IsQueryBoundP (separateProve C hb enc w) (· matches .inl (.inr _)) C.sets := by
  refine (isQueryBoundP_congr_pred (p' := counted C true) ?_).2 (separateProve_bound C hb enc w true)
  rintro ((n | h) | r) <;> simp [counted]

omit [DecidableEq Address] in
/-- Only the selected set reads the three body derivations. The transfer
words of the selected set are already available from its selection step. -/
theorem separateProve_deriv_bound (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (w : Witness C) : IsQueryBoundP (separateProve C hb enc w) (· matches .inr _)
      (C.sets * (C.stmt.commitments.length * cfg.reps) + 3) := by
  refine (isQueryBoundP_congr_pred (p' := counted C false) ?_).2 (separateProve_bound C hb enc w false)
  rintro ((n | h) | r) <;> simp [counted]

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] in
private theorem separate_coins_comp {A : Type} (C : Context G1 Tom cfg) (p : ProbComp A)
    (shadow : Shadow C) (cache : Cache C Address) :
    (simulateQ compImpl (liftComp p (Two C Address))).run (shadow, cache) =
      (fun a => (a, (shadow, cache))) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind n next ih =>
    rw [liftComp_bind]
    change (simulateQ compImpl ((liftM ((Two C Address).query (.inl (.inl n))) : OracleComp (Two C Address) _) >>= fun a =>
      liftComp (next a) (Two C Address))).run (shadow, cache) = _
    have hq : (compImpl (H := Address) (Root := BindingDigest) (I := Index C) (SubI := FieldWord) (.inl (.inl n))).run
        (shadow, cache) = (fun coin => (coin, (shadow, cache))) <$> (liftM (unifSpec.query n) : ProbComp _) := by
      simp only [compImpl, StateT.run_mk, translateImpl_run_coin, bind_pure_comp]
      simp only [simulateQ_map, StateT.run_map, simulateQ_spec_query, Socket.roImpl, StateT.run_lift, Functor.map_map]
      simp only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      rfl
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, hq, bind_map_left, map_bind]
    exact bind_congr fun a => ih a

private theorem separateProve_comp (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (w : Witness C) (shadow : Shadow C) (cache : Cache C Address) :
    (simulateQ compImpl (separateProve C hb enc w)).run (shadow, cache) =ᵈ
      (fun o => (o.public, (seenRows C shadow o.entered, o.cache))) <$> real C hb enc w cache := by
  unfold separateProve real
  simp only [simulateQ_bind, StateT.run_bind, separate_coins_comp, bind_map_left, map_bind]
  refine EvalDistEq.rfl.bind fun input => ?_
  rcases input with ⟨T, _ | p⟩
  · simp [candidates, RootProgramming.lazy, render, readView, Output.public, seenRows, SeparateLookup.seenRows]
  · simp only [simulateQ_map, StateT.run_map, Functor.map_map, candidates]
    let tag (z : Trace C Address × (Shadow C × Cache C Address)) := (readSeparate C (T, some p) z.1, z.2)
    have he := (separateDrive_comp C hb enc T p p.transfers shadow cache).map tag
    rw [Functor.map_map] at he
    have hRender (r : RootProgramming.Result Address (Raw C) (Chosen C)) :
        tag ((r.entered.map Prod.fst, r.selected), (seenRows C shadow r.entered, r.cache)) =
          ((render C (T, some p) r).public, (seenRows C shadow r.entered, r.cache)) :=
      congrArg (fun v => (v, seenRows C shadow r.entered, r.cache)) (render_public_of_trace C (T, some p) r)
    change (tag <$> (simulateQ compImpl (separateDrive C hb enc T p p.transfers)).run (shadow, cache)) =ᵈ
      ((fun r => ((render C (T, some p) r).public, seenRows C shadow r.entered, r.cache)) <$>
        RootProgramming.lazy (p.transfers.map (candidateAt C hb enc T p)) cache)
    simpa only [Function.comp_def, hRender] using he

private abbrev TwoCache (C : Context G1 Tom cfg) (Address : Type) :=
  Socket.Cache Address BindingDigest × Socket.Cache (BindingDigest × Index C) FieldWord

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] in
private theorem separate_coins_two {A : Type} (C : Context G1 Tom cfg) (p : ProbComp A)
    (cache : TwoCache C Address) :
    (simulateQ Socket.twoImpl (liftComp p (Two C Address))).run cache =
      (fun a => (a, cache)) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp
  | query_bind n next ih =>
    rw [liftComp_bind]
    change (simulateQ Socket.twoImpl ((liftM ((Two C Address).query (.inl (.inl n))) : OracleComp (Two C Address) _) >>= fun a =>
      liftComp (next a) (Two C Address))).run cache = _
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, twoImpl_run_coin, bind_assoc, pure_bind, map_bind]
    simp only [ih, map_eq_bind_pure_comp]

omit [Module BLSScalar G1] [Module TomScalar Tom] in
private theorem separateDrive_selected_of_total (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384)
    (enc : Encoder G1 Tom Address) (T : Tm C) (p : Body C) (sets : List (ReadySet C))
    (cache : TwoCache C Address) (h : ∃ ready ∈ sets, transferSetTotal ready)
    {z : Trace C Address × TwoCache C Address}
    (hz : z ∈ support ((simulateQ Socket.twoImpl (separateDrive C hb enc T p sets)).run cache)) :
    z.1.2.isSome := by
  induction sets generalizing cache z with
  | nil => simp at h
  | cons ready rest ih =>
    simp only [SeparateLookup.drive, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨⟨root, _⟩, _, ⟨chosen, _⟩, _, hz⟩ := hz
    generalize hSelect : (selectionPlan C hb enc T p).select ready root chosen = selection at hz
    cases selection with
    | none =>
      have ht : ∃ ready ∈ rest, transferSetTotal ready := by
        obtain ⟨a, ha, hTotal⟩ := h
        rcases List.mem_cons.mp ha with he | ha
        · subst a
          have hs : ((selectionPlan C hb enc T p).select ready root chosen).isSome :=
            transferSetTotal_replies hTotal _
          simp [hSelect] at hs
        · exact ⟨a, ha, hTotal⟩
      simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure, StateT.run_pure,
        support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨⟨⟨keys, selected⟩, endCache⟩, ho, rfl⟩ := hz
      exact ih _ ht (z := ((keys, selected), endCache)) ho
    | some result =>
      simp only [simulateQ_bind, StateT.run_bind, mem_support_bind_iff, simulateQ_pure, StateT.run_pure,
        support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨⟨words, _⟩, _, rfl⟩ := hz
      rfl

/-- The actual separate-oracle device prover has the same abort bound in
every reached pair of lazy-oracle caches. It uses only the range of the typed
transfer challenges, so prior or repeated queries incur no freshness loss. -/
theorem separateProve_abort_le (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (w : Witness C) (cache : TwoCache C Address) (hm : ∀ j, w.m j < 2 ^ cfg.bx) (signerTail : ℝ≥0∞)
    (hRetry : ∀ rho : Fin C.stmt.commitments.length → TomScalar,
      retryFailure C w (tomValues C w rho) ^ C.cap ≤ signerTail) :
    Pr{let z ← (simulateQ Socket.twoImpl (separateProve C hb enc w)).run cache}[aborts z.1.1] ≤
      signerTail + (((C.stmt.commitments.length * cfg.reps : Nat) : ℝ≥0∞) * transferMaskLoss cfg) ^ C.sets := by
  unfold separateProve
  rw [simulateQ_bind, StateT.run_bind, separate_coins_two, bind_map_left]
  refine (prEvent_bind_le_prEvent_of_support _ _ noGuaranteedReply _ ?_).trans
    (prepare_noGuaranteedReply_le C w hm signerTail hRetry)
  rintro ⟨T, _ | p⟩ _ hguaranteed
  · exact (hguaranteed trivial).elim
  · have hs : ∃ ready ∈ p.transfers, transferSetTotal ready := by
      classical
      simpa only [noGuaranteedReply, not_forall, not_imp, not_not, exists_prop] using hguaranteed
    simp only [simulateQ_map, StateT.run_map, prEvent_map]
    refine prEvent_eq_zero_of_forall_mem_support _ _ fun out hout => ?_
    have he := separateDrive_selected_of_total C hb enc T p p.transfers cache hs hout
    simpa [aborts, readSeparate, readView, Option.isSome_iff_ne_none] using he

/-- The actual observation game runs a continuation with the same two lazy
oracles used by the honest device entry. -/
noncomputable def separateRealWith {Observed : Type}
    (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address) (w : Witness C)
    (observe : PublicOutput G1 Tom Address C.stmt.commitments.length → OracleComp (Two C Address) Observed) :
    ProbComp Observed :=
  Prod.fst <$> (simulateQ Socket.twoImpl (separateProve C hb enc w >>= observe)).run
    (fun _ => none, fun _ => none)

private noncomputable def observingTuple {Observed : Type} (C : Context G1 Tom cfg)
    (observe : PublicOutput G1 Tom Address C.stmt.commitments.length → OracleComp (Two C Address) Observed)
    (out : Output G1 Tom Address cfg C.stmt.commitments.length) : ProbComp Observed :=
  Prod.fst <$> (simulateQ compImpl (observe out.public)).run
    (seenRows C (fun _ => none, fun _ => none) out.entered, out.cache)

/-- The separate-oracle simulator supplies the public-only programmed
presentation and then lets the observer query the coupled lazy tables. -/
noncomputable def separateSimWith {Observed : Type}
    (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (observe : PublicOutput G1 Tom Address C.stmt.commitments.length → OracleComp (Two C Address) Observed) :
    ProbComp Observed :=
  sim C hb enc (fun _ => none) >>= observingTuple C observe

omit [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] in
/-- The state after an adaptively queried prelude has at most its root-query
budget in native tuple addresses, even if the prelude also queried derivations. -/
private theorem separatePrefix_cacheSize {Setup : Type} (C : Context G1 Tom cfg)
    (before : OracleComp (Two C Address) Setup) (q : Nat)
    (hq : IsQueryBoundP before (· matches .inl (.inr _)) q) :
    ∀ z ∈ support ((simulateQ compImpl before).run (((fun _ => none), (fun _ => none)), (fun _ => none))),
      Socket.CacheSize z.2.2 q := by
  intro z hz
  let : SampleableType (BindingDigest × (Index C → FieldWord)) :=
    @instSampleableTypeProd _ _ inferInstance instSampleableTypePiFintype
  have he := simulateQ_StateT_StateT_compose Socket.translateImpl Socket.roImpl compImpl
    (fun t s c => compImpl_bridge t s c) before ((fun _ => none), (fun _ => none)) (fun _ => none)
  have he' : (simulateQ Socket.roImpl (Socket.translate before)).run (fun _ => none) =
      (fun z => (z.1, z.2.2)) <$> (simulateQ compImpl before).run (((fun _ => none), (fun _ => none)), (fun _ => none)) := by
    unfold Socket.translate
    rw [simulateQ_map, StateT.run_map, he, Functor.map_map]
  have hz' : (z.1, z.2.2) ∈ support ((simulateQ Socket.roImpl (Socket.translate before)).run (fun _ => none)) := by
    rw [he', support_map]
    exact ⟨z, hz, rfl⟩
  have hq' := DeviceBinding.derivedTranslate_queryBound before q (by
    convert hq using 1
    funext pt
    rcases pt with (n | a) | i <;> rfl)
  have hm : IsQueryBoundP (Socket.translate before) (· matches .inr _) q := by
    convert hq' using 1
    funext pt
    cases pt <;> rfl
  have hEmpty : Socket.CacheSize (fun _ : Address => (none : Option (Raw C))) 0 := ⟨[], by simp, by simp⟩
  simpa only [zero_add] using Socket.roImpl_size (Socket.translate before) q 0 _ hm hEmpty _ hz'

/-- The observer can choose its public continuation by querying both ideal
oracles before running the honest presentation. -/
noncomputable def separateRealWithPrequeries {Setup Observed : Type}
    (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address) (w : Witness C)
    (before : OracleComp (Two C Address) Setup)
    (observe : Setup → PublicOutput G1 Tom Address C.stmt.commitments.length → OracleComp (Two C Address) Observed) :
    ProbComp Observed :=
  Prod.fst <$> (simulateQ Socket.twoImpl (before >>= fun a => separateProve C hb enc w >>= observe a)).run
    (fun _ => none, fun _ => none)

private noncomputable def observeFrom {Observed : Type} (C : Context G1 Tom cfg) (shadow : Shadow C)
    (observe : PublicOutput G1 Tom Address C.stmt.commitments.length → OracleComp (Two C Address) Observed)
    (out : Output G1 Tom Address cfg C.stmt.commitments.length) : ProbComp Observed :=
  Prod.fst <$> (simulateQ compImpl (observe out.public)).run (seenRows C shadow out.entered, out.cache)

/-- The public-data simulator programs only the addresses entered after the
prelude and carries its prior state into the observer. -/
noncomputable def separateSimWithPrequeries {Setup Observed : Type}
    (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (before : OracleComp (Two C Address) Setup)
    (observe : Setup → PublicOutput G1 Tom Address C.stmt.commitments.length → OracleComp (Two C Address) Observed) :
    ProbComp Observed := do
  let (a, shadow, cache) ← (simulateQ compImpl before).run (((fun _ => none), (fun _ => none)), (fun _ => none))
  sim C hb enc cache >>= observeFrom C shadow (observe a)

/-- The separate ideal-oracle comparison includes adaptive calls both before
and after one device entry, with a fixed public message digest function. -/
theorem separate_prequeries_real_sim_tv {Setup Observed : Type}
    [MeasurableSpace Observed] [DiscreteMeasurableSpace Observed]
    (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (w : Witness C) (adm : Admitted C w) (hHT : C.HT ≠ 0) (hEntries : 0 < C.stmt.commitments.length * cfg.reps)
    (before : OracleComp (Two C Address) Setup) (qHP qGP : Nat)
    (hPrefixRoot : IsQueryBoundP before (· matches .inl (.inr _)) qHP)
    (hPrefixDeriv : IsQueryBoundP before (· matches .inr _) qGP)
    (observe : Setup → PublicOutput G1 Tom Address C.stmt.commitments.length → OracleComp (Two C Address) Observed)
    (qH qG : Nat) (hRoot : ∀ a o, IsQueryBoundP (observe a o) (· matches .inl (.inr _)) qH)
    (hDeriv : ∀ a o, IsQueryBoundP (observe a o) (· matches .inr _) qG) :
    let roots := qHP + (C.sets + qH)
    let derivations := qGP + (C.sets * (C.stmt.commitments.length * cfg.reps) + 3 + qG)
    measureETVDist (separateRealWithPrequeries C hb enc w before observe)
      (separateSimWithPrequeries C hb enc before observe) ≤
      ((roots * (roots + derivations) : Nat) : ℝ≥0∞) / Fintype.card BindingDigest +
        (rootLoss C qHP + (C.cap * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) +
          128 * (2 / ((p256Order - 1 : Nat) : ℝ≥0∞)))) := by
  let P := before >>= fun a => separateProve C hb enc w >>= observe a
  let keys := fun _ : Observed => ([] : List Address)
  let roots := qHP + (C.sets + qH)
  let derivations := qGP + (C.sets * (C.stmt.commitments.length * cfg.reps) + 3 + qG)
  have hr : IsQueryBoundP P (· matches .inl (.inr _)) roots := isQueryBoundP_bind hPrefixRoot fun a _ =>
    isQueryBoundP_bind (separateProve_root_bound C hb enc w) fun o _ => hRoot a o
  have hd : IsQueryBoundP P (· matches .inr _) derivations := isQueryBoundP_bind hPrefixDeriv fun a _ =>
    isQueryBoundP_bind (separateProve_deriv_bound C hb enc w) fun o _ => hDeriv a o
  have h := Socket.derivedBridge (H := Address) (Root := BindingDigest) (I := Index C) (SubI := FieldWord)
    keys P roots derivations 0 (by
      convert hr using 1
      funext t
      rcases t with (n | a) | i <;> rfl) (by
      convert hd using 1
      funext t
      rcases t with (n | a) | i <;> rfl) (by intro o; simp [keys])
  let : MeasurableSpace (Observed × List (Raw C)) := ⊤
  have hProjected := (measureETVDist_map_le _ _ Prod.fst Measurable.of_discrete).trans h
  have hReal : Prod.fst <$> Socket.twoExp keys P = separateRealWithPrequeries C hb enc w before observe := by
    rw [twoExp_eq]
    unfold separateRealWithPrequeries withVer
    simp only [P, keys, List.mapM_nil, map_bind, simulateQ_bind, StateT.run_bind,
      map_pure, bind_pure_comp, simulateQ_map, StateT.run_map, Functor.map_map]
  let pre := (simulateQ compImpl before).run (((fun _ => none), (fun _ => none)), (fun _ => none))
  let native : ProbComp Observed := pre >>= fun z => real C hb enc w z.2.2 >>= observeFrom C z.2.1 (observe z.1)
  have hTuple : (Prod.fst <$> Socket.tupleExp keys P) =ᵈ native := by
    rw [tupleExp_eq]
    unfold withVer native pre observeFrom
    simp only [P, keys, List.mapM_nil, simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure,
      pure_bind, bind_assoc, map_eq_bind_pure_comp, Function.comp_apply]
    refine EvalDistEq.rfl.bind fun z => ?_
    let score (y : PublicOutput G1 Tom Address C.stmt.commitments.length × (Shadow C × Cache C Address)) :
        ProbComp Observed := (simulateQ compImpl (observe z.1 y.1)).run y.2 >>= fun x => pure x.1
    have he := (separateProve_comp C hb enc w z.2.1 z.2.2).bind_left score
    rw [bind_map_left] at he
    exact he
  rw [hReal, Socket.measureETVDist_congr EvalDistEq.rfl hTuple] at hProjected
  refine (measureETVDist_triangle _ native _).trans (add_le_add ?_ ?_)
  · simpa only [roots, derivations, Nat.cast_mul, Nat.cast_add, Nat.cast_zero, add_zero] using hProjected
  · let : MeasurableSpace (Setup × (Shadow C × Cache C Address)) := ⊤
    let delta := rootLoss C qHP + (C.cap * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) +
      128 * (2 / ((p256Order - 1 : Nat) : ℝ≥0∞)))
    unfold separateSimWithPrequeries native
    refine (measureETVDist_bind_bind_le_lintegral pre _ _ Measurable.of_discrete Measurable.of_discrete
      (fun _ => delta) (ae_evalDist_of_forall_mem_support _ fun z hz => ?_)).trans ?_
    · obtain ⟨prior, hq, hprior⟩ := separatePrefix_cacheSize C before qHP hPrefixRoot z hz
      have hLoss : rootLoss C prior.length ≤ rootLoss C qHP := by
        unfold rootLoss
        exact add_le_add (add_le_add (ENNReal.div_le_div_right (by exact_mod_cast hq) _) le_rfl) le_rfl
      exact (real_sim_observer_tv C hb enc w adm hHT hEntries z.2.2 prior hprior (observeFrom C z.2.1 (observe z.1))).trans
        (add_le_add hLoss le_rfl)
    · rw [lintegral_const]
      exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)


/-- Privacy for the bounded honest device entry against a subsequent
observer with adaptive ideal logical binding-root and derivation queries.
The extra bridge loss counts exactly these two oracle interfaces. -/
theorem separate_real_sim_tv {Observed : Type} [MeasurableSpace Observed] [DiscreteMeasurableSpace Observed]
    (C : Context G1 Tom cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Address)
    (w : Witness C) (adm : Admitted C w) (hHT : C.HT ≠ 0) (hEntries : 0 < C.stmt.commitments.length * cfg.reps)
    (observe : PublicOutput G1 Tom Address C.stmt.commitments.length → OracleComp (Two C Address) Observed)
    (qH qG : Nat) (hRoot : ∀ o, IsQueryBoundP (observe o) (· matches .inl (.inr _)) qH)
    (hDeriv : ∀ o, IsQueryBoundP (observe o) (· matches .inr _) qG) :
    let roots := C.sets + qH
    let derivations := C.sets * (C.stmt.commitments.length * cfg.reps) + 3 + qG
    measureETVDist (separateRealWith C hb enc w observe) (separateSimWith C hb enc observe) ≤
      ((roots * (roots + derivations) : Nat) : ℝ≥0∞) / Fintype.card BindingDigest +
        (rootLoss C 0 + (C.cap * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) +
          128 * (2 / ((p256Order - 1 : Nat) : ℝ≥0∞)))) := by
  have h := separate_prequeries_real_sim_tv C hb enc w adm hHT hEntries (pure ()) 0 0
    (isQueryBoundP_pure _ _ 0) (isQueryBoundP_pure _ _ 0) (fun _ => observe) qH qG (fun _ => hRoot) (fun _ => hDeriv)
  have hObs : observeFrom C (fun _ => none, fun _ => none) observe = observingTuple C observe := rfl
  simpa only [zero_add, separateRealWithPrequeries, separateSimWithPrequeries, separateRealWith, separateSimWith,
    pure_bind, simulateQ_pure, StateT.run_pure, hObs] using h

end Separate

end DeviceBinding.SharedBitFSPrivacy
