-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedBitWirePrivacy

/-! # Public view of the existing private FS candidate and rendering definitions
The equations below must remain definitionally equal to the original
program. No transcript or cache is supplied as a successful input. -/

namespace DeviceBinding.NativeRootClient
open Socket OracleComp OracleSpec SharedBitLocalPrivacy SharedBitFSPrivacy
set_option exponentiation.threshold 1024

variable {G1 Tom Address : Type} {cfg : TransferConfig} [AddCommGroup G1] [Module BLSScalar G1]
  [AddCommGroup Tom] [Module TomScalar Tom] [DecidableEq Address]

abbrev Words (C : Context G1 Tom cfg) := ChallengeWords .sharedBit C.stmt.commitments.length cfg.reps cfg.bc
abbrev Tm (C : Context G1 Tom cfg) := Fin C.stmt.commitments.length → Tom
abbrev Input (C : Context G1 Tom cfg) := PreparedInput G1 Tom cfg C.stmt.commitments.length
abbrev Body (C : Context G1 Tom cfg) := Prepared G1 Tom cfg C.stmt.commitments.length
abbrev Chosen (C : Context G1 Tom cfg) := Words C × List TransferPayload

def mkFrame (C : Context G1 Tom cfg) (T : Tm C) (salt : DeviceSignatureSalt) (K : P256Point)
    (first : List (G1 × Tom)) (oc : OnCurve.First Tom) (linked : Tom × Tom) (link : PAAnnouncement Tom)
    (rounds : List (SMFirst Tom)) : Frame G1 Tom :=
  ⟨C.message T salt, K, first, oc, linked, link, rounds⟩
abbrev ReadySet (C : Context G1 Tom cfg) :=
  List (TransferPrepared G1 Tom (Fin (C.stmt.commitments.length * cfg.reps) → Fin cfg.challengeBound))

def candidateWith {Answer : Type} (C : Context G1 Tom cfg) (enc : Encoder G1 Tom Address)
    (project : Answer → Words C) (T : Tm C) (p : Body C) (ready : ReadySet C) :
    RootProgramming.Candidate Address Answer (Chosen C) :=
  let key := enc.address (mkFrame C T p.salt p.K (ready.map Prod.fst) p.oc.1 p.link.C_W p.link.link.1
    (p.link.rounds.map Prod.fst))
  ⟨key, fun raw =>
    let c := project raw
    let vector (i : Fin (C.stmt.commitments.length * cfg.reps)) :=
      c.transfer (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
    ((ready.map (finalizeTransferEntry vector)).mapM Prod.snd).map (c, ·)⟩

def projectedCandidates {Answer : Type} (C : Context G1 Tom cfg) (enc : Encoder G1 Tom Address)
    (project : Answer → Words C) (input : Input C) : List (RootProgramming.Candidate Address Answer (Chosen C)) :=
  match input with
  | (_, none) => []
  | (T, some p) => p.transfers.map (candidateWith C enc project T p)

def bodyReadback (accepted : Bool) (oc : OnCurve.LocalTranscript Tom)
    (link : LinkSMPrivacy.Transcript Tom) : BodyView Tom :=
  ⟨oc.1, link.C_W, link.link.1, link.rounds.map Prod.fst,
    if accepted then some (oc.2, link.link.2, link.rounds.map Prod.snd) else none⟩

def readView (C : Context G1 Tom cfg) (input : Input C)
    (entered : Nat) (selected : Option (Chosen C)) : SharedBitLocalPrivacy.View G1 Tom C.stmt.commitments.length :=
  match input with
  | (T, none) => (T, none)
  | (T, some p) =>
    let tr : TransferSelectionView G1 Tom := ⟨(p.transfers.take entered).map (List.map Prod.fst), selected.map Prod.snd⟩
    let chosen := (selected.map Prod.fst).getD C.fallback
    (T, some (p.salt, p.K, tr, bodyReadback tr.selected.isSome
      (OnCurve.finalize (fieldChallenge chosen.onCurve : TomScalar) p.oc)
      (LinkSMPrivacy.finalize chosen p.link)))

def render {Answer : Type} (C : Context G1 Tom cfg) (input : Input C)
    (r : RootProgramming.Result Address Answer (Chosen C)) : Output G1 Tom Address cfg C.stmt.commitments.length Answer :=
  ⟨readView C input r.entered.length r.selected, r.entered, r.cache⟩


variable {Answer : Type} [SampleableType Answer]

theorem actual (C : Context G1 Tom cfg) (enc : Encoder G1 Tom Address)
    (project : Answer → Words C) (w : Witness C) (cache : Socket.Cache Address Answer) :
    realProjected C enc project w cache = (do
      let p ← prepare C w
      render C p <$> RootProgramming.lazy (projectedCandidates C enc project p) cache) := by
  rfl

omit [DecidableEq Address] [SampleableType Answer] in
theorem count (C : Context G1 Tom cfg) (enc : Encoder G1 Tom Address)
    (project : Answer → Words C) (w : Witness C)
    (input : Input C) (h : input ∈ support (prepare C w)) :
    (projectedCandidates C enc project input).length ≤ C.sets := by
  obtain ⟨T, _ | p⟩ := input
  · exact Nat.zero_le _
  · simpa only [projectedCandidates,List.length_map] using
      (prepare_counts C w h (p := p) rfl).1.le

end DeviceBinding.NativeRootClient
