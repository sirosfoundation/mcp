-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpShowGrowth
import DeviceBinding.SharpVecTrialPrivacy

/-! One independent enrollment and repeated shows from that same credential. The public replacement only sees the revealed coordinates, pseudonym and public configuration. -/

namespace DeviceBinding.SharpVec.WithPm.Exposure
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev Steps (L N D k : ℕ) (S : Type) :=
  Socket.Credential.Exposure.Plan S (Hash L N D) FieldWord PluginNonce (Out L N D k)
open Show SignatureRetry DeviceBinding.DatePm
variable {L N D k : ℕ} (p : Config L N D) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    [DecidableEq (Address L N D)]
variable (x : BLSScalar) {Raw : Type} (pol : Policy L Raw)
    (m : Fin L → Raw) (pk : BlsG1) (h : BLSScalar)
    {S : Type} (a : Steps L N D k S) (notify : S → Bool → S) (s : S) (t : Tbl L N D)

open Socket.Credential.Exposure (serve service serviceSize publicRun charge continuation liftCall reads)
noncomputable def held (r : Entry L Raw) :=
  serve (actual p hash pm cyclic x (Honest.credential h r.input r.reply))

noncomputable def enroll :=
  service ($ᵗ BLSScalar) (Honest.issue p x pol m pk) (held (Raw:=Raw) p hash pm cyclic x h) a notify s t

noncomputable def resumption (seen : Fin D → BLSScalar) (name : BlsG1) (cap : ℕ) :=
  publicRun (serve (fun i u => simulate p hash pm cyclic i u seen name cap)) a notify s t
    ((fun d => decide (d = 0)) <$> ($ᵗ BLSScalar))

theorem size (n : ℕ) (small : CacheSize t n) {z}
    (hz : z ∈ support (enroll p hash pm cyclic x pol m pk h a notify s t)) :
    z.2 = z.1.2.2 ∧ CacheSize z.2.2 (n + reads a + 4*a.length) ∧
    ∃ d ∈ support ($ᵗ BLSScalar), z.1.1 = (Honest.issue p x pol m pk d).toList ∧
      (Honest.issue p x pol m pk d = none → z.1.2 = ([], notify s true,t)) :=
  serviceSize _ _ (held (Raw:=Raw) p hash pm cyclic x h) a notify s t 4 n small
    (fun _ _ _ => growth _ _ _ _ _ _) hz

variable (setup : Setup p x) (ok : Admissible p pol m pk h)

omit [DecidableEq (Address L N D)] in
include setup ok in
theorem publicRefusal :
    ((fun d => (Honest.issue p x pol m pk d).isNone) <$> ($ᵗ BLSScalar)) =ᵈ
      ((fun d => decide (d = 0)) <$> ($ᵗ BLSScalar)) := by
  rw [map_eq_bind_pure_comp,map_eq_bind_pure_comp]
  refine EvalDistEq.trans ?_ (PS.uniform_bind (Equiv.addLeft x)
    (pure ∘ (fun d => decide (d = 0))))
  apply EvalDistEq.bind_right
  intro d
  have E := issue_iff p x pol m pk h setup ok d
  have same : (Honest.issue p x pol m pk d).isNone = decide (x + d = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Option.isNone_iff_eq_none,decide_eq_true_eq,E]
  simp only [Function.comp_apply, same]
  exact EvalDistEq.rfl

include setup ok in
theorem comparison (extra : Extra p pm (pol.encode ∘ m)) (cap n : ℕ)
    (small : CacheSize t n) :
    Session.tv (Prod.snd <$> enroll p hash pm cyclic x pol m pk h a notify s t)
      (resumption p hash pm cyclic a notify s t ((pol.encode ∘ m) ∘ p.layout.rev)
        (polynomial p pm (pol.encode ∘ m)) cap) ≤ charge (loss cap) 4 a n := by
  refine continuation _ _ (held (Raw:=Raw) p hash pm cyclic x h) _ a notify s t _
    (publicRefusal p x pol m pk h setup ok) _ _ _ small
    (fun _ _ _ => growth _ _ _ _ _ _) ?_
  intro d r hr
  obtain ⟨eq,ready⟩ := ready_of_issue p x pol m pk h setup ok d hr
  have act : Extra p pm r.input.2 := by rw [eq]; exact extra
  let w := Honest.credential h r.input r.reply
  have valid : Valid p pm w x := ⟨ready,act.allowed,act.count,act.op,act.bp,act.nz,act.diff⟩
  apply liftCall
  intro i u j sizeU
  have first : Privacy.revealed p w = (pol.encode ∘ m) ∘ p.layout.rev := by
    unfold w; rw [eq]; rfl
  have second : nym p pm w = polynomial p pm (pol.encode ∘ m) := by
    unfold w; rw [eq]; rfl
  have cmp := single p hash pm cyclic x w i u valid cap j sizeU
  rwa [first,second] at cmp

end DeviceBinding.SharpVec.WithPm.Exposure
