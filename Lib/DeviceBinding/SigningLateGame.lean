-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningLatePoint
import DeviceBinding.SigningReplay

/-! # Late signature extraction

The original execution fixes the device message and presented point K. The
signature is an output of the replays. Every signing call sent to the external
challenger contributes to one common log. An implementation may answer repeated
logical signing addresses from its own cache, so those lookups make no new
forwarded signing query.
-/

namespace DeviceBinding.Signing

open OracleComp OracleSpec ENNReal

structure LateTarget (P Msg : Type) where
  message : Msg
  presentedK : P

/-- Only the message and K are fixed before the adversary's replay computation. -/
structure LateReplayClient (F P Msg : Type) where
  State : Type
  original : P → OracleComp (SigningSpec F Msg) (Option (LateTarget P Msg) × State)
  replays : P → State → OracleComp (SigningSpec F Msg) (Option (Signature F))

structure LateOutcome (F P Msg : Type) where
  target : Option (LateTarget P Msg)
  signature : Option (Signature F)
  originalLog : Log F Msg
  allLog : Log F Msg

variable {F P Msg : Type} [Field F] [AddCommGroup P] [Module F P]

/-- No signing response was returned on the target message during the original execution. -/
def MessageFresh (log : Log F Msg) (message : Msg) : Prop :=
  ¬ ∃ entry ∈ log, entry.1 = message

/-- A signed message matches the target's point up to reflection. -/
def PointMatches (G Q : P) (hash : Msg → F) (target : LateTarget P Msg)
    (entry : Msg × Signature F) : Prop :=
  entry.1 = target.message ∧
    (verificationPoint G Q (hash target.message) entry.2 = target.presentedK ∨
      verificationPoint G Q (hash target.message) entry.2 = -target.presentedK)

/-- The log contains a reply on the exact message with point K or its reflection. -/
def PointSeen (G Q : P) (hash : Msg → F) (target : LateTarget P Msg) (log : Log F Msg) : Prop :=
  ∃ entry ∈ log, PointMatches G Q hash target entry

/-- Original freshness is measured on the message before the extracted signature exists. -/
def LateOriginalWin (xModOrder : P → F) (G Q : P) (hash : Msg → F)
    (out : LateOutcome F P Msg) : Prop :=
  ∃ target signature, out.target = some target ∧ out.signature = some signature ∧
    MessageFresh out.originalLog target.message ∧
    verificationPoint G Q (hash target.message) signature = target.presentedK ∧
    SignatureValid xModOrder G Q (hash target.message) signature.1 signature.2

/-- The selected late signature is fresh modulo reflection against the full oracle log. -/
def LateFullWin (xModOrder : P → F) (G Q : P) (hash : Msg → F) (out : LateOutcome F P Msg) : Prop :=
  ∃ target signature, out.target = some target ∧ out.signature = some signature ∧
    ClaimWin xModOrder G Q hash out.allLog ⟨target.message, signature, target.presentedK⟩

variable [Fintype F]

/-- The original computation and all replays forward to the same signing challenger. -/
noncomputable def lateReplayRun (xModOrder : P → F) (G : P) (hash : Msg → F) (secret : F)
    (client : LateReplayClient F P Msg) : ProbComp (LateOutcome F P Msg) := do
  let Q := secret • G
  let ((target, st), originalLog) ←
    (simulateQ (signingImpl xModOrder G hash secret) (client.original Q)).run []
  let (signature, allLog) ←
    (simulateQ (signingImpl xModOrder G hash secret) (client.replays Q st)).run originalLog
  pure ⟨target, signature, originalLog, allLog⟩

/-- The full log keeps every signature returned by the challenger during the original run
and extends it by the successful forwarded calls made during replay. -/
theorem lateReplayRun_log_extension (xModOrder : P → F) (G : P) (hash : Msg → F) (secret : F)
    (client : LateReplayClient F P Msg) (out : LateOutcome F P Msg)
    (h : out ∈ support (lateReplayRun xModOrder G hash secret client)) :
    ∃ added, out.allLog = out.originalLog ++ added := by
  simp only [lateReplayRun] at h
  obtain ⟨⟨⟨target, st⟩, originalLog⟩, _, h⟩ := (mem_support_bind_iff _ _ _).mp h
  obtain ⟨⟨signature, allLog⟩, hReplay, h⟩ := (mem_support_bind_iff _ _ _).mp h
  simp only [support_pure, Set.mem_singleton_iff] at h
  subst h
  exact signingRun_log_extension xModOrder G hash secret _ originalLog (signature, allLog) hReplay

omit [Fintype F] in
theorem not_pointSeen_of_messageFresh (G Q : P) (hash : Msg → F) (target : LateTarget P Msg)
    (log : Log F Msg) (h : MessageFresh log target.message) : ¬ PointSeen G Q hash target log := by
  rintro ⟨entry, hm, hp⟩
  exact h ⟨entry, hm, hp.1⟩

omit [Fintype F] in
/-- If the late signature is already in the log modulo sign, a reply on the original
message must have reached K or its reflection. -/
theorem pointSeen_of_late_repeat (G Q : P) (hash : Msg → F) (target : LateTarget P Msg)
    (log : Log F Msg) (signature : Signature F)
    (hpoint : verificationPoint G Q (hash target.message) signature = target.presentedK)
    (hrepeat : ¬ Fresh log target.message signature) : PointSeen G Q hash target log := by
  classical
  rw [Fresh, not_not] at hrepeat
  obtain ⟨entry, hm, hmsg, hs⟩ := hrepeat
  refine ⟨entry, hm, hmsg, ?_⟩
  simpa only [hpoint] using verificationPoint_eq_or_neg_of_upToSign G Q (hash target.message) hs

omit [Fintype F] in
/-- Any loss between original and full winning events contains a reply at the fixed point
and message, even though the extracted signature was chosen after all replay responses. -/
theorem lateGap_pointSeen (xModOrder : P → F) (G Q : P) (hash : Msg → F) (out : LateOutcome F P Msg)
    (hwin : LateOriginalWin xModOrder G Q hash out) (hfull : ¬ LateFullWin xModOrder G Q hash out) :
    ∃ target, out.target = some target ∧ MessageFresh out.originalLog target.message ∧
      PointSeen G Q hash target out.allLog := by
  obtain ⟨target, signature, ht, hs, hfresh, hpoint, hvalid⟩ := hwin
  refine ⟨target, ht, hfresh, pointSeen_of_late_repeat G Q hash target out.allLog signature hpoint ?_⟩
  intro hsigfresh
  exact hfull ⟨target, signature, ht, hs, hpoint, hvalid, hsigfresh⟩

/-- The reduction outputs the signature recovered by replay, or the invalid zero signature
when extraction does not furnish a candidate. -/
def lateSignatureOutput {F P Msg : Type} [Zero F] (fallback : Msg)
    (target : Option (LateTarget P Msg)) (signature : Option (Signature F)) : Msg × Signature F :=
  match target, signature with
  | some target, some signature => (target.message, signature)
  | _, _ => (fallback, (0, 0))

omit [AddCommGroup P] [Module F P] [Fintype F] in
def lateForgeryReduction (client : LateReplayClient F P Msg) (fallback : Msg) (Q : P) :
    OracleComp (SigningSpec F Msg) (Msg × Signature F) := do
  let (target, st) ← client.original Q
  let signature ← client.replays Q st
  pure (lateSignatureOutput fallback target signature)

/-- The chosen-message reduction forwards precisely the same original and replay
signing calls, with the same full log. -/
theorem lateForgeryReduction_run (xModOrder : P → F) (G : P) (hash : Msg → F) (secret : F)
    (client : LateReplayClient F P Msg) (fallback : Msg) :
    (simulateQ (signingImpl xModOrder G hash secret)
      (lateForgeryReduction client fallback (secret • G))).run [] =
      (fun r => (lateSignatureOutput fallback r.target r.signature, r.allLog)) <$>
        lateReplayRun xModOrder G hash secret client := by
  simp [lateReplayRun, lateForgeryReduction, simulateQ_bind, StateT.run_bind, bind_pure_comp]

/-- The reduction wins the full-log strong forgery test whenever the late device output
has an exact recovered K and a full-log winning signature. -/
theorem lateFullWin_le_reduction (xModOrder : P → F) (G : P) (hash : Msg → F) (secret : F)
    (client : LateReplayClient F P Msg) (fallback : Msg) :
    Pr{let r ← (lateReplayRun xModOrder G hash secret client)}[
      LateFullWin xModOrder G (secret • G) hash r] ≤
      Pr{let z ← ((simulateQ (signingImpl xModOrder G hash secret)
        (lateForgeryReduction client fallback (secret • G))).run [])}[
        StrongWin xModOrder G (secret • G) hash z.2 z.1.1 z.1.2] := by
  rw [lateForgeryReduction_run xModOrder G hash secret client fallback]
  simp only [prEvent_norm]
  refine prEvent_mono _ _ _ fun out hw => ?_
  obtain ⟨target, signature, ht, hs, hwin⟩ := hw
  simpa [ht, hs, lateSignatureOutput] using hwin.2

end DeviceBinding.Signing
