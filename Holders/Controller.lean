-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Holders.Accounts

/-! A public action compiles to a request, a fixed number of private slots
and a commit. There is no adversary continuation inside the private scan. -/
namespace DeviceBinding.SharpVec.WithPm.Mixed.Group
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online Show DeviceBinding.DatePm MultiUser
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {L N D k n h : ℕ} {Raw S : Type} (p : Config L N D)
    (pm : PolynomialPseudonymPortConfig N k) (pol : Policy L Raw)
    [DecidableEq (Address L N D)]
local notation "Ch" => channel p pm pol

noncomputable local instance : SampleableType BLSScalarˣ := SampleableType.ofFintype _

noncomputable def prepare (owner : Fin n → Fin h) (t : Memory n h S) :
    Command L N D n h Raw → ProbComp ((Ch).Ask n × Memory n h S)
  | .register u =>
    match t.accounts.keys u with
    | some _ => pure (.skip,{t with job := .deny})
    | none => do
      let x ← $ᵗ BLSScalarˣ
      let b := {t.accounts with keys := Function.update t.accounts.keys u (some x)}
      pure (.skip,⟨t.publicState,b,.publish (x.val • p.bases.holderBase)⟩)
  | .reserve i m =>
    match available t.accounts (owner i) with
    | none => pure (.skip,{t with job := .deny})
    | some x => pure (.reserve i (x.val,x.val • p.bases.holderBase,m),{t with job := .enrolling i})
  | .display i q =>
    match available t.accounts (owner i) with
    | none => pure (.skip,{t with job := .deny})
    | some _ => pure (.display i q,{t with job := .forward})
  | .issue m => pure (.issue (0,m),{t with job := .forward})
  | .lookup a => pure (.lookup a,{t with job := .forward})
  | .corrupt u => pure (.skip,{t with job := startBatch owner t.accounts u})
  | .skip => pure (.skip,{t with job := .forward})

def respond (hear : S → Reply L N D k n → S) (t : Memory n h S)
    (r : Reply L N D k n) : Memory n h S :=
  ⟨hear t.publicState r,t.accounts,.idle⟩

def receive (hear : S → Reply L N D k n → S) (t : Memory n h S)
    (a : (Ch).Answer) : Memory n h S :=
  match t.job, a with
  | .batch .., _ => t
  | .cached x rs, _ => respond hear t (.opened x.val rs)
  | .publish pk, _ => respond hear t (.point pk)
  | .enrolling i, .registered true =>
    let b := { t.accounts with enrolled := Function.update t.accounts.enrolled i true }
    respond hear {t with accounts := b} (.registered true)
  | .enrolling _, .registered false => respond hear t (.registered false)
  | .forward, .issued r => respond hear t (.issued r)
  | .forward, .shown r => respond hear t (.shown r)
  | .forward, .value v => respond hear t (.value v)
  | .forward, .skipped => respond hear t .skipped
  | _, _ => respond hear t .unavailable

noncomputable def beginStep (owner : Fin n → Fin h) (a : Action L N D k n h Raw S) :
    (Ch).Step n (Memory n h S) where
  choose t := a.choose t.publicState >>= fun z =>
    prepare p pm pol owner {t with publicState := z.2} z.1
  hear := receive p pm pol a.hear

def takeStep : (Ch).Step n (Memory n h S) where
  choose t := pure ((match nextSlot t.job with
    | some i => .corrupt i
    | none => .skip),t)
  hear t r := match r with
    | .secret s => {t with job := acceptOne t.job s}
    | _ => t

def commit (hear : S → Reply L N D k n → S) (t : Memory n h S) : Memory n h S :=
  match t.job with
  | .batch u x [] got =>
    let rs := got.reverse
    respond hear {t with accounts := settle t.accounts u rs} (.opened x.val rs)
  | .batch .. => respond hear t .unavailable
  | _ => t

def endStep (hear : S → Reply L N D k n → S) :
    (Ch).Step n (Memory n h S) where
  choose t := pure (.skip,t)
  hear t _ := commit hear t

noncomputable def packet (owner : Fin n → Fin h) (a : Action L N D k n h Raw S) :
    List ((Ch).Step n (Memory n h S)) :=
  beginStep p pm pol owner a :: List.replicate n (takeStep p pm pol) ++ [endStep p pm pol a.hear]

noncomputable def game (a : Schedule L N D k n h Raw S) : Port.Game (Ch) n (Memory n h S) :=
  ⟨a.actions.flatMap (packet p pm pol a.owner), initial a.first a.cap.corruptions,
    fun _ => none,a.cap⟩

noncomputable def plan (a : Schedule L N D k n h Raw S) :=
  Port.compile (game p pm pol a).steps
    (Port.start (Ch) n (game p pm pol a).first (fun _ => none) a.cap)

end DeviceBinding.SharpVec.WithPm.Mixed.Group
