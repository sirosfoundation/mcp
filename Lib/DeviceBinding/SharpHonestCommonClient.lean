-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestCommon

/-! Common two-call enrollment through the existing signing oracle.
Both calls are made in order, even after a refusal. A nonce and wallet
draw occur only when both signatures were returned. The issuer sees
every attempted signing input and exponent and the successful log.
The wallet sees its inputs and both ordinary optional responses. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

open OracleComp OracleSpec

abbrev Replies := Option Signature × Option Signature
abbrev Presentation := Option (PluginNonce × Privacy.Observation)
abbrev Response := Replies × Presentation

structure Evidence (Raw : Type) where
  params : Parameters
  request : Request
  issuer : BLSScalar
  calls : Ledger Raw
  replies : Replies
  log : Log Raw
  initial : Table

abbrev View (Raw : Type) := Evidence Raw × Option (PluginNonce × Privacy.Full)

variable {Raw : Type} (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (i j : Holder Raw)
    (nonce : ProbComp PluginNonce) (initial : Table) (side : Bool)

def requests : OracleComp (SignerSpec Raw) Replies := do
  let a ← liftM ((SignerSpec Raw).query (.inr i.ask))
  let b ← liftM ((SignerSpec Raw).query (.inr j.ask))
  pure (a,b)

theorem request_calls :
    IsQueryBoundP (requests i j) (fun t => t.isRight = true) 2 := by
  simp [requests,isQueryBoundP_query_bind_iff]

def ledger (e f : BLSScalar) : Ledger Raw := [(i.ask,e),(j.ask,f)]

def receipts (e f : BLSScalar) : Replies :=
  (reply p x policy (i.ask,e),reply p x policy (j.ask,f))

theorem requests_law :
    (simulateQ (signer p x policy) (requests i j)).run [] = (do
      let e ← $ᵗ BLSScalar
      let f ← $ᵗ BLSScalar
      pure (receipts p x policy i j e f,ledger i j e f)) := by
  simp only [requests,simulateQ_bind,simulateQ_spec_query,signer,StateT.run,
    simulateQ_pure]
  rfl

theorem ledger_log (e f : BLSScalar) :
    successful p x policy (ledger i j e f) =
      (issue p x policy i.raw i.point e).toList ++
      (issue p x policy j.raw j.point f).toList := by
  rw [ledger,show [(i.ask,e),(j.ask,f)] = [(i.ask,e)] ++ [(j.ask,f)] by rfl,appended,
    show [(i.ask,e)] = [] ++ [(i.ask,e)] by rfl,appended]
  rfl

def evidence (replies : Replies) (calls : Ledger Raw) : Evidence Raw :=
  ⟨p,d,x,calls,replies,successful p x policy calls,initial⟩

def decisionView (result : Presentation) : Option (PluginNonce × Privacy.Full) :=
  result.map fun z => (z.1,Privacy.scored p d z.1 hash x z.2)

def publish (z : Response × Ledger Raw) : View Raw :=
  (evidence p d x policy initial z.1.1 z.2,decisionView p d hash x z.1.2)

variable [DecidableEq Address]

/-- The nonce is public. A wallet stop is visible as a preparation
with no packet. A signing stop has neither nonce nor preparation. -/
noncomputable def proceed (replies : Replies) : ProbComp Presentation :=
  match replies with
  | (some a,some b) =>
    match request policy i.raw i.point,request policy j.raw j.point with
    | some u,some v => do
      let n ← nonce
      let w := choose (credential i.scalar u a) (credential j.scalar v b) side
      (fun z => some (n,z)) <$> Privacy.withFront p d n hash cyclic w initial
    | _,_ => pure none
  | _ => pure none

local notation "next" => proceed p d hash cyclic policy i j nonce initial side

/-- All oracle access after the second request uses private randomness
to run the lazy logical cache from the supplied initial state. -/
noncomputable def client (_ : Parameters) : OracleComp (SignerSpec Raw) Response := do
  let responses ← requests i j
  liftComp (Prod.mk responses <$> next responses) (SignerSpec Raw)

local notation "C" => client p d hash cyclic policy i j nonce initial side

theorem client_calls : IsQueryBoundP ((C) p) (fun t => t.isRight = true) 2 :=
  isQueryBoundP_bind (n := 2) (m := 0) (request_calls i j) (fun _ _ => private_coins _)

noncomputable def live : ProbComp (Response × Ledger Raw) :=
  (simulateQ (signer p x policy) ((C) p)).run []

local notation "L" => live p d hash cyclic x policy i j nonce initial side

/-- Erasing the attempt exponents and keeping only successful log
entries recovers the existing online challenge exactly. -/
theorem live_challenge :
    (fun z => (z.1,successful p x policy z.2)) <$> L = challenge p x policy C := rfl

theorem live_law : L = (do
    let e ← $ᵗ BLSScalar
    let f ← $ᵗ BLSScalar
    let answers := receipts p x policy i j e f
    (fun z => ((answers,z),ledger i j e f)) <$> next answers) := by
  rw [live,client,simulateQ_bind,StateT.run_bind,requests_law]
  simp only [bind_assoc,pure_bind,signer_lift,Functor.map_map]

noncomputable def real : ProbComp (View Raw) :=
  publish p d hash x policy initial <$> L

noncomputable def onCoins (e f : BLSScalar) : ProbComp (View Raw) :=
  let answers := receipts p x policy i j e f
  let given := evidence p d x policy initial answers (ledger i j e f)
  (fun z => (given,decisionView p d hash x z)) <$> next answers

theorem real_law : real p d hash cyclic x policy i j nonce initial side = (do
    let e ← $ᵗ BLSScalar
    let f ← $ᵗ BLSScalar
    onCoins p d hash cyclic x policy i j nonce initial side e f) := by
  rw [real,live_law]
  simp only [map_bind,Functor.map_map]
  rfl


end DeviceBinding.SharpDate.Honest.Online.Common
