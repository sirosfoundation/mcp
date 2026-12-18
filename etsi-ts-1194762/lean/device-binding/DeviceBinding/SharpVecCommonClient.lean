-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecCommon
import DeviceBinding.SharpVecObservation

/-! Common two-call enrollment through the existing signing oracle.
Both calls are made in order, even after a refusal. A nonce and wallet
draw occur only when both signatures were returned. The issuer sees
every attempted signing input and exponent and the successful log.
The wallet sees its inputs and both ordinary optional responses. -/

namespace DeviceBinding.SharpVec.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

open OracleComp OracleSpec

abbrev Presentation (L N D : ℕ) := Option (PluginNonce × Privacy.Observation L N D)
abbrev Response (L N D : ℕ) := Replies × Presentation L N D

abbrev View (L N D : ℕ) (Raw : Type) := Evidence L N D Raw × Option (PluginNonce × Privacy.Full L N D)

variable {L N D : ℕ} {Raw : Type} (p : Config L N D) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (x : BLSScalar) (policy : Policy L Raw) (i j : Holder L Raw)
    (nonce : ProbComp PluginNonce) (initial : Table L N D) (side : Bool)

def evidence (replies : Replies) (calls : Ledger L Raw) : Evidence L N D Raw :=
  ⟨p,x,calls,replies,successful p x policy calls,initial⟩

def decisionView (result : Presentation L N D) : Option (PluginNonce × Privacy.Full L N D) :=
  result.map fun z => (z.1,Privacy.scored p z.1 hash x z.2)

def publish (z : Response L N D × Ledger L Raw) : View L N D Raw :=
  (evidence p x policy initial z.1.1 z.2,decisionView p hash x z.1.2)

variable [DecidableEq (Address L N D)]

/-- The nonce is public. A wallet stop is visible as a preparation
with no packet. A signing stop has neither nonce nor preparation. -/
noncomputable def proceed (replies : Replies) : ProbComp (Presentation L N D) :=
  match replies with
  | (some a,some b) =>
    match request policy i.raw i.point,request policy j.raw j.point with
    | some u,some v => do
      let n ← nonce
      let w := choose (credential i.scalar u a) (credential j.scalar v b) side
      (fun z => some (n,z)) <$> Privacy.withFront p n hash cyclic w initial
    | _,_ => pure none
  | _ => pure none

local notation "next" => proceed p hash cyclic policy i j nonce initial side

/-- All oracle access after the second request uses private randomness
to run the lazy logical cache from the supplied initial state. -/
noncomputable def client (_ : Config L N D) : OracleComp (SignerSpec L Raw) (Response L N D) := do
  let responses ← requests i j
  liftComp (Prod.mk responses <$> next responses) (SignerSpec L Raw)

local notation "C" => client p hash cyclic policy i j nonce initial side

theorem client_calls : IsQueryBoundP ((C) p) (fun t => t.isRight = true) 2 :=
  isQueryBoundP_bind (n := 2) (m := 0) (request_calls i j) (fun _ _ => private_coins _)

noncomputable def live : ProbComp (Response L N D × Ledger L Raw) :=
  (simulateQ (signer p x policy) ((C) p)).run []

local notation "Live" => live p hash cyclic x policy i j nonce initial side

/-- Erasing the attempt exponents and keeping only successful log
entries recovers the existing online challenge exactly. -/
theorem live_challenge :
    (fun z => (z.1,successful p x policy z.2)) <$> Live = challenge p x policy C := rfl

theorem live_law : Live = (do
    let e ← $ᵗ BLSScalar
    let f ← $ᵗ BLSScalar
    let answers := receipts p x policy i j e f
    (fun z => ((answers,z),ledger i j e f)) <$> next answers) := by
  rw [live,client,simulateQ_bind,StateT.run_bind,requests_law]
  simp only [bind_assoc,pure_bind,signer_lift,Functor.map_map]

noncomputable def real : ProbComp (View L N D Raw) :=
  publish p hash x policy initial <$> Live

noncomputable def onCoins (e f : BLSScalar) : ProbComp (View L N D Raw) :=
  let answers := receipts p x policy i j e f
  let given := evidence p x policy initial answers (ledger i j e f)
  (fun z => (given,decisionView p hash x z)) <$> next answers

theorem real_law : real p hash cyclic x policy i j nonce initial side = (do
    let e ← $ᵗ BLSScalar
    let f ← $ᵗ BLSScalar
    onCoins p hash cyclic x policy i j nonce initial side e f) := by
  rw [real,live_law]
  simp only [map_bind,Functor.map_map]
  rfl


section Outcomes
local notation "I" => issue p x policy i.raw i.point
local notation "J" => issue p x policy j.raw j.point
local notation "K" => onCoins p hash cyclic x policy i j nonce initial
theorem refusal (side : Bool) (e f : BLSScalar) (miss : I e = none ∨ J f = none) :
    K side e f =
      pure (evidence p x policy initial (receipts p x policy i j e f) (ledger i j e f),none) := by
  rcases miss with left | right
  · simp [onCoins,receipts,reply,entry,Holder.ask,left,proceed,decisionView]
  · cases h : I e <;>
      simp [onCoins,receipts,reply,entry,Holder.ask,h,right,proceed,decisionView]

theorem both (side : Bool) (e f : BLSScalar) (a b : Entry L Raw)
    (hi : I e = some a) (hj : J f = some b)
    (ui : request policy i.raw i.point = some a.input)
    (uj : request policy j.raw j.point = some b.input) :
    K side e f = (do
      let n ← nonce
      let given := evidence p x policy initial (some a.reply,some b.reply) (ledger i j e f)
      (fun z => (given,some (n,z))) <$> Privacy.observed p n hash cyclic
        (choose (signedRow i a) (signedRow j b) side) x initial) := by
  have pair : receipts p x policy i j e f = (some a.reply,some b.reply) := by
    simp [receipts,reply,entry,Holder.ask,hi,hj]
  rw [onCoins,pair]
  simp only [proceed,ui,uj,map_bind,Functor.map_map,Privacy.observed]
  rfl

end Outcomes

end DeviceBinding.SharpVec.Honest.Online.Common
