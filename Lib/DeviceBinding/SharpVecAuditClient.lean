-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpVecAudit

/-! One audit following two real signing requests with a common, fixed prior.
Replies and attempts are retained even on refusals. The issuer sees the
initial table and every actual change. The holder sees only its replies. -/

namespace DeviceBinding.SharpVec.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


abbrev AuditPresentation (L N D : ℕ) := Option (PluginNonce × Audited L N D)
abbrev AuditView (L N D : ℕ) (Raw : Type) :=
  View L N D Raw × Option (Replay.Saved L N D) × ℕ

variable {L N D : ℕ} {Raw : Type} (p : Config L N D) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (x : BLSScalar) (policy : Policy L Raw) (i j : Holder L Raw)
    (nonce : ProbComp PluginNonce) (initial : Table L N D) (side : Bool) [DecidableEq (Address L N D)]
local notation "I" => issue p x policy i.raw i.point
local notation "J" => issue p x policy j.raw j.point

noncomputable def auditProceed (answers : Replies) : ProbComp (AuditPresentation L N D) :=
  match answers with
  | (some a,some b) =>
    match request policy i.raw i.point,request policy j.raw j.point with
    | some u,some v => do
      let n ← nonce
      let w := choose (credential i.scalar u a) (credential j.scalar v b) side
      (fun z => some (n,z)) <$> audited p n hash cyclic w initial
    | _,_ => pure none
  | _ => pure none

local notation "Next" => auditProceed p hash cyclic policy i j nonce initial side

def keepView (replies : Replies) (calls : Ledger L Raw) (out : AuditPresentation L N D) : AuditView L N D Raw :=
  let given := evidence p x policy initial replies calls
  match out with
  | none => ((given,none),none,0)
  | some (n,z) => ((given,some (n,Privacy.scored p n hash x z.1)),z.2)

noncomputable def auditClient (_ : Config L N D) :
    OracleComp (SignerSpec L Raw) (Replies × AuditPresentation L N D) := do
  let answers ← requests i j
  liftComp (Prod.mk answers <$> Next answers) (SignerSpec L Raw)

local notation "Client" => auditClient p hash cyclic policy i j nonce initial side

theorem audit_calls : IsQueryBoundP (Client p) (fun t => t.isRight = true) 2 :=
  isQueryBoundP_bind (n := 2) (m := 0) (request_calls i j) (fun _ _ => private_coins _)

noncomputable def auditReal : ProbComp (AuditView L N D Raw) :=
  (fun z => keepView p hash x policy initial z.1.1 z.2 z.1.2) <$>
    (simulateQ (signer p x policy) (Client p)).run []

noncomputable def auditCoins (e f : BLSScalar) : ProbComp (AuditView L N D Raw) :=
  let answers := receipts p x policy i j e f
  keepView p hash x policy initial answers (ledger i j e f) <$> Next answers

local notation "Coins" => auditCoins p hash cyclic x policy i j nonce initial side
local notation "Actual" => auditReal p hash cyclic x policy i j nonce initial side

theorem auditReal_law : Actual = (do
    let e ← $ᵗ BLSScalar
    let f ← $ᵗ BLSScalar
    Coins e f) := by
  simp only [auditReal,auditClient,simulateQ_bind,StateT.run_bind,requests_law,
    bind_assoc,pure_bind,signer_lift,Functor.map_map,map_bind]
  rfl

theorem audit_refused (e f : BLSScalar) (miss : I e = none ∨ J f = none) :
    Coins e f =
      pure ((evidence p x policy initial (receipts p x policy i j e f) (ledger i j e f),none),none,0) := by
  rcases miss with left | right
  · simp [auditCoins,receipts,reply,entry,Holder.ask,left,auditProceed,keepView]
  · cases h : I e <;>
      simp [auditCoins,receipts,reply,entry,Holder.ask,h,right,auditProceed,keepView]

theorem audit_issued (e f : BLSScalar) (a b : Entry L Raw)
    (hi : I e = some a) (hj : J f = some b)
    (ui : request policy i.raw i.point = some a.input)
    (uj : request policy j.raw j.point = some b.input) :
    Coins e f = (do
      let n ← nonce
      let given := evidence p x policy initial (some a.reply,some b.reply) (ledger i j e f)
      (fun z => ((given,some (n,Privacy.scored p n hash x z.1)),z.2)) <$>
        audited p n hash cyclic (choose (signedRow i a) (signedRow j b) side) initial) := by
  have pair : receipts p x policy i j e f = (some a.reply,some b.reply) := by
    simp [receipts,reply,entry,Holder.ask,hi,hj]
  rw [auditCoins,pair]
  simp only [auditProceed,ui,uj,map_bind,Functor.map_map]
  rfl

end DeviceBinding.SharpVec.Honest.Online.Common
