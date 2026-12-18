-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpCommonAuditSource

/-! A test on the retained execution. It ties the exact opening and
credential to the issuer's two real responses, the original successful
log, the verifier's original words, and the particular holder that presented.
The scan is scored privately, after the reader produces its report. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs good)
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


variable {Raw : Type} (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (i j : Holder Raw)
    (nonce : ProbComp PluginNonce) (side : Bool) [DecidableEq Address]
local notation "E" => (fun _ : Address => (none : Option FieldWord))
local notation "I" => issue p x policy i.raw i.point
local notation "J" => issue p x policy j.raw j.point
local notation "Next" => auditProceed p d hash cyclic policy i j nonce side
local notation "Coins" => auditCoins p d hash cyclic x policy i j nonce side
local notation "Actual" => auditReal p d hash cyclic x policy i j nonce side

/-- For distinct holder points, the log entry selected by the scan
is the one from which the presenting wallet obtained its credential. -/
def Explained (z : AuditView Raw) : Prop :=
  ∃ (e f : BLSScalar) (a b : Entry Raw) (n : PluginNonce) (v : Privacy.Full)
      (u : Replay.Saved) (rho : BLSScalar),
    z.1.1 = ⟨p,d,x,ledger i j e f,(some a.reply,some b.reply),[a,b],E⟩ ∧
    I e = some a ∧ J f = some b ∧
    AlignedRow p d x policy i a ∧ AlignedRow p d x policy j b ∧
    a.input.1 ≠ b.input.1 ∧ n ∈ support nonce ∧
    z.1.2 = some (n,v) ∧ Passed v ∧ z.2.1 = some u ∧ z.2.2 = 4 ∧
    retain p d n hash v.1.2 = some u.1 ∧
    Replay.Accepted p d n hash x u.1 ∧
    Keyed.Selection.AtRow p d n hash x policy z.1.1.log u (if side then b else a) ∧
    Keyed.submit p d n hash u =
      some (.credential (choose (signedRow i a) (signedRow j b) side) rho)

omit [DecidableEq Address] in
theorem Explained.complete {z} (h : Explained p d hash x policy i j nonce side z) : Complete z := by
  obtain ⟨_,_,_,_,_,_,u,_,_,_,_,_,_,_,_,_,_,saved,_,_,_,_,report⟩ := h
  refine ⟨u,saved,fun no => ?_⟩
  simp [Keyed.submit,no] at report

theorem audit_explained (setup : Setup p x)
    (left : Cleared p d policy i) (right : Cleared p d policy j) (distinct : i.point ≠ j.point)
    {z} (hz : z ∈ support Actual) :
    Explained p d hash x policy i j nonce side z ↔ Complete z := by
  refine ⟨Explained.complete p d hash x policy i j nonce side,fun done => ?_⟩
  obtain ⟨e,f,a,b,n,v,u,ha,hb,l,r,hn,hv,hu,good,rfl⟩ :=
    audit_source p d hash cyclic x policy i j nonce side setup left right hz done
  obtain ⟨passed,count,saved,atRow,rho,report⟩ :=
    audit_pair p d x policy i j a b side l r n hash cyclic distinct hv hu good
  let w := choose (signedRow i a) (signedRow j b) side
  have ready : Ready p d w x := by
    cases side
    · exact l.valid
    · exact r.valid
  obtain ⟨draw,_,go,_,_,hr⟩ := audited_release p d n hash cyclic w x ready hv hu
  have accepted := Replay.three_pass p d n hash cyclic w draw E x (eligible p d w x draw ready go) _ hr
  have tight : a.input.1 ≠ b.input.1 := by
    rw [l.point,r.point]
    exact distinct
  exact ⟨e,f,a,b,n,Privacy.scored p d n hash x v.1,u,rho,rfl,ha,hb,l,r,tight,hn,rfl,
    passed,hu,count,saved,accepted,atRow,report⟩

end DeviceBinding.SharpDate.Honest.Online.Common
