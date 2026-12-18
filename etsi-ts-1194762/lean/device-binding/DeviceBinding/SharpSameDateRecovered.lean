-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpCommonSelected

/-! An actual log with two identical DATE values. On either choice,
the credential reader recovers the exact selected credential and its opening.
The scan identifies the selected row even when it is second. These fields
are scored privately. This algebraic example has deliberately related bases. -/

namespace DeviceBinding.SharpDate.Honest.Online.SameDate
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs good)
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


variable (b : Fixture.Basis) (s : Scope) [DecidableEq Address]
local notation "R" => Privacy.PairTest.registration b
local notation "I" => Privacy.PairTest.first b
local notation "T" => Common.sampleAudit s R I (other b)
variable (hs : ∀ p, s.range p = Fixture.request)

def Recovered (side : Bool) (z : Common.AuditView ℕ) : Prop :=
  ∃ (k : BLSScalarˣ) (a c : Entry ℕ) (n : PluginNonce) (v : Privacy.Full)
      (u : Replay.Saved) (rho : BLSScalar),
    let p := (R).parameters k
    let d := s.range p
    let scan := Keyed.Selection.AtRow p d n s.hash k ((R).policy p) z.1.1.log u
    let selected := if side then c else a
    z.1.1.params = p ∧ z.1.1.request = d ∧ z.1.1.issuer = k ∧
    z.1.1.log = [a,c] ∧ z.1.1.replies = (some a.reply,some c.reply) ∧ Rows b k a c ∧
    n ∈ support (s.nonce p) ∧ z.1.2 = some (n,v) ∧ Common.Passed v ∧
    z.2.1 = some u ∧ z.2.2 = 4 ∧ retain p d n s.hash v.1.2 = some u.1 ∧
    Replay.Accepted p d n s.hash k u.1 ∧ scan selected ∧
    (∀ y, scan y → y = selected) ∧
    Keyed.submit p d n s.hash u =
      some (.credential (Common.choose (Common.signedRow (left b) a)
        (Common.signedRow (right b) c) side) rho)

omit [DecidableEq Address] in
theorem Recovered.complete (side : Bool) {z} (h : Recovered b s side z) : Common.Complete z := by
  obtain ⟨_,_,_,_,_,u,_,_,_,_,_,_,_,_,_,_,saved,_,_,_,_,_,report⟩ := h
  refine ⟨u,saved,fun off => ?_⟩
  simp [Keyed.submit,off] at report

include hs

theorem recovered_iff (side : Bool) {z} (hz : z ∈ support (T side)) :
    Recovered b s side z ↔ Common.Complete z := by
  refine ⟨Recovered.complete b s side,fun done => ?_⟩
  have sel := (Common.selected_iff s R I (other b) side (admitted b s hs)
    (fun p _ => (holders b p).2.2.2.2) hz).mpr done
  obtain ⟨k,e,f,a,c,n,v,u,rho,entry,ha,hc,_,_,_,hn,shown,pass,saved,count,restore,
    accepted,row,report⟩ := sel
  have both := records b k e f (a := a) (c := c) ha hc
  refine ⟨k,a,c,n,v,u,rho,?_,?_,?_,?_,?_,both,hn,shown,pass,saved,count,restore,
    accepted,row,?_,report⟩
  · exact congrArg Common.Evidence.params entry
  · exact congrArg Common.Evidence.request entry
  · exact congrArg Common.Evidence.issuer entry
  · exact congrArg Common.Evidence.log entry
  · exact congrArg Common.Evidence.replies entry
  · intro y hy
    exact Keyed.Selection.unique _ _ _ _ _ _ _ _ _ _ hy row

theorem recovered_rate (side : Bool) :
    Pr{let z ← T side}[Recovered b s side z] = (1 - fee) ^ 4 * Replay.HonestRun.hitRate := by
  refine Eq.trans ?_ (audit_rate b s hs side)
  exact prEvent_congr_of_support _ _ _ (fun z hz => recovered_iff b s hs side hz)

theorem recovered_witnessed (side : Bool) :
    ∃ z ∈ support (T side), Recovered b s side z := by
  obtain ⟨z,hz,h⟩ := audit_witnessed b s hs side
  exact ⟨z,hz,(recovered_iff b s hs side hz).mpr h⟩

end DeviceBinding.SharpDate.Honest.Online.SameDate
