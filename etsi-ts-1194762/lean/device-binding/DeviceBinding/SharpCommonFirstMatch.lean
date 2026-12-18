-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpCommonFirstRow
import DeviceBinding.SharpCommonAuditSource

/-! First-match attribution for two real calls and one presentation.
The private score checks the original packet, its answers, the submitted
credential and the exact admission record. Repeating an issuer input
does not change which credential the honest wallet supplies. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs good)
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


variable {Raw : Type} [DecidableEq Address] (s : Scope) (R : Registration Raw)
    (i j : Inputs Raw)
local notation "T" => sampleAudit s R i j
variable (admission : ∀ p, R.Installed p → good s R i p ∧ good s R j p)

/-- The choice is fixed for the trial. A verifier never receives the
selected entry, holder scalar, credential, blinding or replay siblings. -/
def FirstMatch (side : Bool) (z : AuditView Raw) : Prop :=
  ∃ (k : BLSScalarˣ) (e f : BLSScalar) (a b : Entry Raw) (n : PluginNonce)
      (v : Privacy.Full) (u : Replay.Saved) (rho : BLSScalar),
    let p := R.parameters k
    let d := s.range p
    let h := holderAt i p
    let g := holderAt j p
    let scan := Keyed.Selection.AtRow p d n s.hash k (R.policy p) z.1.1.log u
    z.1.1 = ⟨p,d,k,ledger h g e f,(some a.reply,some b.reply),[a,b],fun _ => none⟩ ∧
    issue p k (R.policy p) h.raw h.point e = some a ∧
    issue p k (R.policy p) g.raw g.point f = some b ∧
    AlignedRow p d k (R.policy p) h a ∧ AlignedRow p d k (R.policy p) g b ∧
    n ∈ support (s.nonce p) ∧ z.1.2 = some (n,v) ∧ Passed v ∧
    z.2.1 = some u ∧ z.2.2 = 4 ∧ retain p d n s.hash v.1.2 = some u.1 ∧
    Replay.Accepted p d n s.hash k u.1 ∧
    (∀ y, scan y ↔ y = firstRow a b side) ∧
    Keyed.submit p d n s.hash u =
      some (.credential (choose (signedRow h a) (signedRow g b) side) rho)

omit [DecidableEq Address] in
theorem FirstMatch.implies (side : Bool) {z} (h : FirstMatch s R i j side z) :
    Complete z ∧ ReachedWith Passed z.1 := by
  obtain ⟨_,_,_,_,_,_,_,u,_,entry,_,_,_,_,_,shown,ok,saved,_,_,_,_,report⟩ := h
  refine ⟨⟨u,saved,fun off => ?_⟩,?_,?_⟩
  · simp [Keyed.submit,off] at report
  · rw [entry]
    rfl
  · rw [shown]
    exact ok

include admission

theorem first_iff (side : Bool) {z} (hz : z ∈ support (T side)) :
    FirstMatch s R i j side z ↔ Complete z := by
  refine ⟨fun h => (FirstMatch.implies s R i j side h).1,fun done => ?_⟩
  rw [sampleAudit_law,mem_support_bind_iff] at hz
  obtain ⟨k,_,hr⟩ := hz
  let p := R.parameters k
  let d := s.range p
  let h := holderAt i p
  let g := holderAt j p
  have cyc : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1) := R.cyclic
  obtain ⟨l,r⟩ := admission p (R.installed k)
  obtain ⟨e,f,a,b,n,v,u,ha,hb,left,right,hn,hv,hu,good,rfl⟩ :=
    audit_source p d s.hash cyc k (R.policy p) h g (s.nonce p) side (R.setup k) l r hr done
  obtain ⟨row,rho,report⟩ :=
    audit_first p d k (R.policy p) h g a b side left right n s.hash cyc hv hu good
  let w := choose (signedRow h a) (signedRow g b) side
  have ready : Ready p d w k := by
    cases side
    · exact left.valid
    · exact right.valid
  obtain ⟨draw,_,go,_,_,trial⟩ := audited_release p d n s.hash cyc w k ready hv hu
  have accept := Replay.three_pass p d n s.hash cyc w draw (fun _ => none)
    k (eligible p d w k draw ready go) _ trial
  have count := audited_count p d n s.hash cyc w k ready hv
  have read := (audited_reads p d n s.hash cyc w k ready hv).1
  rw [hu] at count read
  refine ⟨k,e,f,a,b,n,Privacy.scored p d n s.hash k v.1,u,rho,rfl,ha,hb,left,right,hn,rfl,
    audited_passed p d n s.hash cyc w k ready hv hu,hu,count,read,accept,?_,report⟩
  intro y
  exact ⟨fun hy => Keyed.Selection.unique _ _ _ _ _ _ _ _ _ _ hy row,fun hy => hy.symm ▸ row⟩

end DeviceBinding.SharpDate.Honest.Online.Common
