-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPriorSource
import DeviceBinding.SharpPriorChoices
import DeviceBinding.SharpPriorFirstRow

/-! Recovery for the actual prior and selected credential. The first matching row uses the whole signed input. Completion itself guarantees freshness of the three presentation queries. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Prior
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs good)
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


open Privacy.SameDateShow (display auditObserve IssuerView)
open Eligibility (AdmittedWhenSignable BothSignable forced mass)
variable {Raw : Type} [DecidableEq Address] (s : Scope) (R : Registration Raw)
    (i j : Inputs Raw)
local notation "T" => sampleAudit s R i j
variable (ok : AdmittedWhenSignable R i j s)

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
    z.1.1 = ⟨p,d,k,ledger h g e f,(some a.reply,some b.reply),[a,b],s.prior p⟩ ∧
    issue p k (R.policy p) h.raw h.point e = some a ∧
    issue p k (R.policy p) g.raw g.point f = some b ∧
    AlignedRow p d k (R.policy p) h a ∧ AlignedRow p d k (R.policy p) g b ∧
    n ∈ support (s.nonce p) ∧ z.1.2 = some (n,v) ∧ Passed v ∧
    z.2.1 = some u ∧ z.2.2 = 4 ∧ retain p d n s.hash v.1.2 = some u.1 ∧
    Replay.Accepted p d n s.hash k u.1 ∧
    (∀ t, s.prior p (Replay.key p d n s.hash u.1.1 t) = none) ∧
    (∀ y, scan y ↔ y = firstRow a b side) ∧
    Keyed.submit p d n s.hash u =
      some (.credential (choose (signedRow h a) (signedRow g b) side) rho)

omit [DecidableEq Address] in
theorem FirstMatch.implies (side : Bool) {z} (h : FirstMatch s R i j side z) :
    Complete z ∧ ReachedWith Passed z.1 := by
  obtain ⟨_,_,_,_,_,_,_,u,_,entry,_,_,_,_,_,shown,ok,saved,_,_,_,_,_,report⟩ := h
  refine ⟨⟨u,saved,fun off => ?_⟩,?_,?_⟩
  · simp [Keyed.submit,off] at report
  · rw [entry]
    rfl
  · rw [shown]
    exact ok


include ok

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
  have can : BothSignable R i j p := by
    by_contra no
    have off := Privacy.SameDateShow.Prior.forced_zero p d s.hash cyc k (R.policy p)
      h g (s.nonce p) (s.prior p) side (forced p R i j k no) hr
    exact off.2.2.2.2 done
  obtain ⟨l,r⟩ := ok p (R.installed k) can
  obtain ⟨e,f,a,b,n,v,u,ha,hb,left,right,hn,hv,hu,good,rfl⟩ :=
    audit_source p d s.hash cyc k (R.policy p) h g (s.nonce p) (s.prior p) side
      (R.setup k) l r hr done
  obtain ⟨passed,count,read,accept,fresh,row,rho,report⟩ :=
    audit_first p d k (R.policy p) h g a b side left right n s.hash cyc (s.prior p) hv hu good
  refine ⟨k,e,f,a,b,n,Privacy.scored p d n s.hash k v.1,u,rho,rfl,ha,hb,left,right,hn,rfl,
    passed,hu,count,read,accept,fresh,?_,report⟩
  intro y
  exact ⟨fun hy => Keyed.Selection.unique _ _ _ _ _ _ _ _ _ _ hy row,fun hy => hy.symm ▸ row⟩

theorem bit (side : Bool) {z} (hz : z ∈ support (T side)) :
    (display z).2.2 = true ↔ FirstMatch s R i j side z :=
  (Privacy.SameDateShow.display_iff z).trans (first_iff s R i j ok side hz).symm

end DeviceBinding.SharpDate.Honest.Online.Common.Prior
