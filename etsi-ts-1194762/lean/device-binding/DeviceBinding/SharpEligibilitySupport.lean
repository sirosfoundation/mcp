-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpEligibilityKeys
import DeviceBinding.SharpCommonForcedStop
import DeviceBinding.SharpCommonFirstMatch
import DeviceBinding.SharpCommonAuditCost

/-! A sampled key needs the two wallet hypotheses only if both requests
are signable at that installation. Otherwise both signing calls still
run, but the audit has neither a presentation nor a replay. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Eligibility
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
open Privacy.Sampled (Scope Inputs good)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {Raw : Type} [DecidableEq Address] (s : Scope) (R : Registration Raw)
    (i j : Inputs Raw)

private theorem match_at_key (k : BLSScalarˣ) (side : Bool)
    (l : good s R i (R.parameters k)) (r : good s R j (R.parameters k))
    {z} (hr : z ∈ support (auditAtKey s R i j side k)) (done : Complete z) :
    FirstMatch s R i j side z := by
  let p := R.parameters k
  let d := s.range p
  let h := holderAt i p
  let g := holderAt j p
  have cyc : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1) := R.cyclic
  obtain ⟨e,f,a,b,n,v,u,ha,hb,left,right,hn,hv,hu,got,rfl⟩ :=
    audit_source p d s.hash cyc k (R.policy p) h g (s.nonce p) side (R.setup k) l r hr done
  obtain ⟨row,rho,report⟩ :=
    audit_first p d k (R.policy p) h g a b side left right n s.hash cyc hv hu got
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

variable (ok : AdmittedWhenSignable R i j s) (side : Bool)
include ok
local notation "A" => sampleAudit s R i j side

theorem supported {z} (hz : z ∈ support A) :
    (FirstMatch s R i j side z ↔ Complete z) ∧
    (z.2.2 = 4 ↔ ReachedWith Passed z.1) ∧
    (z.2.2 = 0 ↔ ¬ ReachedWith Passed z.1) := by
  rw [sampleAudit_law,mem_support_bind_iff] at hz
  obtain ⟨k,_,hr⟩ := hz
  let p := R.parameters k
  refine ⟨⟨fun m => (FirstMatch.implies s R i j side m).1,?_⟩,?_⟩
  · intro done
    by_cases yes : BothSignable R i j p
    · obtain ⟨l,r⟩ := ok p (R.installed k) yes
      exact match_at_key s R i j k side l r hr done
    · have off := forced_stop p (s.range p) s.hash R.cyclic k (R.policy p)
        (holderAt i p) (holderAt j p) (s.nonce p) side (forced p R i j k yes) hr
      simp [Complete,off.2.2.1] at done
  · by_cases yes : BothSignable R i j p
    · obtain ⟨l,r⟩ := ok p (R.installed k) yes
      obtain ⟨on,off⟩ := auditReal_count p (s.range p) s.hash R.cyclic k (R.policy p)
        (holderAt i p) (holderAt j p) (s.nonce p) side (R.setup k) l r hr
      by_cases pass : ReachedWith Passed z.1
      · simp [pass,on pass]
      · simp [pass,off pass]
    · have off := forced_stop p (s.range p) s.hash R.cyclic k (R.policy p)
        (holderAt i p) (holderAt j p) (s.nonce p) side (forced p R i j k yes) hr
      simp [ReachedWith,off.1,off.2.2.2]

theorem mean :
    completeRuns A (fun z => z.2.2) = 4 * Pr{let z ← A}[ReachedWith Passed z.1] := by
  refine average_four A _ (fun z => ReachedWith Passed z.1) ?_
  intro z hz
  obtain ⟨_,yes,no⟩ := supported s R i j ok side hz
  exact ⟨yes.mpr,no.mpr⟩

end DeviceBinding.SharpDate.Honest.Online.Common.Eligibility
