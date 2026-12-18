-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpCommonDuplicateSupport
import DeviceBinding.SharpCommonAuditSource
import DeviceBinding.SharpCommonDuplicate

/-! A supported run with two distinct issuer replies for the same
enrollment. The second credential is presented and read exactly.
The matching scan on this very run uses the first row. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

variable {Raw : Type} (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (i : Holder Raw)
    (nonce : ProbComp PluginNonce) [DecidableEq Address]

theorem duplicate_record (setup : Setup p x) (ok : Cleared p d policy i) :
    ∃ z ∈ support (auditReal p d hash cyclic x policy i i nonce true),
      Complete z ∧ ∃ (a b : Entry Raw) (n : PluginNonce) (shown : Privacy.Full)
          (u : Replay.Saved) (rho : BLSScalar),
        z.1.1.log = [a,b] ∧ z.1.1.replies = (some a.reply,some b.reply) ∧
        a.input = b.input ∧ a.reply ≠ b.reply ∧
        n ∈ support nonce ∧ z.1.2 = some (n,shown) ∧ Passed shown ∧
        z.2.1 = some u ∧ z.2.2 = 4 ∧ u.2 ≠ none ∧
        retain p d n hash shown.1.2 = some u.1 ∧ Replay.Accepted p d n hash x u.1 ∧
        Keyed.submit p d n hash u = some (.credential (signedRow i b) rho) ∧
        Keyed.Selection.AtRow p d n hash x policy z.1.1.log u a ∧
        ¬ Keyed.Selection.AtRow p d n hash x policy z.1.1.log u b := by
  obtain ⟨z,hz,done,c,t,log,diff⟩ := duplicate_support p d hash cyclic x policy i nonce setup ok
  obtain ⟨e,f,a,b,n,v,u,_,_,left,right,hn,hv,hu,good,eq⟩ :=
    audit_source p d hash cyclic x policy i i nonce true setup ok ok hz done
  have ne : a.reply ≠ b.reply := by
    rw [eq] at log
    change [a,b] = [c,t] at log
    have same := List.cons.inj log
    rw [same.1,(List.cons.inj same.2).1]
    exact diff
  have same := Option.some.inj (left.requested.symm.trans right.requested)
  obtain ⟨pass,count,ret,row,rho,submit⟩ :=
    audit_duplicate p d x policy i i a b true left right n hash cyclic same hv hu good
  obtain ⟨r,_,go,_,_,hr⟩ :=
    audited_release p d n hash cyclic (signedRow i b) x right.valid hv hu
  have accepted := Replay.three_pass p d n hash cyclic (signedRow i b) r (fun _ => none)
    x (eligible p d _ x r right.valid go) _ hr
  refine ⟨z,hz,done,a,b,n,Privacy.scored p d n hash x v.1,u,rho,?_⟩
  rw [eq]
  refine ⟨rfl,rfl,same,ne,hn,rfl,pass,hu,count,good,ret,accepted,submit,row,?_⟩
  intro second
  exact ne (congrArg Entry.reply (Keyed.Selection.unique p d n hash x policy [a,b] u a b row second))

end DeviceBinding.SharpDate.Honest.Online.Common
