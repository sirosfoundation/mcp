-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpCommonSameHolder
import DeviceBinding.SharpCommonTwoRequests

/-! A test where equality of the holder points is insufficient for
matching. The actual issuer signs 1 and 2 for the same holder. A completed
audit of the second wallet selects the second row. The deliberately
related generators in this test give no hardness guarantee. -/

namespace DeviceBinding.SharpDate.Honest.Online.SameHolder
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs good)
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


open Privacy.SameDateShow (display)
variable (b : Fixture.Basis) (hash : Digest) (nonce : Parameters → ProbComp PluginNonce)
    [DecidableEq Address]
local notation "R" => Privacy.PairTest.registration b
local notation "I" => Privacy.PairTest.first b
local notation "S" => Common.Test.scope hash nonce (fun _ _ => none)
local notation "T" => Common.sampleAudit S R I (other b)

/-- A score on the same ledger as the presentation. -/
def Second (z : Common.AuditView ℕ) : Prop :=
  ∃ (k : BLSScalarˣ) (a c : Entry ℕ) (n : PluginNonce) (v : Privacy.Full)
      (u : Replay.Saved) (rho : BLSScalar),
    let p := (R).parameters k
    let scan := Keyed.Selection.AtRow p Fixture.request n hash k ((R).policy p) z.1.1.log u
    z.1.1.params = p ∧ z.1.1.issuer = k ∧ z.1.1.log = [a,c] ∧
    z.1.1.replies = (some a.reply,some c.reply) ∧
    a.input = (b.g,1) ∧ c.input = (b.g,2) ∧
    z.1.2 = some (n,v) ∧ Common.Passed v ∧ z.2.1 = some u ∧
    retain p Fixture.request n hash v.1.2 = some u.1 ∧
    Replay.Accepted p Fixture.request n hash k u.1 ∧
    scan c ∧ ¬ scan a ∧
    Keyed.submit p Fixture.request n hash u =
      some (.credential (Common.signedRow (Common.holderAt (other b) p) c) rho)

theorem second_iff {z} (hz : z ∈ support (T true)) :
    Second b hash z ↔ Common.Complete z := by
  constructor
  · rintro ⟨_,_,_,_,_,u,_,_,_,_,_,_,_,_,_,saved,_,_,_,_,report⟩
    refine ⟨u,saved,fun off => ?_⟩
    simp [Keyed.submit,off] at report
  · intro done
    have result := (Common.first_iff S R I (other b) (admitted b S (fun _ => rfl)) true hz).mpr done
    obtain ⟨k,e,f,a,c,n,v,u,rho,entry,ha,hc,_,_,_,shown,passed,saved,_,read,accept,row,report⟩ := result
    obtain ⟨first,last⟩ := issued b k e f (a := a) (c := c) ha hc
    have diff : a.input ≠ c.input := by
      intro eq
      exact (by decide : (1 : BLSScalar) ≠ 2) (congrArg Prod.snd (first.symm.trans (eq.trans last)))
    have scan := Common.firstRow_selected a c true diff
    refine ⟨k,a,c,n,v,u,rho,congrArg Common.Evidence.params entry,
      congrArg Common.Evidence.issuer entry,congrArg Common.Evidence.log entry,
      congrArg Common.Evidence.replies entry,first,last,shown,passed,saved,read,accept,
      (row c).mpr scan.symm,?_,report⟩
    exact fun h => diff (congrArg Entry.input (((row a).mp h).trans scan))

theorem second_test :
    (display <$> T false =ᵈ display <$> T true) ∧
    Pr{let z ← T true}[Second b hash z] = (1 - fee) ^ 4 * Replay.HonestRun.hitRate ∧
    ∃ z ∈ support (T true), Second b hash z := by
  have ok := admitted b S (fun _ => rfl)
  have both := Common.two_requests S R I (other b) ok (fun _ _ => rfl)
  refine ⟨both.2.1,?_,?_⟩
  · refine Eq.trans ?_ (Common.sampleAudit_rate S R I (other b) ok true)
    exact prEvent_congr_of_support _ _ _ (fun z hz => second_iff b hash nonce hz)
  · obtain ⟨z,hz,found⟩ := (both.2.2 true).2.2.2.2.2.2.2.2
    exact ⟨z,hz,(second_iff b hash nonce hz).mpr
      (Common.FirstMatch.implies S R I (other b) true found).1⟩

end DeviceBinding.SharpDate.Honest.Online.SameHolder
