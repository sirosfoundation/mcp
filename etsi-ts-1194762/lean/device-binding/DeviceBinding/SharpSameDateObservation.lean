-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpSameDateRecovered
import DeviceBinding.SharpPrivacyAuditBit

/-! One presentation under either of two real credentials at one issuer.
The public test sees the signing history, nonce, preparation, packet,
verdict, cache and replay count. We can score privately whether the
reader's return actually explains the chosen row. -/

namespace DeviceBinding.SharpDate.Honest.Online.SameDate
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs good)
open ENNReal Session
set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


open Privacy.SameDateShow (display auditObserve IssuerView)

variable (b : Fixture.Basis) (s : Scope) [DecidableEq Address]
local notation "R" => Privacy.PairTest.registration b
local notation "I" => Privacy.PairTest.first b
local notation "T" => Common.sampleAudit s R I (other b)
variable (hs : ∀ p, s.range p = Fixture.request)
variable (empty : ∀ p, (Privacy.PairTest.registration b).Installed p → s.prior p = fun _ => none)

omit [DecidableEq Address] in
theorem Recovered.accepted (side : Bool) {z} (h : Recovered b s side z) :
    Common.ReachedWith Common.Passed z.1 := by
  obtain ⟨_,a,c,n,v,_,_,_,_,_,log,_,_,_,shown,passed,_⟩ := h
  exact ⟨by rw [log]; rfl,by rw [shown]; exact passed⟩

include hs

theorem private_bit (side : Bool) {z} (hz : z ∈ support (T side)) :
    (display z).2.2 = true ↔ Recovered b s side z :=
  (Privacy.SameDateShow.display_iff z).trans (recovered_iff b s hs side hz).symm

include empty

theorem selected_test (test : IssuerView ℕ → ℕ → Prop) :
    Pr{let z ← T false}[test (auditObserve z) z.2.2 ∧ Recovered b s false z] =
    Pr{let z ← T true}[test (auditObserve z) z.2.2 ∧ Recovered b s true z] := by
  let scored (u : IssuerView ℕ × ℕ × Bool) := test u.1 u.2.1 ∧ u.2.2 = true
  have eq (side : Bool) :
      Pr{let z ← T side}[test (auditObserve z) z.2.2 ∧ Recovered b s side z] =
      Pr{let u ← display <$> T side}[scored u] := by
    rw [prEvent_map]
    apply prEvent_congr_of_support
    intro z hz
    exact and_congr_right (fun _ => (private_bit b s hs side hz).symm)
  exact (eq false).trans (((Privacy.SameDateShow.issuer_bit b s hs empty).prEvent_eq scored).trans
    (eq true).symm)

theorem accepted_miss (side : Bool) :
    Pr{let z ← T side}[Common.ReachedWith Common.Passed z.1 ∧ ¬ Recovered b s side z] =
      (1 - fee) ^ 4 - (1 - fee) ^ 4 * Replay.HonestRun.hitRate := by
  have yes := (Privacy.SameDateShow.audit_sampled_rates b s hs empty side).2
  have both : Pr{let z ← T side}[Common.ReachedWith Common.Passed z.1 ∧ Recovered b s side z] =
      (1 - fee) ^ 4 * Replay.HonestRun.hitRate := by
    refine Eq.trans ?_ (recovered_rate b s hs side)
    exact prEvent_congr _ _ _ (fun z => ⟨And.right,fun hr => ⟨Recovered.accepted b s side hr,hr⟩⟩)
  have part := prEvent_eq_prEvent_and_add_prEvent_and_not (T side)
    (fun z => Common.ReachedWith Common.Passed z.1) (Recovered b s side)
  rw [← both,← yes,part,ENNReal.add_sub_cancel_left (prEvent_ne_top _)]

end DeviceBinding.SharpDate.Honest.Online.SameDate
