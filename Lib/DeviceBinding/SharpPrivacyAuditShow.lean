-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPrivacySameDate
import DeviceBinding.SharpCommonAuditProjection

/-! Common two-request enrollment on the same DATE value. The
audited one-show experiment hides the choice from the issuer after
forgetting the private replay report and its counter. Both ordered
attempts, front, refusals and cache stay in the issuer view. -/

namespace DeviceBinding.SharpDate.Privacy.SameDateShow
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec Honest Honest.Online
open Sampled (Scope)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {Raw : Type}
def auditObserve (z : Common.AuditView Raw) : IssuerView Raw := observe z.1

theorem audit_unpack (z : Common.AuditView Raw) : unpack (auditObserve z) = z.1 :=
  unpack_observe z.1

private theorem lift_rates (P : ProbComp (Common.AuditView Raw))
    (Q : ProbComp (Common.View Raw)) (law : Prod.fst <$> P =ᵈ Q)
    (rates : Pr{let z ← Q}[Common.ReachedWith (fun _ => True) z] = (1 - fee) ^ 2 ∧
             Pr{let z ← Q}[Common.ReachedWith Common.Passed z] = (1 - fee) ^ 4) :
    Pr{let z ← P}[Common.ReachedWith (fun _ => True) z.1] = (1 - fee) ^ 2 ∧
    Pr{let z ← P}[Common.ReachedWith Common.Passed z.1] = (1 - fee) ^ 4 := by
  have two := law.prEvent_eq (Common.ReachedWith (fun _ => True))
  have showOk := law.prEvent_eq (Common.ReachedWith Common.Passed)
  rw [prEvent_map] at two showOk
  exact ⟨two.trans rates.1,showOk.trans rates.2⟩

variable (b : Fixture.Basis) (s : Scope) [DecidableEq Address]
local notation "R" => PairTest.registration b
local notation "I" => PairTest.first b
local notation "J" => SameDate.other b
local notation "A" => Common.sampleAudit s R I J
local notation "K" => Common.auditAtKey s R I J
local notation "T" => Common.sampled s R I J
local notation "B" => Common.atKey s R I J
variable (hs : ∀ p, s.range p = Fixture.request)
    (empty : ∀ p, (PairTest.registration b).Installed p → s.prior p = fun _ => none)
include empty

theorem audit_at_key (k : BLSScalarˣ) (side : Bool) :
    Prod.fst <$> K side k =ᵈ B side k := by
  unfold Common.atKey
  dsimp only
  rw [empty _ ((R).installed k)]
  exact Common.auditReal_project ((R).parameters k) _ _ (R).cyclic k _ _ _ _ _

theorem audit_observer (side : Bool) :
    auditObserve <$> A side =ᵈ observe <$> T side := by
  have law := (Common.sampleAudit_project s R I J side empty).map observe
  rw [Functor.map_map] at law
  exact law

theorem audit_attempts (side : Bool) {y} (hy : y ∈ support (auditObserve <$> A side)) :
    ∃ (k : BLSScalarˣ) (e f : BLSScalar),
      y.1.params = (R).parameters k ∧ y.1.issuer = k ∧
      y.1.calls = [((b.g,1),e),(((2 : BLSScalar) • b.g,1),f)] ∧
      (y.1.replies,y.1.log) = SameDate.result b k e f ∧
      (y.1.replies.1 = none ∨ y.1.replies.2 = none →
        y.2.1 = none ∧ y.2.2 = y.1.initial) := by
  rw [support_eq_of_evalDistEq (audit_observer b s empty side)] at hy
  exact attempts b s side hy

include hs

theorem audit_sampled : auditObserve <$> A false =ᵈ auditObserve <$> A true :=
  (audit_observer b s empty false).trans
    ((sampled b s hs).trans (audit_observer b s empty true).symm)

theorem audit_fixed (k : BLSScalarˣ) :
    auditObserve <$> K false k =ᵈ auditObserve <$> K true k := by
  have law (side : Bool) : auditObserve <$> K side k =ᵈ observe <$> B side k := by
    have eq := (audit_at_key b s empty k side).map observe
    rw [Functor.map_map] at eq
    exact eq
  exact (law false).trans ((fixed b s hs k).trans (law true).symm)

theorem audit_sampled_rates (side : Bool) :
    Pr{let z ← A side}[Common.ReachedWith (fun _ => True) z.1] = (1 - fee) ^ 2 ∧
    Pr{let z ← A side}[Common.ReachedWith Common.Passed z.1] = (1 - fee) ^ 4 :=
  lift_rates _ _ (Common.sampleAudit_project s R I J side empty)
    (SameDate.rates b s hs side)

theorem audit_fixed_rates (k : BLSScalarˣ) (side : Bool) :
    Pr{let z ← K side k}[Common.ReachedWith (fun _ => True) z.1] = (1 - fee) ^ 2 ∧
    Pr{let z ← K side k}[Common.ReachedWith Common.Passed z.1] = (1 - fee) ^ 4 := by
  let p := (R).parameters k
  obtain ⟨left,right⟩ := SameDate.admitted b s hs p ((R).installed k)
  exact lift_rates _ _ (audit_at_key b s empty k side)
    (Common.live_rates p (s.range p) s.hash (R).cyclic k ((R).policy p)
      (Common.holderAt I p) (Common.holderAt J p) (s.nonce p) (s.prior p)
      ((R).setup k) left right side)

end DeviceBinding.SharpDate.Privacy.SameDateShow
