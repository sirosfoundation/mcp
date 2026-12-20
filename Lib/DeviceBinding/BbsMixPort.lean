-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsShowResources
import Socket.Credential.MultiSharedPort

/-! The ordinary admission rule is distinct from the readiness conditions for honest enrollment. The point check uses public generators and domain only. -/
namespace DeviceBinding.BbsShows.Mixed
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal BbsVectorPrivacy
open TripleProfile TripleReplay BbsDatePm.Config
open DateComparison.Six (Record Challenge packed packed_injective)
open AnonymousEnrollment MultiUser Pair.Service
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (p : Parameters)

abbrev Reply := BlsG1 × BLSScalar

def good (m : Record) := (DatePm.Ordered.ps p).Ready m ∧ Bm p.gen p.domain m ≠ 0

abbrev interface (ok : Record → Prop) :=
  MultiUser.shared Addr FieldWord Nonce Submitted Reply DatePm.Example.policyOK ok

noncomputable def response (m : Record) (d : BLSScalar) :=
  checkedBbsSign p.gen p.domain p.x d m
noncomputable def sign (m : Record) := response p m <$> BbsDraw.exponents

noncomputable def showAt (m : Record) (r : Option Reply) (q : Nonce × Table) :=
  Exposure.serve (attempt e p m (r.getD (0,0)).1 (r.getD (0,0)).2) (some q.1) q.2
noncomputable def publicShow (front : Record → Nonce → Published) (pair : Sample)
    (m : Record) (q : Nonce × Table) :=
  Exposure.serve (fun i t => simulate e (front m i) pair t) (some q.1) q.2

noncomputable def front (m : Record) (i : Nonce) := published p i (m 0) (visibleNym p m)

theorem issued (m : Record) (hm : good p m) (r : Option Reply)
    (hr : r ∈ support (sign p m)) (ne : r ≠ none) (i : Nonce) :
    Ready p i m (r.getD (0,0)).1 (r.getD (0,0)).2 := by
  rw [sign,support_map] at hr
  obtain ⟨d,_,rfl⟩ := hr
  obtain ⟨⟨a,c⟩,ok⟩ := Option.ne_none_iff_exists'.mp ne
  rw [ok]
  have E : issue p m d = some (m,a,c) := by
    change (Prod.mk m <$> response p m d) = _
    rw [ok]; rfl
  exact (fromIssue p m hm.1 hm.2 d _ E).2.2 i

end DeviceBinding.BbsShows.Mixed
