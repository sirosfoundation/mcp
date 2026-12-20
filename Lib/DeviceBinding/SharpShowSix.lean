-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpAfterShows
import DeviceBinding.SharpSixHolder
import DeviceBinding.TripleProfile

/-! The same DATE and polynomial ports, reading 1 and [2,1]. For this typed example the registered issuer context and predicate scope are included when rehashing each fresh commitment vector. -/

namespace DeviceBinding.DateComparison.Six.Sharp
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket SharpVec SharpVec.Honest SharpVec.Honest.Online SharpVec.WithPm
open Socket.Credential OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable (p : Parameters) (u : BLSScalarˣ) (M : Record)
local notation "C" => install p u
local notation "F" => DatePm.Example.pmPort p

def withFamily : Digest 6 2 1 := fun q n _ =>
  digestAt p.digest (q.domain ++ TripleProfile.scope p) n

theorem seeds : AdmitsSeeds C F policy := by
  intro m h ok
  have E : m 1 ≠ 0 ∧ m 2 ≠ 0 := of_decide_eq_true ok
  exact DatePm.Ordered.seeds m E

theorem ready (r : (DatePm.Ordered.ps p).Ready M) :
    Admissible C policy M (publicHolder p M) (holder p M) ∧
    Show.Extra C F (policy.encode ∘ M) :=
  ⟨⟨decide_eq_true r.admits,scalar p M,rfl,numerator_ne p M u,r.lo,r.hi⟩,
    ⟨DatePm.Ordered.seeds M r.admits,r.count,r.op,r.bp,r.nz,r.diff⟩⟩

theorem nonempty :
    ∃ m : Record, m 2 ≠ m 1 ∧ m 1 = 1 ∧ (DatePm.Ordered.ps p).Ready m ∧
      Bm p.gen p.domain m ≠ 0 ∧
      Admissible C policy m (publicHolder p m) (holder p m) ∧
      Show.Extra C F (policy.encode ∘ m) := by
  obtain ⟨m,_,_,diff,one,r,_,_,_,nz,_⟩ := DatePm.Ordered.feasible p (nonce 0)
  exact ⟨m,diff,one,r,nz,ready p u m r⟩

theorem positions :
    (C).layout.pos (C).date.position = 1 ∧
    (C).layout.pos ∘ (F).positions = ![2,1] ∧
    (C).date = (DatePm.Ordered.ps p).date ∧
    (F) = (DatePm.Ordered.ps p).pm ∧
    (C).bases.issuerBase ≠ (C).bases.holderBase ∧
    ∀ n seen v, withFamily p C n seen v =
      digestAt p.digest (context (C).issuer ++ TripleProfile.scope p) n v :=
  ⟨rfl,(DatePm.Ordered.layout p (nonce 0)).2.2.1,rfl,rfl,(key_context p u).2.2,fun _ _ _ => rfl⟩

end DeviceBinding.DateComparison.Six.Sharp
