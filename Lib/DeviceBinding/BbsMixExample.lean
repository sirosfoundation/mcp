-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsMixPort

/-! The six-field policy admits an honest request using the ordered overlapping positions. The signer may still refuse any individual draw. -/
namespace DeviceBinding.BbsShows.Mixed
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal BbsVectorPrivacy
open TripleProfile TripleReplay BbsDatePm.Config
open DateComparison.Six (Record Challenge packed packed_injective)
open AnonymousEnrollment MultiUser Pair.Service
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


theorem liveDraw (p : Parameters) :
    ∃ m : Record, m 2 ≠ m 1 ∧ m 1 = 1 ∧ DatePm.Example.policyOK m ∧ good p m ∧
      ∃ r, some r ∈ support (sign p m) := by
  obtain ⟨m,_,_,diff,one,ok,_,_,_,nz,_⟩ := DatePm.Ordered.feasible p (DateComparison.Six.nonce 0)
  have ex : ∃ d ∈ support BbsDraw.exponents, response p m d ≠ none := by
    by_contra! h
    have H := BbsDraw.refused p.gen p.domain p.x m p.x_ne nz
    have L : Pr{let e ← BbsDraw.exponents}[checkedBbsSign p.gen p.domain p.x e m = none] = 1 :=
      (prEvent_eq_one_iff _ _).mpr h
    rw [L] at H
    have lt : 2 / (blsOrder : ℝ≥0∞) < 1 := by
      rw [ENNReal.div_lt_iff (by norm_num [blsOrder]) (Or.inl (ENNReal.natCast_ne_top _)),one_mul]
      exact_mod_cast (show 2 < blsOrder by decide)
    exact (ne_of_lt lt) H.symm
  obtain ⟨d,hd,ne⟩ := ex
  obtain ⟨r,hr⟩ := Option.ne_none_iff_exists'.mp ne
  exact ⟨m,diff,one,ok.admits,⟨ok,nz⟩,r,by rw [sign,support_map]; exact ⟨d,hd,hr⟩⟩

end DeviceBinding.BbsShows.Mixed
