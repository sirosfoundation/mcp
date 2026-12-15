-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DatePmAfterDisjoint
import DeviceBinding.BbsDrawVisible

/-! # The whole typed BBS view from public inputs and an auxiliary pair

A refusal is distinct from a later wallet abort. The observation
retains the nonce and the complete three-tag cache on every successful
issuance. Neither the issuance record nor the signature is public.
The comparison of two records has no auxiliary-sample premise. -/

namespace DeviceBinding.DatePm.Disjoint
open AcceptedTranscript AcceptedTranscript.FourWallet Socket Socket.Credential Star
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
open AnonymousEnrollment
variable (p : Parameters) (n : Nonce)

open AcceptedTranscript.G2 BbsVectorPrivacy
open OracleComp OracleSpec ENNReal
open BbsDatePm.Config (empty)
variable (M : Fin 6 → BLSScalar) (draw : ProbComp Nonce)
  (digest : Nonce → BindingDigest) (direct : Bool)

structure Published where
  config : Nonce → BbsDatePm.Config 6 3 2 BLSScalar
  frames : ∀ i, (config i).toConfig.Single 5
  nym : BlsG1

noncomputable def publish (show0 : BLSScalar) (ny : BlsG1) : Published :=
  ⟨bbs p,fun i => single p i (stripped show0) (digest i),ny⟩

noncomputable def simulate (pub : Published) (aux : IssuerSample BlsG1) :
    ProbComp (Option Data) :=
  BbsDraw.model (do
    let i ← draw
    Prod.mk i <$> (pub.config i).simulator (pub.frames i)
      (by decide) direct aux pub.nym empty)

noncomputable def observation :=
  BbsDraw.observe <$> firstAttempt p M draw digest direct

theorem issuedLaw (ready : (ps p).Ready M) (num : Bm p.gen p.domain M ≠ 0)
    (aux : IssuerSample BlsG1) (ht : aux.Valid p.x) :
    observation p M draw digest direct =ᵈ
      simulate draw direct (publish p digest (M 0) ((ps p).polynomial M)) aux :=
  BbsDraw.visible p.gen p.domain p.x M (afterSign p M draw digest direct)
    p.x_ne num (afterPublic p draw digest direct aux (M 0) ((ps p).polynomial M))
    (afterLaw p M draw digest direct aux ready num ht)

theorem issuedTwo (ready : (ps p).Ready M) (num : Bm p.gen p.domain M ≠ 0)
    (V : Fin 6 → BLSScalar) (rv : (ps p).Ready V) (nv : Bm p.gen p.domain V ≠ 0)
    (disclosure : M 0 = V 0) (nym : (ps p).polynomial M = (ps p).polynomial V) :
    observation p M draw digest direct =ᵈ observation p V draw digest direct := by
  let aux : IssuerSample BlsG1 := ⟨⟨Bm p.gen p.domain M,num⟩,p.x • Bm p.gen p.domain M⟩
  have a := issuedLaw p M draw digest direct ready num aux rfl
  rw [disclosure,nym] at a
  exact a.trans (issuedLaw p V draw digest direct rv nv aux rfl).symm

end DeviceBinding.DatePm.Disjoint
