-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DatePmSharedDisjoint

/-! # Exact three-slot view after a successful BBS reply

The input record to the simulator contains only the disclosure.
The public pseudonym and issuer-linked auxiliary point pair are
provided separately. Both typed mask policies retain all aborts. -/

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
  (aux : IssuerSample BlsG1)

noncomputable def afterPublic (show0 : BLSScalar) (ny : BlsG1) : ProbComp Data := do
  let nonce ← draw
  let c := bbs p nonce
  Prod.mk nonce <$> c.simulator (single p nonce (stripped show0) (digest nonce))
    (by decide) direct aux ny empty

theorem afterLaw (ready : (ps p).Ready M) (num : Bm p.gen p.domain M ≠ 0)
    (ht : aux.Valid p.x) (a : BlsG1) (e : BLSScalar) (ne : e ≠ 0)
    (sig : SigEq p.gen p.domain p.x M a e) :
    afterSign p M draw digest direct a e =ᵈ
      afterPublic p draw digest direct aux (M 0) ((ps p).polynomial M) := by
  unfold afterSign afterPublic
  refine EvalDistEq.bind_right draw fun nonce => ?_
  let c := bbs p nonce
  let s := single p nonce M (digest nonce)
  let w := witness p nonce M a e
  have clear : c.Covers s empty ∅ := by
    rintro (t|⟨j,t⟩) _ ha
    · contradiction
    · fin_cases j <;> contradiction
  have good := eligible p nonce M (digest nonce) a e ready ne num sig
  have seed := valid p nonce M (digest nonce) a e ready
  have h := c.privacy s w (by decide) direct p.x good seed aux ht empty clear
  rw [Finset.card_empty,Nat.cast_zero,ENNReal.zero_div] at h
  have eq := Session.eq_of_zero h
  unfold c s w at eq
  rw [publicInitial,same_nym] at eq
  exact eq.map (Prod.mk nonce)

end DeviceBinding.DatePm.Disjoint
