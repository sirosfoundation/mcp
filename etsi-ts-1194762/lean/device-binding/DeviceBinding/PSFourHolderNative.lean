-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourHolderPorts

/-! # The three native local checks suffice under the PS holder's own context

The typed construction takes its own configured codec, point readers,
nonce and message, with no BBS data. No byte-level framing theorem
or claim that a new context preserves the old local proofs is assumed. -/

namespace DeviceBinding.PSFour

open Star Socket Socket.Credential AcceptedTranscript AcceptedTranscript.G2

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000

variable {L N D k limbs : ℕ} {Msg Tom GT : Type} {cfg : TransferConfig}
variable (S : Setup L N D k limbs Msg Tom cfg)

namespace HolderPorts

variable {S} (v : HolderPorts S) (w : PSDate.Holder L Msg)
    (r : Fin N → BLSScalar) (ρ : BLSScalarˣ) (t : BLSScalar)
    (mask : PS.Secrets BLSScalar L N)
    [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    {profile : Profile}

local notation "msg" => (S.C.encode ∘ w.record)
local notation "pts" => PS.blind w.signature (ρ : BLSScalar) t
local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc

noncomputable def dateInput : DateRangePortStatement :=
  let m := DeviceCanonicalCodecs.Stmt.decoded S.codec v.message
  ⟨m.coreCommitments S.C.date.position,S.digest m.env,v.nonce⟩

noncomputable def pmInput : PolynomialPseudonymPortStatement k :=
  let m := DeviceCanonicalCodecs.Stmt.decoded S.codec v.message
  ⟨m.coreCommitments ∘ S.C.pm.positions,v.nym,S.digest m.env,v.nonce⟩

variable [AddCommGroup Tom] [Module TomScalar Tom]
  (a : Fin 4 → MixedChallenge profile limbs cfg.reps cfg.bc)

local notation "u" => answer v w r ρ t mask (Prod.fst (a 0))

structure LocalChecks : Prop where
  nonce : S.readNonce v.message = some v.nonce.val
  date : (S.C.date.fs S.C.pg).accepts v.dateInput v.dateProof (bbsScalarView (a 1).1) = true
  pm : (S.C.pm.fs S.C.pg).accepts v.pmInput v.pmProof (bbsScalarView (a 2).1) = true
  device : (S.codec.compactFS (profile := profile) S.order S.messageHash S.C.pg S.G S.H).accepts
    v.message ⟨v.first,v.response,a 3⟩ (a 3) = true

theorem verify
    (cred : PS.verify e S.C.base w.key msg w.signature)
    (checks : v.LocalChecks a) :
    (S.setting e).accepts (u,a) a = true := by
  rw [StarSetting.accepts,Bool.and_eq_true]
  refine ⟨(S.coherent _).mpr (v.consistent w r ρ t mask checks.nonce _),
    List.all_eq_true.mpr (fun i _ => ?_)⟩
  fin_cases i
  · refine (mixedScalar_accepts (S.C.family.verifier e) (v.statement w)
      (u).scalar.auth (a 0)).trans ?_
    have nz : (u).scalar.auth.points.1 ≠ 0 :=
      (PS.blind_correct e S.C.base cred ρ.ne_zero t).1
    rw [CompactFS.accepts,Bool.and_eq_true]
    exact ⟨decide_eq_true nz,decide_eq_true (scalarAnswer_val (a 0).1)⟩
  · exact (mixedScalar_accepts (S.C.date.fs S.C.pg) v.dateInput v.dateProof (a 1)).trans checks.date
  · exact (mixedScalar_accepts (S.C.pm.fs S.C.pg) v.pmInput v.pmProof (a 2)).trans checks.pm
  · exact checks.device

end HolderPorts
end DeviceBinding.PSFour
