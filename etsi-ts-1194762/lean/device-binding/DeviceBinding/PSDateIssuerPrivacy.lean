-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.PSDateIssuerView

/-! # Exact public simulation after actual PS issuance

The simulator uses a public key drawn with the honest issuer law, the
displayed projection of the record and the public request. The secret
and signature are not simulator inputs. The observer retains the key,
sampled nonce, decorated response, both queries, verifier replies and
the entire table. This is the typed tagged-oracle game. -/

namespace DeviceBinding.PSDate.Config
open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {L N D : ℕ} {Msg GT Nonce : Type} (C : Config L N D Msg)
    [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))
    (M : Fin L → Msg) (pack : Nonce → PluginNonce)
    (digest : BindingDigest) (tape : C.Tape)

local notation "H" => Address GT L N D
local notation "Out" => BbsDate.Decorated (Packet L N D Msg)
local notation "X" => C.pair e
local notation "J" => C.signer e base


local notation "A" => C.issueAndPresent e cyclic M pack digest tape
variable [DecidableEq (Address GT L N D)] [SampleableType Nonce]
    (adm : C.admits M)
    (lo : C.date.lo ≤ (C.encode (M (C.pos C.date.position))).val)
    (hi : (C.encode (M (C.pos C.date.position))).val ≤ C.date.hi)


local notation "Transcript" => View GT L N D Msg


local notation "Observation" => IssuedView GT L N D Msg Nonce

noncomputable def playIssued : ProbComp Observation := do
  let t ← C.tapes
  C.observe e <$> (X).onlineOriginal J (C.issueAndPresent e cyclic M pack digest t)

noncomputable def simulateIssued (pk : PS.Public BlsG2 L) (shown : Fin D → Msg)
    (n : Nonce) : ProbComp Observation :=
  presentView pk n <$> C.tableSim e cyclic base.val ⟨pk,shown,pack n,digest⟩

noncomputable def publicKeys : ProbComp (PS.Public BlsG2 L) :=
  PS.publicKey C.base <$> ($ᵗ (PS.Secret BLSScalar L))

include adm lo hi in
theorem issued_observation :
    C.playIssued e base cyclic M pack digest =ᵈ
      (do
        let k ← (J).keyGen
        let v ← (J).draw k
        let n ← $ᵗ Nonce
        let w := C.issuedHolder base M k v
        presentView w.key n <$>
          C.twoRead e cyclic w (pack n) digest (fun _ => none)) := by
  unfold playIssued
  simp_rw [C.fixed_issuer_view e base cyclic M pack digest _ adm lo hi]
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun k => ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun v => ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun n => ?_
  rw [twoRead,map_bind]

include adm lo hi in
theorem issued_privacy (gen : Function.Surjective fun a : BLSScalar => a • base.val) :
    C.playIssued e base cyclic M pack digest =ᵈ
      (do
        let pk ← C.publicKeys
        let n ← $ᵗ Nonce
        C.simulateIssued e base cyclic pack digest pk (M ∘ C.rev) n) := by
  refine (C.issued_observation e base cyclic M pack digest adm lo hi).trans ?_
  rw [publicKeys,bind_map_left]
  refine EvalDistEq.bind_right _ fun k => ?_
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const ((J).draw k) _)
  refine EvalDistEq.bind_right _ fun v => ?_
  refine EvalDistEq.bind_right _ fun n => ?_
  let w := C.issuedHolder base M k v
  have ok : C.Valid w e := C.issuedValid e base M lo hi k v
  exact (C.table_privacy e cyclic w (pack n) digest base.val gen ok).map (presentView w.key n)

end DeviceBinding.PSDate.Config
