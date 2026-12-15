-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnVisible
import DeviceBinding.PSDatePmBoundAdaptive

/-! # The literal PS envelope and scalar projection -/

namespace DeviceBinding.PSFour.Typed.Six

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open G1 G2 SharedBitFSPrivacy SharedBitWirePrivacy OracleComp OracleSpec ENNReal
variable (p : Provision) (d : {s : P256Scalar // s ≠ 0})
    (n : PluginNonce) (r : Fin 6 → BLSScalar)
local notation "pts" => PS.commitments p.pg id (messages d) r
local notation "C" => localDevice (cfg := cfg) request domain pts p.pg 128 32 p.digest n
local notation "W" => deviceWitness (cfg := cfg) request domain p.pg 128 32 p.digest n (messages d) r d

open Star
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) [DecidableEq (PSFour.Address GT 6 6 0)]
local notation "A" => MixedChallenge Profile.sharedBit 4 cfg.reps cfg.bc
local notation "H" => PSFour.Address GT 6 6 0
local notation "S" => registered p
variable (after : PSDate.Holder 6 RawIssuerMessage → PluginNonce →
    OracleComp (ProverSpec (PSFour.Address GT 6 6 0)
      (MixedChallenge .sharedBit 4 cfg.reps cfg.bc)) (Setup.Packet (registered p)))
local notation "runPrefix" => HolderPorts.issuancePrefix S (rawMessages d) after e base

local notation "J" => PSDate.Config.signer (PSDatePm.Config.toConfig (scalar p)) e base
local notation "C₃" => scalar p
local notation "Oracle₃" => PSDatePm.Address GT 6 6 0
local notation "Cache₃" => PSDatePm.Config.Table GT 6 6 0
local notation "View₃" => PSDatePm.Config.View GT 6 6 0 1 RawIssuerMessage
open PSDatePm.BoundSession

def hashVector (v : Fin 6 → BlsG1) : BindingDigest := p.digest (bytes (envelope domain v))

def scalarRequest (key : PS.Public BlsG2 6) : Challenge 6 6 0 1 RawIssuerMessage :=
  ⟨scalar p,⟨key,Fin.elim0,n,p.pm.scopePoint⟩,hashVector p,p.cyclic⟩

omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem scalarEligible (sk : PS.Secret BLSScalar 6) (v : BLSScalarˣ) :
    Eligible e ((C₃).toConfig.issuedHolder base (rawMessages d) sk v)
      (scalarRequest p n (PS.publicKey p.base sk)) := by
  refine ⟨(C₃).issuedValid e base (rawMessages d) (ready p d) sk v,?_⟩
  change PSDatePm.Config.Request.mk (PS.publicKey p.base sk) (rawMessages d ∘ Fin.elim0)
    n ((C₃).polynomial (policy.encode ∘ rawMessages d)) = _
  rw [nym p d,show rawMessages d ∘ (Fin.elim0 : Fin 0 → Fin 6) =
    (Fin.elim0 : Fin 0 → RawIssuerMessage) from funext fun i => Fin.elim0 i]
  rfl

/- On the supplied live view these are exactly the three scalar reads and
responses, pointwise. This does not equate the laws after a device abort. -/
omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem scalar_inputs (w : PSDate.Holder 6 RawIssuerMessage) (record : w.record = rawMessages d)
    (t : (scalar p).Tape) (last : Cache Key A) (K : P256Point) (raw : ByteArray)
    (v : LocalReturn request domain cfg)
    (h : Supplied (cfg := cfg) request domain
      (PS.commitments p.pg id (messages d) t.two.opening) p.pg p.digest n last K raw v)
    (a : Fin 4 → A) :
    let tag := (C₃).onTape w (hashVector p) t
    (∀ i : Fin 3, (S).walletQueries e w n t p.cyclic
      v.msg v.head i.castSucc =
      Setup.translate ((C₃).queries e w n tag t p.cyclic i)) ∧
    ((S).walletPacket w n t p.cyclic v.msg v.head v.responses a).scalar =
      ((C₃).answer w n tag t p.cyclic (fun i => (a i.castSucc).1)).1 := by
  have eq : (S).digest (DeviceCanonicalCodecs.Stmt.decoded (S).codec v.msg).env =
      (C₃).onTape w (hashVector p) t := by
    change p.digest (DeviceCanonicalCodecs.Stmt.decoded (installed (reps := cfg.reps) request domain) v.msg).env =
      hashVector p (PS.commitments p.pg id (policy.encode ∘ w.record) t.two.opening)
    rw [h.2.2.2.1,record,show policy.encode ∘ rawMessages d = messages d from raw_encode d]
    rfl
  constructor
  · intro j
    simp only [Setup.walletQueries,Fin.lastCases_castSucc,eq]
    rfl
  · simp only [Setup.walletPacket,eq]
    rfl

end DeviceBinding.PSFour.Typed.Six
