-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnRead
import DeviceBinding.PSFourOwnJoint

/-! # Complete the four verifier reads from the returned device view -/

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

variable (points : Fin 6 → BlsG1)
local notation "localC" => localDevice (cfg := cfg) request domain points p.pg 128 32 p.digest n
local notation "width" => count (cfg := cfg) request domain points p.pg 128 32 p.digest n

/-- All device input to this step is the public tuple and the cache.
The credential holder supplies its own scalar tape and issued credential. -/
noncomputable def finishView (w : PSDate.Holder 6 RawIssuerMessage)
    (t : (scalar p).Tape)
    (z : Output BlsG1 TomPoint Key cfg (localC).stmt.commitments.length
      (Reply (localC).stmt.commitments.length)) : ProbComp (Option (Final p GT)) :=
  match recoverView request domain localC width z.view with
  | none => pure none
  | some v => some <$> finish p n e w t (widen (cfg := cfg) width z.cache)
      v.msg v.head v.responses

/-- The ordered commitments come from the actual signed record. -/
noncomputable def post (w : PSDate.Holder 6 RawIssuerMessage)
    (o : Option (Draw p d n)) : ProbComp (Option (Final p GT)) :=
  match o with
  | none => pure none
  | some ⟨t,z⟩ =>
    finishView p n e (PS.commitments p.pg id (messages d) t.two.opening) w t z

def Returned (x : Prefix GT) (t : (scalar p).Tape)
    (z : Attempt p d n t.two.opening) (packet : Option (Final p GT)) : Prop :=
  let v := t.two.opening
  let c := localDevice (cfg := cfg) request domain
    (PS.commitments p.pg id (messages d) v) p.pg 128 32 p.digest n
  let h := count (cfg := cfg) request domain
    (PS.commitments p.pg id (messages d) v) p.pg 128 32 p.digest n
  (scalar p).keep t.mask = true ∧
  ∃ U salt K tr body xs u, z.view = (U, some (salt,K,tr,body)) ∧ tr.selected = some xs ∧
    packet = some u ∧ x.2.2.2 = [rawMessages d] ∧ x.2.2.1 = (fun _ => none) ∧
    x.2.1.record = rawMessages d ∧
    Checked p n e (widen (cfg := cfg) h z.cache) x K (c.message U salt) u

def Good (x : Prefix GT) (o : Option (Draw p d n)) (packet : Option (Final p GT)) : Prop :=
  ∃ v, o = some v ∧ Returned p d n e x v.1 v.2 packet

end DeviceBinding.PSFour.Typed.Six
