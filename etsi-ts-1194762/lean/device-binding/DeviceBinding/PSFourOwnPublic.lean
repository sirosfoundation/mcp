-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnProgram

/-! # The scalar wallet consumes a public four-coordinate device reply without the device key -/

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

abbrev ReplyAt (k : ℕ) := Output BlsG1 TomPoint Key cfg k (Reply k)
abbrev Data (p : Provision) := (scalar p).Tape × ReplyAt 4

def fixed {k : ℕ} (h : k = 4) (z : ReplyAt k) : ReplyAt 4 := h ▸ z
def resized {k : ℕ} (h : k = 4) (z : ReplyAt 4) : ReplyAt k := h.symm ▸ z
theorem resized_fixed {k : ℕ} (h : k = 4) (z : ReplyAt k) :
    resized h (fixed h z) = z := by subst k; rfl

/-- All the post-device client receives is the signed credential, its
own tape and the public device return with the four-coordinate table. -/
noncomputable def submit (w : PSDate.Holder 6 RawIssuerMessage)
    (o : Option (Data p)) : ProbComp (Option (Final p GT)) :=
  match o with
  | none => pure none
  | some (t,z) =>
    let points := PS.commitments p.pg id (policy.encode ∘ w.record) t.two.opening
    finishView p n e points w t (resized (count (cfg := cfg) request domain
      points p.pg 128 32 p.digest n) z)

def dataOf (v : Draw p d n) : Data p :=
  (v.1,fixed (count (cfg := cfg) request domain
    (PS.commitments p.pg id (messages d) v.1.two.opening) p.pg 128 32 p.digest n) v.2)

theorem submit_eq (w : PSDate.Holder 6 RawIssuerMessage) (record : w.record = rawMessages d)
    (o : Option (Draw p d n)) :
    submit p n e w (o.map (dataOf p d n)) = post p d n e w o := by
  rcases o with _|⟨t,z⟩
  · rfl
  · simp only [Option.map_some,dataOf,submit,post]
    rw [record,show policy.encode ∘ rawMessages d = messages d from raw_encode d]
    exact congrArg (finishView p n e (PS.commitments p.pg id (messages d) t.two.opening) w t)
      (resized_fixed (count (cfg := cfg) request domain
        (PS.commitments p.pg id (messages d) t.two.opening) p.pg 128 32 p.digest n) z)

end DeviceBinding.PSFour.Typed.Six
