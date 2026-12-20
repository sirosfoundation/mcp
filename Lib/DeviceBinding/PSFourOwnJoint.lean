-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnHolder
import DeviceBinding.PSFourOwnDraw

/-! # The unfiltered PS signing, nonce and device experiment

The holder obtains its only credential via live issuance. Fresh nonce
and presentation coins follow issuance. A successful device run makes a
common set of inputs available on every total extension of its cache.
The stage bound includes both kinds of stop and all prior reads. -/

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

def Joined (x : Prefix GT) (t : (scalar p).Tape)
    (z : Attempt p d n t.two.opening) : Prop :=
  let v := t.two.opening
  let c := localDevice (cfg := cfg) request domain
    (PS.commitments p.pg id (messages d) v) p.pg 128 32 p.digest n
  let h := count (cfg := cfg) request domain
    (PS.commitments p.pg id (messages d) v) p.pg 128 32 p.digest n
  (scalar p).keep t.mask = true ∧
  ∃ U salt K tr body xs, z.view = (U, some (salt,K,tr,body)) ∧ tr.selected = some xs ∧
    Complete p d n e x t (widen (cfg := cfg) h z.cache) K (c.message U salt)

def Usable (x : Prefix GT) (o : Option (Draw p d n)) : Prop :=
  ∃ v, o = some v ∧ Joined p d n e x v.1 v.2

theorem joined (x : Prefix GT) (hx : x ∈ support runPrefix)
    {o : Option (Draw p d n)} (hr : Released p d n o) :
    Usable p d n e x o := by
  obtain ⟨⟨t,z⟩,rfl,keep,U,salt,K,tr,body,xs,h,hx',given⟩ := hr
  exact ⟨⟨t,z⟩,rfl,keep,U,salt,K,tr,body,xs,h,hx',
    complete_of_device p d n e base after x hx t keep _ K _ given⟩

abbrev Test (GT : Type) := Prefix GT × (Σ i, Option (Draw p d i))
variable (nonce : ProbComp PluginNonce) (direct : Bool)
noncomputable def test : ProbComp (Test p d GT) :=
  runPrefix >>= fun x =>
  nonce >>= fun i =>
  (fun o => (x,⟨i,o⟩)) <$> run p d i direct

theorem unavailable (salt : ∀ i ∈ support nonce, SaltBound p i) :
    Pr{let v ← test p d e base after nonce direct}[¬ Usable p d v.2.1 e v.1 v.2.2] ≤
      maskCost direct + 3 * (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  unfold test
  apply Socket.prEvent_bind_le_of_support
  intro x hx
  apply Socket.prEvent_bind_le_of_support
  intro i hi
  erw [prEvent_map]
  apply le_trans _ (missing_le p d i direct (salt i hi))
  apply prEvent_mono
  intro o fail came
  exact fail (joined p d i e base after x hx came)

end DeviceBinding.PSFour.Typed.Six
