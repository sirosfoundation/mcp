-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnFinish
import DeviceBinding.NativeRootExecution
import DeviceBinding.PSFourOwnDraw

/-! # One actual four-limb PS invocation on the retained shared-bit oracle -/

namespace DeviceBinding.PSFour.Typed.Six

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 540000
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

open NativeRootClient
abbrev PSPart (GT : Type) := PSDate.Core 6 6 0 × PSDate.First GT 6 0

def asFour {k : ℕ} {Y : Type} (eq : k = 4)
    (q : OracleComp (ProverSpec (PSFour.Address GT 6 6 0) (Reply k)) Y) :
    OracleComp (ProverSpec (PSFour.Address GT 6 6 0) (Reply 4)) Y := eq ▸ q

omit [DecidableEq (PSFour.Address GT 6 6 0)] [AddCommGroup GT] [Module BLSScalar GT] in
theorem asFour_calls {k : ℕ} {Y : Type} (eq : k = 4)
    (q : OracleComp (ProverSpec (PSFour.Address GT 6 6 0) (Reply k)) Y) (m : ℕ)
    (ok : IsQueryBoundP q (· matches .inr _) m) :
    IsQueryBoundP (asFour eq q) (· matches .inr _) m := by
  subst k
  exact ok

omit [AddCommGroup GT] [Module BLSScalar GT] in
theorem asFour_empty {k : ℕ} {Y : Type} (eq : k = 4)
    (q : OracleComp (ProverSpec (PSFour.Address GT 6 6 0) (Reply k)) Y)
    (draw : ProbComp (Y × Cache Key (Reply k)))
    (law : (simulateQ roImpl q).run (fun _ => none) =
      (fun z => (z.1,Sum.elim (fun _ => none) z.2)) <$> draw) :
    (simulateQ roImpl (asFour eq q)).run (fun _ => none) =
      (fun z => (z.1,carry (GT := GT) (widen (cfg := cfg) eq z.2))) <$> draw := by
  subst k
  change (simulateQ roImpl q).run (fun _ => none) = _
  rw [law]
  have hw (u : Cache Key (Reply 4)) : widen (cfg := cfg) (rfl : 4 = 4) u = u := by
    funext j
    unfold widen
    cases u j <;> rfl
  simp only [hw,carry]

local notation "width" => DeviceBinding.PSFour.Typed.count (cfg := cfg) request domain pts p.pg 128 32 p.digest n
local notation "enc" => mixedEncoder registeredDevicePointEncoding
local notation "read" => fun a : Reply (C).stmt.commitments.length => Prod.snd (Prod.snd a)

noncomputable def deviceCall :
    OracleComp (ProverSpec H A) (Report BlsG1 TomPoint Key (Reply (C).stmt.commitments.length)
      (C).stmt.commitments.length) :=
  asFour width (program C enc (read) W (PSPart GT))

omit [DecidableEq (PSFour.Address GT 6 6 0)] [AddCommGroup GT] [Module BLSScalar GT] in
theorem deviceCalls :
    IsQueryBoundP (deviceCall (GT := GT) p d n r) (· matches .inr _) 32 := by
  apply asFour_calls
  exact (isQueryBoundP_congr_pred fun i => by cases i <;> rfl).mp
    (budget (X := PSPart GT) C enc (read) W)

omit [AddCommGroup GT] [Module BLSScalar GT] in
theorem deviceCall_empty :
    (simulateQ roImpl (deviceCall (GT := GT) p d n r)).run (fun _ => none) =
      (fun z => ((z.view,z.entered),carry (GT := GT) (widen (cfg := cfg) width z.cache))) <$>
        device p d n r := by
  let draw := (fun z : Attempt p d n r => ((z.view,z.entered),z.cache)) <$> device p d n r
  have law := asFour_empty (GT := GT) width (program C enc (read) W (PSPart GT)) draw
  have eq := execution (X := PSPart GT) C enc (read) W (fun _ => none)
  simp only [draw,Functor.map_map] at law
  exact law eq

end DeviceBinding.PSFour.Typed.Six
