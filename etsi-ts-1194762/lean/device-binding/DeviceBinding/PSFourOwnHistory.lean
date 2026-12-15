-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnSessions
import DeviceBinding.PSFourOwnIssuer
import Socket.Credential.IndependentProduct

/-! # Public issuer and whole scalar history after live PS issuance -/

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

open Socket.Credential.Session
variable [DecidableEq (PSDatePm.Address GT 6 6 0)] {State : Type}
local notation "Rounds" => List (Round State (PSDatePm.Address GT 6 6 0) FieldWord PluginNonce (Option (PSDatePm.Config.View GT 6 6 0 1 RawIssuerMessage)))

open MeasureTheory
local notation "Pk" => PS.Public BlsG2 6
local notation "Log" => History State Cache₃ PluginNonce (Option View₃)
variable (rs : List (Round State (PSDatePm.Address GT 6 6 0) FieldWord PluginNonce
     (Option (PSDatePm.Config.View GT 6 6 0 1 RawIssuerMessage))))
    (init : PS.Public BlsG2 6 → State)
    (start : PS.Public BlsG2 6 → PSDatePm.Config.Table GT 6 6 0)

noncomputable def playScalar (w : PSDate.Holder 6 RawIssuerMessage) :
    ProbComp (Pk × Log) :=
  Prod.mk w.key <$> Session.run (scalarReal p e w) (rs.map Round.step)
    (init w.key) (start w.key)

noncomputable def simScalar (pk : Pk) : ProbComp (Pk × Log) :=
  Prod.mk pk <$> Session.run (scalarSimulator p e base pk) (rs.map Round.step)
    (init pk) (start pk)

noncomputable def issuedHistory : ProbComp (Pk × Log) :=
  issue p e base (rawMessages d) >>= fun x => playScalar p e rs init start x.2.1

noncomputable def publicHistory : ProbComp (Pk × Log) :=
  (C₃).toConfig.publicKeys >>= simScalar p e base rs init start

theorem issuedSimulation (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (m q : ℕ) (ht : ∀ pk, CacheSize (start pk) m) (cap : ∀ a ∈ rs, a.queries ≤ q) :
    tv (issuedHistory p d e base rs init start) (publicHistory p e base rs init start) ≤
      allowance rs.length m q := by
  let : MeasurableSpace (Pk × Log) := ⊤
  let cost := allowance rs.length m q
  let sim := simScalar p e base rs init start
  have E := (publicKeys p d e base).bind_left sim
  rw [bind_map_left] at E
  refine Eq.trans_le (measureETVDist_congr EvalDistEq.rfl E.symm) ?_
  unfold issuedHistory
  refine (weighted _ _ _ _ (fun _ => cost) ?_).trans ?_
  · intro x hx
    rw [draw_law] at hx
    simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hx
    obtain ⟨sk,_,v,_,rfl⟩ := hx
    let pk := PS.publicKey p.base sk
    exact (Independent.distance_map (Prod.mk pk) _ _).trans
      (scalarAdaptive p d e base gen sk v rs (init pk) (start pk) m q (ht pk) cap)
  · rw [same,zero_add]
    exact average_le _ _ fun _ _ => le_rfl

end DeviceBinding.PSFour.Typed.Six
