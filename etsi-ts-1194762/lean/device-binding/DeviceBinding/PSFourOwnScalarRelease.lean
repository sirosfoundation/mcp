-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnSendWords

/-! # Public release with the three wide scalar answers read from the live cache -/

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

local notation "J" => PSDate.Config.signer (PSDatePm.Config.toConfig (scalar p)) e base
local notation "C₃" => scalar p
variable (nonce : ProbComp PluginNonce) (direct : Bool)
abbrev ScalarRelease (GT : Type) := PS.Public BlsG2 6 × PluginNonce × Option (ScalarView GT)

/-- Preserve the actual PS, DATE and pseudonym proof, together with the
three scalar keys and their wide field replies. No challenge padding or
device data are exposed. A failed presentation has no released cache. -/
noncomputable def observeScalar (x : Visible p GT) : ScalarRelease GT :=
  (x.1,x.2.1,x.2.2.map (fun v =>
    (C₃).display e (v.1.scalar,fun i => (reads p e v.1 v.2 i.castSucc).1)))

noncomputable def released : ProbComp (ScalarRelease GT) :=
  observeScalar p e <$> (expose p d <$> live p d e base nonce direct)

noncomputable def readReturned (u : Transcript p d GT) : ScalarRelease GT :=
  (PS.publicKey p.base u.1.1.1,u.1.2.1,u.2.map (finalScalar p e))

theorem released_eq (salt : ∀ i ∈ support nonce, SaltBound p i) :
    released p d e base nonce direct = readReturned p d e <$> live p d e base nonce direct := by
  unfold released
  rw [Functor.map_map,map_eq_bind_pure_comp,map_eq_bind_pure_comp]
  apply bind_congr_of_forall_mem_support
  intro u hu
  by_cases hs : u.2 = none
  · simp [Function.comp_def,observeScalar,expose,readReturned,hs]
  obtain ⟨_,_,_,_,_,_,_,_,_,out,_,_,send,_,_,_,_,_,_,h,_⟩ :=
    ((liveFour p d e base nonce direct salt).2.1 u hu).mpr hs
  have eq : reads p e out.1 out.2.2 = out.2.1 := by
    funext j
    simp only [reads,h,Option.getD_some]
  simp only [Function.comp_apply,observeScalar,expose,readReturned,send,Option.map_some,eq]
  rfl

theorem released_law (salt : ∀ i ∈ support nonce, SaltBound p i) :
    released p d e base nonce direct =ᵈ (do
      let k ← (J).keyGen
      let v ← (J).draw k
      let i ← nonce
      let w := (C₃).toConfig.issuedHolder base (rawMessages d) k v
      let y ← tapes p direct >>= releaseBranch p d i e w
      pure (PS.publicKey p.base k,i,y)) := by
  rw [released_eq p d e base nonce direct salt]
  unfold live staged
  rw [draw_law]
  simp only [map_bind,bind_assoc,pure_bind,bind_map_left]
  refine EvalDistEq.bind_right _ fun k => ?_
  refine EvalDistEq.bind_right _ fun v => ?_
  refine EvalDistEq.bind_right _ fun i => ?_
  let w := (C₃).toConfig.issuedHolder base (rawMessages d) k v
  simp only [run,releaseBranch,bind_assoc,bind_map_left]
  refine EvalDistEq.bind_right _ fun t => ?_
  refine EvalDistEq.bind_right _ fun o => ?_
  erw [submit_eq p d i e w rfl o]
  simp only [map_eq_bind_pure_comp,bind_assoc]
  refine EvalDistEq.bind_right _ fun out => ?_
  cases out <;> exact EvalDistEq.rfl

end DeviceBinding.PSFour.Typed.Six
