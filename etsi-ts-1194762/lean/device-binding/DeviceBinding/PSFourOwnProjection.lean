-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnTailCall
import DeviceBinding.PSFourOwnMarker
import Socket.Credential.WalletCheckpoint

/-! # Export the actual wallet cache before reading the sentinel -/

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

open Decoration
variable (dummy : (registered p).Packet)
    (wallet : OracleComp (ProverSpec (PSFour.Address GT 6 6 0) (Reply 4)) (Option (ReadPacket p)))

def fill (raw : Option (ReadPacket p)) : (S).Packet :=
  (raw.map Prod.fst).getD (sentinel p n dummy)

def totalWallet : OracleComp (ProverSpec H A) (S).Packet :=
  fill p n dummy <$> wallet

omit [DecidableEq (PSFour.Address GT 6 6 0)] [AddCommGroup GT] [Module BLSScalar GT] in
theorem total_calls (ok : IsQueryBoundP wallet (· matches .inr _) 36) :
    IsQueryBoundP (totalWallet p n dummy wallet) (· matches .inr _) 36 := by
  rw [totalWallet,isQueryBoundP_map_iff]
  exact ok

abbrev Step (p : Provision) (GT : Type) :=
  Checkpoint (PSFour.Address GT 6 6 0) (Reply 4) (registered p).Packet 4

def decode (z : Step p GT) : Option ((S).Packet) × Cache H A :=
  ((unmark p n (z.1.1,z.2.1)).map Prod.fst,z.1.2)

def saved (v : Option (ReadPacket p) × Cache H A) :
    Option ((S).Packet) × Cache H A := (v.1.map Prod.fst,v.2)

variable (start : Cache (PSFour.Address GT 6 6 0) (Reply 4))
local notation "client" => totalWallet p n dummy wallet

/-- On abort retain the exact cache before the mandatory verifier reads.
The sentinel has no effect on the table exported by this projection. -/
theorem restore_cache
    (valid : ∀ z ∈ support ((simulateQ roImpl wallet).run start),
      ∀ o a, z.1 = some (o,a) → o.scalar.nonce.val = n.val) :
    decode p n <$> checkpoint ((S).keys e) client start =ᵈ
      saved p <$> (simulateQ roImpl wallet).run start := by
  let erase := fun z : (S).Packet × Cache H A =>
    ((if publishable p n z.1 then some z.1 else none),z.2)
  have f : (decode p n : Step p GT → _) = erase ∘ Prod.fst := by
    funext z
    simp only [decode,unmark,erase,Function.comp_apply]
    split <;> rfl
  rw [f]
  have law : erase <$> (Prod.fst <$> checkpoint ((S).keys e) client start) =ᵈ
      erase <$> (simulateQ roImpl client).run start :=
    EvalDistEq.map (before_check ((S).keys e) client start) erase
  suffices eq : erase <$> (simulateQ roImpl client).run start =
      saved p <$> (simulateQ roImpl wallet).run start by
    rw [← eq]
    simpa only [Functor.map_map,Function.comp_def] using law
  rw [totalWallet,simulateQ_map,StateT.run_map,Functor.map_map]
  rw [map_eq_bind_pure_comp,map_eq_bind_pure_comp]
  refine bind_congr_of_forall_mem_support _ fun z hz => ?_
  rcases z with ⟨_|⟨o,a⟩,c⟩
  · simp [saved,erase,fill,publishable,sentinel,other_ne]
  · have h := valid _ hz o a rfl
    simp [saved,erase,fill,publishable,h]

end DeviceBinding.PSFour.Typed.Six
