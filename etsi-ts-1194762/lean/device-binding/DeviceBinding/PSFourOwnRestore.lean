-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnLastRead
import DeviceBinding.PSFourOwnFinishTriple

/-! # Rebuild the four native fields from scalar data and the device return -/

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

local notation "C₃" => scalar p
variable (w : PSDate.Holder 6 RawIssuerMessage) (t : (scalar p).Tape)
    (last : Cache Key (MixedChallenge .sharedBit 4 cfg.reps cfg.bc))
    (v : LocalReturn request domain cfg)
abbrev Pad := DeviceAnswer .sharedBit 4 cfg.reps cfg.bc

noncomputable def restoreMixed (s : ScalarView GT) (u₀ u₁ u₂ : Pad) :
    ProbComp (Final p GT) := do
  let (a,c) ← lastRead (Setup.translate ∘ s.2)
    (.inr ((S).codec.mixedHashIn v.msg v.head)) (carry last)
    (s.1.2 0,u₀) (s.1.2 1,u₁) (s.1.2 2,u₂)
  pure (⟨s.1.1,v.msg,v.head,v.responses⟩,a,c)

/-- An exact factorization on the original device support. The code
reassembling the transcript does not use a witness, signature or log. -/
theorem finish_restore (cl : Clean last) (K : P256Point) (raw : ByteArray)
    (rec₁ : w.record = rawMessages d)
    (given : Supplied (cfg := cfg) request domain
      (PS.commitments p.pg id (messages d) t.two.opening) p.pg p.digest n last K raw v) :
    finish p n e w t last v.msg v.head v.responses = (do
      let x ← $ᵗ A
      let y ← $ᵗ A
      let z ← $ᵗ A
      restoreMixed p last v (triple p n e w t x.1 y.1 z.1) x.2 y.2 z.2) := by
  let q := (S).walletQueries e w n t p.cyclic v.msg v.head
  obtain ⟨c₁,c₂,d₁,d₂,d₃⟩ := predicate_addresses p n e w t last v.msg v.head cl
  have E := first_three_cache q (carry last) rfl c₁ c₂ d₁ d₂ d₃
  unfold finish
  rw [E]
  simp only [bind_assoc]
  refine bind_congr_of_forall_mem_support _ fun x _ => ?_
  refine bind_congr_of_forall_mem_support _ fun y _ => ?_
  refine bind_congr_of_forall_mem_support _ fun z _ => ?_
  let s := triple p n e w t x.1 y.1 z.1
  have addr : (fun i : Fin 3 => q i.castSucc) = Setup.translate ∘ s.2 :=
    funext ((scalar_inputs p d n e w rec₁ t last K raw v given (fun _ => x)).1)
  rw [addr]
  simp only [lastRead,restoreMixed,bind_assoc,pure_bind]
  refine bind_congr_of_forall_mem_support _ fun u _ => ?_
  let a : Fin 4 → A := Fin.cons x (Fin.cons y (Fin.cons z u.1))
  have packets := (scalar_inputs p d n e w rec₁ t last K raw v given a).2
  have vals : (fun i : Fin 3 => (a i.castSucc).1) =
      PSDatePm.Config.words x.1 y.1 z.1 := by
    funext i
    fin_cases i <;> rfl
  rw [vals] at packets
  exact congrArg (fun o => (pure ((⟨o,v.msg,v.head,v.responses⟩ : (S).Packet),a,u.2) :
    ProbComp (Final p GT))) packets

end DeviceBinding.PSFour.Typed.Six
