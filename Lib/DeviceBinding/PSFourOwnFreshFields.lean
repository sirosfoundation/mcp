-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnClean
import DeviceBinding.PSFourOwnPredicates
import DeviceBinding.PSFourOwnTwoReplies

/-! # Marginal of the native DATE and PM fields in a completed live invocation -/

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
local notation "tag" => PSDatePm.Config.onTape (scalar p) w (hashVector p) t

/-- Only the native predicate replies enter the DATE and PM proof fields. -/
noncomputable def freshFields : ProbComp PredicateView := do
  let x ← $ᵗ A
  let y ← $ᵗ A
  pure (renderPredicates p n w t tag (PSDatePm.Config.words x.1 x.1 y.1))

def fields (u : Final p GT) := predicates u.1.scalar

theorem finish_fields (cl : Clean last) (K : P256Point) (raw : ByteArray)
    (rec₁ : w.record = rawMessages d)
    (given : Supplied (cfg := cfg) request domain
      (PS.commitments p.pg id (messages d) t.two.opening) p.pg p.digest n last K raw v) :
    (fields p (GT := GT)) <$> finish p n e w t last v.msg v.head v.responses =ᵈ
      freshFields p n w t := by
  let q := (S).walletQueries e w n t p.cyclic v.msg v.head
  have eq : (S).digest (DeviceCanonicalCodecs.Stmt.decoded (S).codec v.msg).env = tag := by
    change p.digest (DeviceCanonicalCodecs.Stmt.decoded (installed (reps := cfg.reps) request domain) v.msg).env =
      hashVector p (PS.commitments p.pg id (policy.encode ∘ w.record) t.two.opening)
    rw [given.2.2.2.1,rec₁,show policy.encode ∘ rawMessages d = messages d from raw_encode d]
    rfl
  obtain ⟨c₁,c₂,d₁,d₂,d₃⟩ := predicate_addresses p n e w t last v.msg v.head cl
  have marg := two_middle q (carry last) (fun x y =>
    renderPredicates p n w t tag (PSDatePm.Config.words x.1 x.1 y.1)) c₁ c₂ d₁ d₂ d₃
  unfold finish
  rw [map_bind]
  refine EvalDistEq.trans ?_ marg
  rw [map_eq_bind_pure_comp]
  refine EvalDistEq.bind_right _ fun z => ?_
  rw [map_pure]
  change pure (predicates ((C₃).answer w n
    ((S).digest (DeviceCanonicalCodecs.Stmt.decoded (S).codec v.msg).env) t p.cyclic
    (fun i => (z.1 i.castSucc).1)).1) =ᵈ _
  rw [eq,predicates_eq]
  exact EvalDistEq.rfl

end DeviceBinding.PSFour.Typed.Six
