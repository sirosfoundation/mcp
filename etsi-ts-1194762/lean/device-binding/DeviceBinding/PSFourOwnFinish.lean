-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnHolder

/-! # The real challenge reads on the retained cache

The public completion program takes the returned message, first
message and responses. It uses no issuer or device secret. The
canonical reader's earlier cache entries are copied on the right tag.
Every supported return has all four native verifier cells in its
final table, including the original device address. -/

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

def carry (last : Cache Key A) : Cache H A :=
  Sum.elim (fun _ => none) last

variable (w : PSDate.Holder 6 RawIssuerMessage) (t : (registered p).C.Tape)
    (last : Cache Key (MixedChallenge .sharedBit 4 cfg.reps cfg.bc))
    (s : (registered p).codec.Stmt) (f : (registered p).codec.First)
    (z : DeviceResponses 4 cfg.reps)

local notation "ask" => Setup.walletQueries S e w n t (Provision.cyclic p) s f

abbrev Final (p : Provision) (GT : Type) := (registered p).Packet × (Fin 4 → A) × Cache (PSFour.Address GT 6 6 0) A

noncomputable def finish : ProbComp (Final p GT) := do
  let (a,c) ← (simulateQ Socket.roImpl (WordReader.collect (R := A) ask)).run (carry last)
  pure ((registered p).walletPacket w n t p.cyclic s f z a,a,c)

def Checked (x : Prefix GT) (K : P256Point) (raw : ByteArray) (u : Final p GT) : Prop :=
  u.1.message.val = raw ∧ ((S).codec.nativeFirst u.1.message u.1.first).noncePoint = K ∧
  (S).AcceptsPacket e Subtype.val (x.1,x.2.2.2,n,u.1,u.2.1) ∧
  (∀ i, u.2.2 ((S).keys e u.1 i) = some (u.2.1 i)) ∧
  ∀ i v, last i = some v → u.2.2 (.inr i) = some v

theorem finish_verified (x : Prefix GT) (K : P256Point) (raw : ByteArray)
    (ok : Complete p d n e x t last K raw) :
    x.2.2.2 = [rawMessages d] ∧ x.2.2.1 = (fun _ => none) ∧ x.2.1.record = rawMessages d ∧
    ∃ (s : (S).codec.Stmt) (f : (S).codec.First) (z : DeviceResponses 4 cfg.reps),
      ∀ u ∈ support (finish p n e x.2.1 t last s f z : ProbComp (Final p GT)), Checked p n e last x K raw u := by
  obtain ⟨hl,he,hm,s,f,z,hmsg,hK,rule⟩ := ok
  refine ⟨hl,he,hm,s,f,z,?_⟩
  intro u hu
  unfold finish at hu
  erw [mem_support_bind_iff] at hu
  obtain ⟨⟨a,c⟩,draw,hu⟩ := hu
  erw [support_pure,Set.mem_singleton_iff] at hu
  subst u
  let q := (S).walletQueries e x.2.1 n t p.cyclic s f
  obtain ⟨reads,old⟩ := WordReader.collect_run_support q (carry last) draw
  change ∀ i, c (q i) = some (a i) at reads
  have preserve : ∀ i v, last i = some v → c (.inr i) = some v :=
    fun i v eq => old (.inr i) v eq
  let table : H → A := fun i => (c i).getD (a 0)
  have extend : ∀ i v, last i = some v → table (.inr i) = v := by
    intro i v h
    simp only [table,preserve i v h,Option.getD_some]
  have answer : table ∘ q = a := by
    funext j
    simp only [Function.comp_apply,table,reads,Option.getD_some]
  have pass := rule table extend
  dsimp only at pass
  rw [show table ∘ (S).walletQueries e x.2.1 n t p.cyclic s f = a from answer] at pass
  refine ⟨hmsg,hK,pass.1,fun i => ?_,preserve⟩
  exact (congrArg c (pass.2 i)).trans (reads i)

end DeviceBinding.PSFour.Typed.Six
