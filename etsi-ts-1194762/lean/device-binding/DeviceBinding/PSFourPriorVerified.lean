-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourPriorWallet

/-! # Every supported wallet release still has all four correct answers

A warmer initial table restricts possible executions. Each supported
warm path is also feasible with fewer prior cells, with the same output
and every cell it then needs available at the same value.
-/

namespace DeviceBinding.PriorReplay

open Socket Socket.OracleObservation OracleComp OracleSpec
variable {K V Y : Type} [DecidableEq K] [SampleableType V]

private theorem colder_step (key : K) (cold warm : Cache K V)
    (sub : Extends warm cold) (a : V) (last : Cache K V)
    (h : (a,last) ∈ support ((roStep key).run warm)) :
    ∃ c, (a,c) ∈ support ((roStep key).run cold) ∧ Extends last c := by
  cases hc : cold key with
  | some v =>
    rw [Derived.roStep_run_cached _ _ (sub key v hc),support_pure,Set.mem_singleton_iff] at h
    cases h
    refine ⟨cold,?_,sub⟩
    rw [Derived.roStep_run_cached _ _ hc]
    simp
  | none =>
    rw [roStep_run_fresh _ _ hc]
    refine ⟨Function.update cold key (some a),?_,?_⟩
    · rw [support_map]
      exact ⟨a,by simp,rfl⟩
    have read : last key = some a := by
      cases hw : warm key with
      | none =>
        rw [roStep_run_fresh _ _ hw,support_map] at h
        obtain ⟨v,_,eq⟩ := h
        cases eq
        exact Function.update_self ..
      | some v =>
        rw [Derived.roStep_run_cached _ _ hw,support_pure,Set.mem_singleton_iff] at h
        cases h
        exact hw
    intro k b hb
    by_cases e : k = key
    · subst k
      simp only [Function.update_self,Option.some.injEq] at hb
      exact hb ▸ read
    · rw [Function.update_of_ne e] at hb
      have supported : (a,last) ∈ support ((simulateQ roImpl (Socket.Credential.WordReader.ask key)).run warm) := by
        simpa only [Socket.Credential.WordReader.ask,simulateQ_spec_query,roImpl] using h
      exact (supported_fixed _ _ last a supported).1 k b (sub k b hb)

theorem colder (p : Program K V Y) (cold warm : Cache K V)
    (sub : Extends warm cold) (out : Y) (last : Cache K V)
    (h : (out,last) ∈ support ((simulateQ roImpl p).run warm)) :
    ∃ c, (out,c) ∈ support ((simulateQ roImpl p).run cold) ∧ Extends last c := by
  induction p using OracleComp.inductionOn generalizing cold warm with
  | pure y =>
    simp only [simulateQ_pure,StateT.run_pure,support_pure,Set.mem_singleton_iff] at h
    cases h
    exact ⟨cold,by simp,sub⟩
  | query_bind t next ih =>
    simp only [simulateQ_bind,simulateQ_spec_query,StateT.run_bind,mem_support_bind_iff] at h ⊢
    obtain ⟨⟨a,last'⟩,ha,more⟩ := h
    cases t with
    | inl n =>
      simp only [roImpl,StateT.run_lift,mem_support_bind_iff,support_pure,
        Set.mem_singleton_iff] at ha
      obtain ⟨b,hb,eq⟩ := ha
      cases eq
      obtain ⟨c,hc,final⟩ := ih a cold warm sub more
      exact ⟨c,⟨(a,cold),by
        simp only [roImpl,StateT.run_lift,mem_support_bind_iff,support_pure,Set.mem_singleton_iff]
        exact ⟨a,hb,rfl⟩,hc⟩,final⟩
    | inr key =>
      obtain ⟨b,hb,later⟩ := colder_step key cold warm sub a last' ha
      obtain ⟨c,hc,final⟩ := ih a b last' later more
      exact ⟨c,⟨(a,b),hb,hc⟩,final⟩

end DeviceBinding.PriorReplay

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
open PriorReplay OracleObservation
variable (old : Cache (PSFour.Address GT 6 6 0) (Reply 4)) (direct : Bool)
    (x : Prefix GT) (hx : x ∈ support (issue p e base (rawMessages d)))
local notation "client" => phase p d n e (Prod.fst (Prod.snd x)) direct

include hx in
/-- On every outcome the old table survives. A packet, when present,
passes all four checks with the exact current answers. -/
theorem prior_verified (z : WalletResult p GT)
    (hz : z ∈ support ((simulateQ roImpl client).run old)) :
    x.2.2.2 = [rawMessages d] ∧ Extends z.2 old ∧
    ∀ o a, z.1 = some (o,a) →
      (S).AcceptsPacket (profile := .sharedBit) e Subtype.val (x.1,x.2.2.2,n,o,a) ∧
      ∀ j, z.2 ((S).keys e o j) = some (a j) := by
  obtain ⟨empty,issued,_⟩ := issued_inputs p d e base x hx
  refine ⟨issued,(supported_fixed client old z.2 z.1 hz).1,fun o a ho => ?_⟩
  have cold : Extends old x.2.2.1 := by rw [empty]; intro i u h; cases h
  obtain ⟨c,hc,retained⟩ := colder client _ _ cold z.1 z.2 hz
  obtain ⟨ok,cache⟩ := phase_support p d n e base direct x hx _ hc o a ho
  exact ⟨ok,fun i => retained _ _ (cache i)⟩

end DeviceBinding.PSFour.Typed.Six
