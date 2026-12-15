-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourPriorVerified

/-! # One issuance and one public observer query program before the actual PS wallet -/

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
open PriorReplay
variable (old : Cache (PSFour.Address GT 6 6 0) (Reply 4))

open Socket.Credential.Session MeasureTheory OracleObservation

variable {State : Type}
    (observer : PS.Public BlsG2 6 →
      Program (PSFour.Address GT 6 6 0) (Reply 4) (PluginNonce × Bool × State))
    (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (m : ℕ) (bounded : ∀ key, IsQueryBoundP (observer key) (· matches .inr _) m)

abbrev BeforeWallet (GT State : Type) :=
  (PluginNonce × Bool × State) × Cache (PSFour.Address GT 6 6 0) (Reply 4)

abbrev Inspected (p : Provision) (GT State : Type) :=
  PS.Public BlsG2 6 × BeforeWallet GT State × WalletResult p GT

/-- The observer sees the issuer key and has access to the actual table.
Its returned nonce, policy, remaining state, and both full caches stay
visible, including on an honest mask, signing, or transfer failure. -/
noncomputable def issuedAfter : ProbComp (Inspected p GT State) := do
  let x ← issue p e base (rawMessages d)
  let pre ← (simulateQ roImpl (observer x.2.1.key)).run x.2.2.1
  let y ← (simulateQ roImpl (phase p d pre.1.1 e x.2.1 pre.1.2.1)).run pre.2
  pure (x.2.1.key,pre,y)

/-- One common simulator for every eligible enrolled device. -/
noncomputable def sampledAfter : ProbComp (Inspected p GT State) := do
  let pk ← (scalar p).toConfig.publicKeys
  let pre ← (simulateQ roImpl (observer pk)).run (fun _ => none)
  let y ← publicAfter p pre.1.1 e base pre.2 pre.1.2.1 pk
  pure (pk,pre,y)

omit [AddCommGroup GT] [Module BLSScalar GT] in
include bounded in
theorem observer_size (pk : PS.Public BlsG2 6) {pre : BeforeWallet GT State}
    (h : pre ∈ support ((simulateQ roImpl (observer pk)).run (fun _ => none))) :
    CacheSize pre.2 m := by
  have B : CacheSize (fun _ : H => (none : Option A)) 0 := ⟨[],le_rfl,by simp⟩
  have size := roImpl_size (observer pk) m 0 (fun _ => none)
    ((isQueryBoundP_congr_pred fun i => by cases i <;> rfl).mp (bounded pk)) B pre h
  simpa only [zero_add] using size

include gen bounded in
theorem issued_prior :
    tv (issuedAfter p d e base observer) (sampledAfter p e base observer) ≤ priorBudget m := by
  unfold issuedAfter sampledAfter
  let : MeasurableSpace (Inspected p GT State) := ⊤
  refine (measureETVDist_congr EvalDistEq.rfl
    ((publicKeys p d e base).symm.bind_left _)).trans_le ?_
  rw [bind_map_left,draw_law]
  simp only [bind_assoc,pure_bind]
  refine mix_tv _ _ _ fun k => ?_
  refine mix_tv _ _ _ fun v => ?_
  let pk := PS.publicKey p.base k
  let before := (simulateQ roImpl (observer pk)).run (fun _ => none)
  refine (weighted before before _ _ (fun _ => priorBudget m) ?_).trans ?_
  · intro pre hp
    have size := observer_size observer m bounded pk hp
    exact (postprocess (heldAfter p d pre.1.1 e base pre.2 pre.1.2.1 k v)
      (publicAfter p pre.1.1 e base pre.2 pre.1.2.1 pk)
      (fun z => pure (pk,pre,z))).trans
      (finite_after p d pre.1.1 e base pre.2 pre.1.2.1 k v gen m size)
  · rw [same,zero_add]
    exact average_le _ _ fun _ _ => le_rfl

include gen bounded in
theorem issued_prior_two (d' : {s : P256Scalar // s ≠ 0}) :
    tv (issuedAfter p d e base observer) (issuedAfter p d' e base observer) ≤
      2 * priorBudget m := by
  let : MeasurableSpace (Inspected p GT State) := ⊤
  rw [two_mul]
  exact (measureETVDist_triangle _ (sampledAfter p e base observer) _).trans (add_le_add
    (issued_prior p d e base observer gen m bounded)
    ((measureETVDist_comm _ _).trans_le (issued_prior p d' e base observer gen m bounded)))

theorem issued_prior_verified (result : Inspected p GT State)
    (hz : result ∈ support (issuedAfter p d e base observer)) :
    Extends result.2.2.2 result.2.1.2 ∧
    ∀ o a, result.2.2.1 = some (o,a) →
      Verifies p e (result.1,result.2.1.1.1,some (o,result.2.2.2)) ∧
      reads p e o result.2.2.2 = a := by
  simp only [issuedAfter,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
  obtain ⟨x,hx,pre,_,out,ho,rfl⟩ := hz
  obtain ⟨_,kept,good⟩ := prior_verified p d pre.1.1 e base pre.2 pre.1.2.1 x hx out ho
  refine ⟨kept,fun o a h => ?_⟩
  obtain ⟨ok,cells⟩ := good o a h
  have eq : reads p e o out.2 = a := by
    funext j
    simp only [reads,cells,Option.getD_some]
  have pk : x.2.1.key = PS.publicKey p.base x.1 := by
    rw [draw_law] at hx
    simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hx
    obtain ⟨_,_,_,_,rfl⟩ := hx
    rfl
  simp only [Verifies,pk,eq]
  exact ⟨⟨cells,ok⟩,trivial⟩

end DeviceBinding.PSFour.Typed.Six
