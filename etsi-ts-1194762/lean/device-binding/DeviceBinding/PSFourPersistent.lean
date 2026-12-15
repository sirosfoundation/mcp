-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourPriorIssued

/-! # Full shared-bit PS wallets on a single mixed logical table -/

namespace DeviceBinding.PSFour.Typed.Six.Persistent

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open CanonicalFourSlot
open OracleComp OracleSpec ENNReal Session MeasureTheory OracleObservation

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (p : Provision) (d : {s : P256Scalar // s ≠ 0})
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) [DecidableEq (PSFour.Address GT 6 6 0)]
    (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (k : PS.Secret BLSScalar 6) (v : BLSScalarˣ) {State : Type}

local notation "H" => PSFour.Address GT 6 6 0
local notation "Table" => Cache H (Reply 4)
local notation "Y" => Option (ReadPacket p)
local notation "R" => PluginNonce × Bool
local notation "P" => PS.publicKey p.base k
local notation "holder" => PSDate.Config.issuedHolder (PSDatePm.Config.toConfig (scalar p)) base (rawMessages d) k v

/-- The issued holder is fixed across all calls. Every call draws its
own opening and mask tape and invokes the unmodified four-entry phase.
Nonce and sampler selection come from the observer, with no freshness
or distinctness restriction. The output retains the cache even on abort. -/
noncomputable def held (w : PSDate.Holder 6 RawIssuerMessage) : Kernel R Table Y :=
  fun i c => (simulateQ roImpl (phase p d i.1 e w i.2)).run c

/-- The public kernel has the same registration and verifier inputs.
It has no input containing the issuance draw, device secret or signature. -/
noncomputable def sample (key : PS.Public BlsG2 6) : Kernel R Table Y :=
  fun i c => publicAfter p i.1 e base c i.2 key

abbrev Observer (p : Provision) (GT State : Type) :=
  Round State (PSFour.Address GT 6 6 0) (Reply 4) (PluginNonce × Bool) (Option (ReadPacket p))

abbrev Transcript (p : Provision) (GT State : Type) :=
  History State (Cache (PSFour.Address GT 6 6 0) (Reply 4)) (PluginNonce × Bool)
    (Option (ReadPacket p))

local notation "real" => held p d e holder
local notation "ideal" => sample p e base P

variable (rs : List (Observer p GT State)) (s : State)
    (start : Cache (PSFour.Address GT 6 6 0) (Reply 4))
    (m : ℕ) (size : CacheSize start m)

omit [AddCommGroup GT] [Module BLSScalar GT] in
theorem all_choices (f : Kernel R Table Y) :
    OnPath f (fun _ _ => True) (rs.map Round.step) s start := by
  induction rs generalizing s start with
  | nil => trivial
  | cons a rest ih =>
    intro i _
    exact ⟨trivial,fun _ _ => ih _ _⟩

/-- Both the observer and the honest wallet keep all prior answers,
including cells from failed attempts. -/
theorem kept {z : Transcript p GT State}
    (h : z ∈ support (Session.run real (rs.map Round.step) s start)) :
    Follows (fun a b => Extends b a) start z.1 z.2.2 := by
  exact Session.consistent real (fun i c _ hz =>
    (heldAfter_extends p d i.1 e base c i.2 k v hz).1) rs s start h

theorem kept_sim (pk : PS.Public BlsG2 6) {z : Transcript p GT State}
    (h : z ∈ support (Session.run (sample p e base pk) (rs.map Round.step) s start)) :
    Follows (fun a b => Extends b a) start z.1 z.2.2 := by
  exact Session.consistent (sample p e base pk) (fun i c _ hz =>
    publicAfter_extends p i.1 e base c i.2 pk hz) rs s start h

include gen size in
/-- Orient the hybrid so the expected future budget is calculated on
the actual wallet path. The growth estimate therefore needs only the
real phase's 36 logical calls. -/
theorem schedule_bound :
    tv (Session.run real (rs.map Round.step) s start)
      (Session.run ideal (rs.map Round.step) s start) ≤
        schedule priorBudget 36 rs m := by
  let : MeasurableSpace (Transcript p GT State) := ⊤
  rw [tv,measureETVDist_comm]
  refine oracle_bound ideal real (fun _ => True) priorBudget 36 ?_ ?_ rs s start m size
    (all_choices p rs s start _)
  · intro i _ c n hn
    let : MeasurableSpace (WalletResult p GT) := ⊤
    rw [tv,measureETVDist_comm]
    exact finite_after p d i.1 e base c i.2 k v gen n hn
  · intro i _ c n hn z hz
    exact (heldAfter_extends p d i.1 e base c i.2 k v hz).2 n hn

include gen size in
/-- One adaptive follow-up. The second program sees the first
post-wallet cache and the updated observer state, even on failure. -/
theorem follow_up (first next : Observer p GT State) :
    tv (Session.run real [first.step,next.step] s start)
      (Session.run ideal [first.step,next.step] s start) ≤
        priorBudget (m + first.queries) +
        priorBudget (m + first.queries + 36 + next.queries) := by
  simpa only [List.map_cons,List.map_nil,schedule,add_zero] using
    schedule_bound p d e base gen k v [first,next] s start m size

end DeviceBinding.PSFour.Typed.Six.Persistent
