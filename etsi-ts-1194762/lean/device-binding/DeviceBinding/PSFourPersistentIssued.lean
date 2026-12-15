-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourPersistentCost
import DeviceBinding.PSFourOwnSelection

/-! # One stateful PS issuance followed by the full adaptive wallet history -/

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

local notation "C₃" => scalar p
local notation "J" => PSDate.Config.signer (PSDatePm.Config.toConfig (scalar p)) e base
local notation "X" => Setup.pair (profile := Profile.sharedBit) (registered p) e

variable (choose : PickDevice)
    (plan : PS.Public BlsG2 6 → List (Observer p GT State))
    (initial : PS.Public BlsG2 6 → State)

local notation "steps" => fun key => List.map Round.step (plan key)

abbrev Visible (p : Provision) (GT State : Type) :=
  PS.Public BlsG2 6 × Transcript p GT State

/-- Sample the issuer once, choose the nonzero device secret from the
public key and obtain a fresh signature from the issuer. All presentation
rounds use that same holder. The public schedule and initial observer state
depend on the public key only. Every individual observer program can
use the previous state and current cache and make adaptive oracle calls. -/
noncomputable def issued : ProbComp (Visible p GT State) := do
  let k ← (J).keyGen
  let pk := PS.publicKey p.base k
  let a ← choose pk
  let (w, c, _) ← (simulateQ ((J).onlinePhase k (X).frame.enc (X).frame.admits)
    (HolderPorts.ask (rawMessages a) pk)).run ((fun _ => none),[])
  let y ← Session.run (held p a e w) ((steps) pk) (initial pk) c
  pure (pk,y)

/-- Simulate all calls with the same public key, observer and persistent
table. No device selection or access to the private issuance is needed. -/
noncomputable def simulated : ProbComp (Visible p GT State) := do
  let pk ← (C₃).toConfig.publicKeys
  let y ← Session.run (sample p e base pk) ((steps) pk) (initial pk) (fun _ => none)
  pure (pk,y)

theorem issued_law :
    issued p e base choose plan initial = (do
      let k ← (J).keyGen
      let pk := PS.publicKey p.base k
      let a ← choose pk
      let v ← (J).draw k
      let w := (C₃).toConfig.issuedHolder base (rawMessages a) k v
      let y ← Session.run (held p a e w) ((steps) pk) (initial pk) (fun _ => none)
      pure (pk,y)) := by
  classical
  unfold issued
  refine bind_congr fun k => ?_
  refine bind_congr fun a => ?_
  have allowed : (X).frame.admits (rawMessages a) := raw_admitted a
  simp only [HolderPorts.ask,simulateQ_bind,simulateQ_spec_query,simulateQ_pure,
    StateT.run_bind,StateT.run_pure,bind_assoc,pure_bind]
  simp only [FreshSigner.onlinePhase,StateT.run,ite_eq_left allowed,bind_assoc,pure_bind]
  rfl

/-- With a fixed enrolled scalar the original issuing function is the
exact prefix, including the holder state and its original cache. -/
theorem fixed_issued :
    issued p e base (fun _ => pure d) plan initial = (do
      let x ← issue p e base (rawMessages d)
      let pk := x.2.1.key
      let y ← Session.run (held p d e x.2.1) ((steps) pk) (initial pk) x.2.2.1
      pure (pk,y)) := by
  rw [issued_law,draw_law]
  simp only [bind_assoc,pure_bind]
  rfl

include gen in
theorem issued_schedule (bound : ℝ≥0∞)
    (limit : ∀ pk, schedule fee 36 (plan pk) 0 ≤ bound) :
    tv (issued p e base choose plan initial) (simulated p e base plan initial) ≤ bound := by
  let : MeasurableSpace (Visible p GT State) := ⊤
  rw [issued_law]
  unfold simulated PSDate.Config.publicKeys
  rw [bind_map_left]
  refine mix_tv _ _ _ fun k => ?_
  let pk := PS.publicKey p.base k
  refine (measureETVDist_congr EvalDistEq.rfl (EvalDistEq.bind_const (choose pk) _).symm).trans_le ?_
  refine mix_tv _ _ _ fun a => ?_
  refine (measureETVDist_congr EvalDistEq.rfl (EvalDistEq.bind_const ((J).draw k) _).symm).trans_le ?_
  refine mix_tv _ _ _ fun v => ?_
  let w := (C₃).toConfig.issuedHolder base (rawMessages a) k v
  let c : Table := fun _ => none
  let real := Session.run (held p a e w) ((steps) pk) (initial pk) c
  let ideal := Session.run (sample p e base pk) ((steps) pk) (initial pk) c
  refine (postprocess real ideal (fun y => pure (pk,y))).trans ?_
  exact (schedule_price p a e base gen k v c 0 ⟨[],le_rfl,by simp [c]⟩
    (plan pk) (initial pk)).trans (limit pk)

variable (rounds q : ℕ) (len : ∀ pk, (plan pk).length = rounds)
    (cap : ∀ pk, ∀ a ∈ plan pk, a.queries ≤ q)

include gen len cap in
theorem simulate :
    tv (issued p e base choose plan initial) (simulated p e base plan initial) ≤
      budget rounds 0 q := by
  refine issued_schedule p e base gen choose plan initial _ fun pk => ?_
  rw [← len pk]
  unfold budget
  rw [div_eq_mul_inv]
  exact affine_schedule fixedFee (blsOrder : ℝ≥0∞)⁻¹ 36 (plan pk) 0 q (cap pk)

include gen len cap in
theorem two_devices (other : PickDevice) :
    tv (issued p e base choose plan initial) (issued p e base other plan initial) ≤
      2 * budget rounds 0 q := by
  let : MeasurableSpace (Visible p GT State) := ⊤
  rw [two_mul]
  exact (measureETVDist_triangle _ (simulated p e base plan initial) _).trans (add_le_add
    (simulate p e base gen choose plan initial rounds q len cap)
    ((measureETVDist_comm _ _).trans_le (simulate p e base gen other plan initial rounds q len cap)))

include gen len cap in
theorem observe {Out : Type} (other : PickDevice) (obs : Visible p GT State → ProbComp Out) :
    tv (issued p e base choose plan initial >>= obs) (issued p e base other plan initial >>= obs) ≤
      2 * budget rounds 0 q :=
  (postprocess _ _ obs).trans (two_devices p e base gen choose plan initial rounds q len cap other)

end DeviceBinding.PSFour.Typed.Six.Persistent
