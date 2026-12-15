-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.TripleDeviceFinish
import DeviceBinding.PSFourOwnPublicNonce

/-! # One actual signing prefix followed by an issuer-indexed PS device call

The analysis trace retains the sampled issuer and log, later nonce,
preparation, actual device result and complete final mixed table. The
holder runs only on its public key and issued state. A mask abort precedes
all device reads. A later abort returns the actual post-device cache.
The shared-bit device runs its full 128-draw, 32-set retry policy. -/

namespace DeviceBinding.PSFour.Typed.ByIssuer

open Star Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot
open G1 G2 SharedBitFSPrivacy SharedBitWirePrivacy OracleComp OracleSpec ENNReal
open Six (Provision request registered)

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (pk : Issuer) (p : Provision) (d : {s : P256Scalar // s ≠ 0}) (n : PluginNonce)
  {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (base : {b : BlsG1 // b ≠ 0}) [DecidableEq (PSFour.Address GT 6 6 0)]
local notation "A" => Answer 4
local notation "H" => PSFour.Address GT 6 6 0
local notation "S" => setup pk p
local notation "P₀" => registered p
variable (after : PSDate.Holder 6 RawIssuerMessage → PluginNonce →
    OracleComp (ProverSpec (PSFour.Address GT 6 6 0) (Answer 4)) (Setup.Packet (registered p)))
local notation "pre" => HolderPorts.issuancePrefix P₀ (rawMessages d) after e base


variable (w : PSDate.Holder 6 RawIssuerMessage) (t : (Six.scalar p).Tape)
local notation "r" => PSDate.Config.Tape.opening (PSDatePm.Config.Tape.two t)
local notation "pts" => PS.commitments p.pg id (messages d) r
local notation "C" => localDevice (cfg := cfg) request (context pk) pts p.pg 128 32 p.digest n
local notation "len" => count (cfg := cfg) request (context pk) pts p.pg 128 32 p.digest n
local notation "Dev" => Attempt pk p d n r

noncomputable def lastTable (z : Dev) := widen (cfg := cfg) len z.cache

noncomputable def deliver (z : Dev) : ProbComp (Final pk p GT) :=
  match recoverView request (context pk) C len z.view with
  | none => pure (none,Six.carry (lastTable pk p d n t z))
  | some v => finish pk p n e w t (lastTable pk p d n t z) v

def Exact (z : Dev) (u : Final pk p GT) : Prop :=
  ∃ U salt K tr body xs, z.view = (U, some (salt,K,tr,body)) ∧ tr.selected = some xs ∧
    SameReturn pk p (lastTable pk p d n t z) u K ((C).message U salt)

theorem stopped (z : Dev) (ha : aborts z.view) :
    deliver pk p d n e w t z = pure (none,Six.carry (lastTable pk p d n t z)) := by
  have E : recoverView request (context pk) C len z.view = none := by
    unfold recoverView
    unfold aborts at ha
    cases h : z.view.2 with
    | none => simp
    | some a =>
      rcases a with ⟨salt,K,tr,body⟩
      rw [h] at ha
      change tr.selected = none at ha
      cases hf : tr.entered.getLast? <;>
        simp only [frameDeviceView,h,hf,ha,Option.bind_eq_bind,Option.bind_none,Option.bind_some]
  rw [deliver,E]

theorem sent (x : Six.Prefix GT) (hx : x ∈ support pre)
    (key : x.2.1.key = pk) (keep : (Six.scalar p).keep t.mask = true)
    (z : Dev) (hz : z ∈ support (device pk p d n r (fun _ => none)))
    (ok : ¬aborts z.view) {u : Final pk p GT} (hu : u ∈ support (deliver pk p d n e x.2.1 t z)) :
    Good pk p d n e t x u ∧ Exact pk p d n t z u := by
  obtain ⟨U,salt,K,tr,body,xs,v,showed,selected,hv,sup,diff⟩ :=
    read pk p d n r (fun _ => none) hz ok
  rw [deliver,hv] at hu
  obtain ⟨good,same⟩ := finish_verified pk p d n e base after t
    (lastTable pk p d n t z) v x hx key keep K ((C).message U salt) sup diff hu
  exact ⟨good,U,salt,K,tr,body,xs,showed,selected,same⟩

abbrev Step (pk : Issuer) (p : Provision) (d : {s : P256Scalar // s ≠ 0}) (n : PluginNonce)
    (t : (Six.scalar p).Tape) (GT : Type) :=
  Option (Attempt pk p d n t.two.opening) × Final pk p GT

noncomputable def step : ProbComp (Step pk p d n t GT) :=
  if (Six.scalar p).keep t.mask then do
    let z ← device pk p d n r (fun _ => none)
    Prod.mk (some z) <$> deliver pk p d n e w t z
  else pure (none,none,fun _ => none)

def succeeds (x : Six.Prefix GT) (z : Step pk p d n t GT) :=
  Good pk p d n e t x z.2 ∧ ∃ v, z.1 = some v ∧ Exact pk p d n t v z.2

theorem invocation (x : Six.Prefix GT) (hx : x ∈ support pre)
    (key : x.2.1.key = pk) (keep : (Six.scalar p).keep t.mask = true)
    (small : FourWalletRetry.SmallSaltFibres p.digest) :
    Pr{let z ← step pk p d n e x.2.1 t}[¬ succeeds pk p d n e t x z] ≤
      3 * (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  rw [step,ite_eq_left keep]
  refine (prEvent_bind_le_prEvent_add_of_support _ _
    (fun z => aborts z.view) _ (ε := 0) ?_).trans ?_
  · intro z hz ok
    rw [prEvent_map]
    refine (prEvent_eq_zero_iff _ _).mpr (fun u hu miss => ?_) |>.le
    obtain ⟨good,exactU⟩ := sent pk p d n e base after t x hx key keep z hz ok hu
    exact miss ⟨good,z,rfl,exactU⟩
  · rw [add_zero]
    exact abort pk p d n r (fun _ => none) small

abbrev Trace (p : Provision) (d : {s : P256Scalar // s ≠ 0}) (GT : Type) :=
  Σ x : Six.Prefix GT, Σ m : PluginNonce, Σ a : (Six.scalar p).Tape,
    Step x.2.1.key p d m a GT

variable (nonce : ProbComp PluginNonce) (direct : Bool)

noncomputable def live : ProbComp (Trace p d GT) := do
  let x ← Six.issue p e base (rawMessages d)
  let m ← nonce
  let a ← Six.tapes p direct
  (fun z => (⟨x,m,a,z⟩ : Trace p d GT)) <$> step x.2.1.key p d m e x.2.1 a

def success (z : Trace p d GT) :=
  succeeds z.1.2.1.key p d z.2.1 e z.2.2.1 z.1 z.2.2.2

theorem complete (small : FourWalletRetry.SmallSaltFibres p.digest) :
    Pr{let z ← live p d e base nonce direct}[¬ success p d e z] ≤
      Six.maskCost direct + 3 * (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  obtain ⟨aux⟩ := Six.continuation_exists (GT := GT) p d (Six.issuedNonce 0)
    (Six.salt_of_small p small _)
  unfold live
  rw [Six.issue_eq p d e base aux]
  apply Socket.prEvent_bind_le_of_support
  intro x hx
  apply Socket.prEvent_bind_le_of_support
  intro m _
  refine (prEvent_bind_le_prEvent_add_of_support (Six.tapes p direct) _
    (fun a => (Six.scalar p).keep a.mask ≠ true) (fun z => ¬ success p d e z) (ε := 3 * (2 ^ 128 : ℝ≥0∞)⁻¹) ?_).trans
      (add_le_add (Six.mask_budget p direct) le_rfl)
  intro a _ keep
  erw [prEvent_map]
  exact invocation x.2.1.key p d m e base aux a x hx rfl (not_not.mp keep) small

end DeviceBinding.PSFour.Typed.ByIssuer
