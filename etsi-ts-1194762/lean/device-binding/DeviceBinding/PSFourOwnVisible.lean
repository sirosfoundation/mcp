-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnEndpoint

/-! # Verification after forgetting all private state and recomputing the four replies -/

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

abbrev Visible (p : Provision) (GT : Type) :=
  PS.Public BlsG2 6 × PluginNonce × Option ((registered p).Packet ×
    Cache (PSFour.Address GT 6 6 0) A)

/-- Erase the issuer secret, log, holder, private tape, device internals
and even the four challenge replies supplied by the wallet. -/
def expose (u : Transcript p d GT) : Visible p GT :=
  (PS.publicKey p.base u.1.1.1,u.1.2.1,u.2.map (fun v => (v.1,v.2.2)))

noncomputable def reads (o : (S).Packet) (c : Cache H A) : Fin 4 → A :=
  fun i => (c ((S).keys e o i)).getD default

/-- All four replies must actually be present at the verifier's keys. -/
def Verifies (v : Visible p GT) : Prop :=
  match v.2.2 with
  | none => False
  | some (o,c) =>
    let a := reads p e o c
    (∀ i, c ((S).keys e o i) = some (a i)) ∧
    (S).Coherent o ∧ o.scalar.issuer = v.1 ∧ o.scalar.nonce.val = v.2.1.val ∧
    ((S).C.setting e).accepts (o.scalar,fun i => (a i.castSucc).1)
      (fun i => (a i.castSucc).1) = true ∧ (S).deviceAccepts o (a 3)

omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem visible_ok (u : Transcript p d GT) (hu : Successful p d e u) :
    Verifies p e (expose p d u) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,out,_,_,send,_,_,_,_,_,pass,h,_⟩ := hu
  have eq : reads p e out.1 out.2.2 = out.2.1 := by
    funext j
    simp only [reads,h,Option.getD_some]
  simp only [Verifies,expose,send,Option.map_some,eq]
  exact ⟨h,pass⟩

variable (nonce : ProbComp PluginNonce) (direct : Bool)
local notation "actualRun" => live p d e base nonce direct

theorem verify_iff (salt : ∀ i ∈ support nonce, SaltBound p i)
    {u : Transcript p d GT} (hu : u ∈ support actualRun) :
    Verifies p e (expose p d u) ↔ Successful p d e u := by
  refine ⟨fun h => ((liveFour p d e base nonce direct salt).2.1 u hu).mpr ?_,
    visible_ok p d e u⟩
  intro stopped
  simp [Verifies,expose,stopped] at h

theorem visibleCompleteness (salt : ∀ i ∈ support nonce, SaltBound p i) :
    Pr{let v ← expose p d <$> actualRun}[¬ Verifies p e v] ≤
      maskCost direct + 3 * (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  rw [prEvent_map]
  apply le_trans _ (liveFour p d e base nonce direct salt).2.2.2
  exact prEvent_mono _ _ _ (fun u h t => h (visible_ok p d e u t))

end DeviceBinding.PSFour.Typed.Six
