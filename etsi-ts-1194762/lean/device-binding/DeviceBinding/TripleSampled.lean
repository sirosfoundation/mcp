-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.TripleDevice
import DeviceBinding.TripleIssuerLaw
import Socket.Credential.AdaptiveSession

/-! # The registered four-entry experiment at the sampled PS key

Register the actual public key before the first phase. The chosen client
is a function only of this public index. The sampled secret stays in
the challenger and the scored original. Average the actual conditional
reporting advantages. No conditioning on success or on the nonce. -/

namespace DeviceBinding.PSFour.Typed.ByIssuer

open Star Socket Socket.Credential AcceptedTranscript CanonicalFourSlot
open AcceptedTranscript.FourWallet SharedBitLocalPrivacy
open G1 G2 SharedBitFSPrivacy SharedBitWirePrivacy OracleComp OracleSpec ENNReal
open MeasureTheory Rewinding
open Six (Provision)

set_option exponentiation.threshold 1024
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

variable (p : Provision) {GT U : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) [DecidableEq (PSFour.Address GT 6 6 0)]
    [SampleableType U] [Fintype U] (encode : U → Octets)
    (profile : Profile)
local notation "Resp" => MixedChallenge profile 4 cfg.reps cfg.bc

abbrev Draw := PS.Secret BLSScalar 6
abbrev Client (GT U : Type) (pk : Issuer) :=
  UnfAdv (PSFour.Address GT 6 6 0) Resp BlsG1 BlsG1 RawIssuerMessage U
    (setup pk p).Packet Issuer 6
abbrev Record (U : Type) :=
  Σ pk : Issuer, (setup pk p).Original (profile := profile) U
abbrev Centre (U : Type) :=
  Σ pk : Issuer, (setup pk p).Saved (profile := profile) U

variable (A : ∀ pk : Issuer, Client p profile GT U pk) (q₁ q₂ s : ℕ)

local notation "K" => PS.publicKey p.base
local notation "keys" => ($ᵗ Draw)
local notation "X" => fun pk => Setup.pair (setup pk p) (profile := profile) e
local notation "J" => fun k => Setup.issuerFrom (setup (K k) p) e (pure k) base
local notation "AD" => fun pk => Decoration.client (Setup.keys (setup pk p) e) (A pk)

noncomputable def play : ProbComp (Record p profile U) := do
  let k ← keys
  let pk := K k
  Sigma.mk pk <$> Decoration.play ((X) pk) ((J) k) ((setup pk p).keys e) (A pk)

noncomputable def retained : ProbComp (Centre p profile U × ℕ) := do
  let k ← keys
  let pk := K k
  (fun z : (setup pk p).Saved (profile := profile) U × ℕ => (Sigma.mk pk z.1,z.2)) <$> ((X) pk).onlineRetained ((J) k) ((AD) pk) (q₂+4)

noncomputable def original (z : Centre p profile U × ℕ) : Record p profile U :=
  ⟨z.1.1,(setup z.1.1 p).forget z.1.2.1⟩

def miss (z : Centre p profile U × ℕ) : Prop :=
  (setup z.1.1 p).AcceptsPacket e encode (original p profile z).2 ∧
    ¬ (setup z.1.1 p).Recovered e encode z.1.2

noncomputable def reports (k : Draw) :=
  ((X) (K k)).onlineScans ((J) k) ((AD) (K k)) (q₂+4)

/-- The original public index is retained with its entire raw record.
The average is over the very key used to generate that index. -/
theorem sampledRecovery
    (hs : ∀ i pk, IsQueryBoundP ((A i).phase1 pk) (fun q => q.isRight = true) s)
    (inj : Function.Injective encode)
    (h₁ : ∀ i pk, IsQueryBoundP ((A i).phase1 pk) (· matches .inl (.inr _)) q₁)
    (h₂ : ∀ i st n, IsQueryBoundP ((A i).phase2 st n) (· matches .inr _) q₂) :
    (original p profile <$> retained p e base profile A q₂ =ᵈ play p e base profile A) ∧
    Pr{let z ← retained p e base profile A q₂}[miss p e encode profile z] ≤
      (4 * q₁ : ℝ≥0∞) / Fintype.card U +
      ((q₂ + 8) * fourEll profile 4 cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card Resp +
      Session.average keys (reports p e base profile A q₂) ∧
    expRuns (retained p e base profile A q₂) ≤ (q₂ : ℝ≥0∞) + 9 := by
  let : MeasurableSpace Draw := ⊤
  have law (k : Draw) := (setup (K k) p).originalFrom e (pure k) base encode
    (A (K k)) q₁ q₂ s (hs (K k)) inj
    (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (h₁ (K k) pk))
    (fun st n => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (h₂ (K k) st n))
  refine ⟨?_,?_,?_⟩
  · rw [retained,play,map_bind]
    refine EvalDistEq.bind_right _ fun k => ?_
    have h := EvalDistEq.map (law k).1 (Sigma.mk (β := fun pk =>
      (setup pk p).Original (profile := profile) U) (K k))
    dsimp only
    simp only [Functor.map_map] at h
    erw [Functor.map_map]
    exact h
  · let stat := (4 * q₁ : ℝ≥0∞) / Fintype.card U +
      ((q₂ + 8) * fourEll profile 4 cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card Resp
    have split : (∫⁻ k, stat + reports p e base profile A q₂ k ∂𝒟[keys]) =
        stat + Session.average keys (reports p e base profile A q₂) := by
      rw [lintegral_add_left (measurable_const)]
      simp [Session.average]
    rw [retained,prEvent_bind_eq_lintegral_of_discrete]
    refine le_trans ?_ split.le
    apply lintegral_mono
    intro k
    dsimp only
    erw [prEvent_map]
    exact (law k).2.1
  · rw [retained,expRuns_eq_expectedCalls,expectedCalls_bind]
    refine le_trans (b := ∫⁻ _ : Draw, (q₂ : ℝ≥0∞) + 9 ∂𝒟[keys]) ?_ (by simp)
    apply lintegral_mono
    intro k
    dsimp only
    erw [expectedCalls_map_output (fun r => Sigma.mk (β := fun pk =>
      (setup pk p).Saved (profile := profile) U) (K k) r), ← expRuns_eq_expectedCalls]
    exact (law k).2.2

end DeviceBinding.PSFour.Typed.ByIssuer
