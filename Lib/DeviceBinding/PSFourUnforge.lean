-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourEndpoint

/-! # A conclusion about the original game alone

The returned witness gives one public explanation with one successful
issuance. A matching vector by itself does not establish that the device
answered a signing request during this execution. -/

namespace DeviceBinding.PSFour.Setup

open Star Socket Socket.Credential AcceptedTranscript CanonicalFourSlot OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

variable {L N D k limbs : ℕ} {Msg Tom : Type} {cfg : TransferConfig}
    (S : Setup L N D k limbs Msg Tom cfg) {profile : Profile}
variable [AddCommGroup Tom] [Module TomScalar Tom]
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc
local notation "Decor" => S.Output (profile := profile)

variable (base : {b : BlsG1 // b ≠ 0}) {Nonce : Type} (encode : Nonce → Octets)
local notation "X" => S.pair (profile := profile) e
local notation "B" => (S.binds encode)
local notation "J" => S.C.toConfig.signer e base
local notation "F" => S.frame (profile := profile) e
local notation "R" => S.relation (profile := profile) e

/-- No siblings or extraction output enter this event. -/
def Supported (z : S.Original (profile := profile) Nonce) : Prop :=
  let o := z.2.2.2.1
  ∃ (M : Fin L → Msg) (w : (F).CompositeWitness),
    M ∈ z.2.1 ∧ S.C.admits M ∧ w.core.values = S.C.encode ∘ M ∧
    (F).PublicHolds R z.2.2.2 w ∧
    (∀ i, M (S.C.rev i) = o.scalar.disclosed i) ∧
    PS.verify e S.C.base (PS.publicKey S.C.base z.1) (S.C.encode ∘ M) w.core.witness ∧
    S.C.date.lo ≤ (S.C.encode (M (S.C.pos S.C.date.position))).val ∧
    (S.C.encode (M (S.C.pos S.C.date.position))).val ≤ S.C.date.hi ∧
    S.C.polynomial (S.C.encode ∘ M) = o.scalar.nym ∧
    S.AtPoint o (S.C.encode ∘ M) (w.aux 2)

theorem supported {z : S.Saved (profile := profile) Nonce} (h : S.Recovered e encode z) :
    S.Supported e (S.forget z.1) := by
  obtain ⟨_,ans,_,_,_,_,M,w,_,_,_,_,pubOk,mem,adm,_,values,rest⟩ := h
  refine ⟨M,w,mem,adm,values,?_,rest⟩
  change (F).PublicHolds R (z.1.2.2.2.1.1,z.1.2.2.2.2) w
  rw [← ans]
  exact pubOk

variable [DecidableEq (Address GT L N D)] [SampleableType Nonce]
  (A : UnfAdv (Address GT L N D) (MixedChallenge profile limbs cfg.reps cfg.bc)
    BlsG1 BlsG1 Msg Nonce S.Packet (PS.Public BlsG2 L) L)
local notation "AD" => Decoration.client (S.keys e) A
local notation "Raw" => Decoration.play (S.pair (profile := profile) e)
  (S.C.toConfig.signer e base) (S.keys e) A

variable [Fintype Nonce] [DecidableEq Tom] [Inhabited Msg] [DecidableEq Msg]
    (q₁ q₂ s : ℕ)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (inj : Function.Injective encode)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂)

include hs inj hq₁ hq₂


theorem unforge :
    Pr{let z ← Raw}[S.AcceptsPacket e encode z ∧ ¬ S.Supported e z] ≤
      (4 * q₁ : ℝ≥0∞) / Fintype.card Nonce +
        ((q₂ + 8) * fourEll profile limbs cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card Answer +
        (X).onlineScans J AD (q₂+4) := by
  obtain ⟨law,fail,_⟩ := S.originalRecovery e base encode A q₁ q₂ s hs inj
    (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hq₁ pk))
    (fun st n => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hq₂ st n))
  erw [← law.prEvent_eq,prEvent_map]
  exact (prEvent_mono _ _ _ (fun z hz =>
    ⟨hz.1,fun ok => hz.2 (S.supported e encode ok)⟩)).trans fail

theorem unforgeCapped (n : ℕ) :
    Pr{let z ← Raw}[S.AcceptsPacket e encode z ∧ ¬ S.Supported e z] ≤
      (4 * q₁ : ℝ≥0∞) / Fintype.card Nonce +
        ((q₂ + 8) * fourEll profile limbs cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card Answer +
        ((X).onlineLimitedScans J AD (q₂+4) (n+1) + ((q₂ : ℝ≥0∞) + 9) / ((n+1 : ℕ) : ℝ≥0∞)) := by
  obtain ⟨law,fail,_⟩ := S.originalCapped e base encode A q₁ q₂ s hs inj
    (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hq₁ pk))
    (fun st n => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hq₂ st n)) n
  erw [← law.prEvent_eq,prEvent_map]
  exact (prEvent_mono _ _ _ (fun z hz =>
    ⟨hz.1,fun ok => hz.2 (S.supported e encode ok)⟩)).trans fail

end DeviceBinding.PSFour.Setup
