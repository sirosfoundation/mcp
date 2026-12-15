-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.TripleSampled
import DeviceBinding.PSFourUnforge

/-! # Public clients and the original no-support event

In the two issuer experiments, select the registration with the public
key provided by the challenger. This gives one public client per
experiment. The other reporting terms keep their per-key definitions.
-/

namespace DeviceBinding.PSFour.Typed.ByIssuer

open Star Socket Socket.Credential AcceptedTranscript CanonicalFourSlot
open AcceptedTranscript.FourWallet SharedBitLocalPrivacy
open G1 G2 SharedBitFSPrivacy SharedBitWirePrivacy OracleComp OracleSpec ENNReal
open MeasureTheory Rewinding
open Six (Provision)

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

section

variable {F R₁ R₂ T : Type} {L : ℕ} {I : Scheme F L}
    (j : FreshSigner I R₁ R₂ T)

private def atKey (k : I.Key) : FreshSigner I R₁ R₂ T :=
  {j with keyGen := pure k}

private theorem selected {W : Type}
    (client : I.Public → I.Public → OracleComp
      (unifSpec + Issuance.Send F R₁ R₂ L) W)
    (win : I.Key × W × List (Fin L → F) → Prop) :
    Pr{let z ← Pair.onlineTrial j (fun pk => client pk pk)}[win z] =
    Session.average j.keyGen (fun k =>
      Pr{let z ← Pair.onlineTrial (atKey j k) (client (I.pk k))}[win z]) := by
  let : MeasurableSpace I.Key := ⊤
  unfold Pair.onlineTrial Session.average
  rw [prEvent_bind_eq_lintegral_of_discrete]
  apply lintegral_congr
  intro k
  simp only [atKey,pure_bind]
  rfl

private theorem forgeByKey
    (client : I.Public → I.Public → OracleComp
      (unifSpec + Issuance.Send F R₁ R₂ L) (Option ((Fin L → F) × I.Auth))) :
    Pair.onlineForge j (fun pk => client pk pk) =
    Session.average j.keyGen (fun k =>
      Pair.onlineForge (atKey j k) (client (I.pk k))) :=
  selected j client (fun z => Pair.IsForgery I z.1 z.2.1 z.2.2)

private theorem reportByKey
    (client : I.Public → I.Public → OracleComp
      (unifSpec + Issuance.Send F R₁ R₂ L) (Option I.Failure)) :
    Pair.onlineFail j (fun pk => client pk pk) =
    Session.average j.keyGen (fun k =>
      Pair.onlineFail (atKey j k) (client (I.pk k))) :=
  selected j client (fun z => Pair.IsFailure I z.1 z.2.1)

end

variable (p : Provision) {GT U : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) [DecidableEq (PSFour.Address GT 6 6 0)]
    [SampleableType U] (encode : U → Octets)
    (profile : Profile)
local notation "Resp" => MixedChallenge profile 4 cfg.reps cfg.bc

variable (A : ∀ pk : Issuer, Client p profile GT U pk) (q₁ q₂ s : ℕ)

local notation "K" => PS.publicKey p.base
local notation "keys" => ($ᵗ Draw)
local notation "X" => fun pk => Setup.pair (setup pk p) (profile := profile) e
local notation "J" => fun k => Setup.issuerFrom (setup (K k) p) e (pure k) base
local notation "AD" => fun pk => Decoration.client (Setup.keys (setup pk p) e) (A pk)

noncomputable def liveSigner : FreshSigner (PS.scheme e p.base 6) BlsG1 BlsG1 BLSScalarˣ := (Six.registered p).C.toConfig.signer e base
local notation "Live" => liveSigner p e base

noncomputable def forgeClient (pk : Issuer) :=
  ((X) pk).forger ((AD) pk) (q₂+4) pk

noncomputable def failClient (pk : Issuer) :=
  ((X) pk).reporter ((AD) pk) (q₂+4) pk

theorem callCap (hs : ∀ i pk, IsQueryBoundP ((A i).phase1 pk) (fun q => q.isRight = true) s)
    (pk : Issuer) :
    IsQueryBoundP (forgeClient p e profile A q₂ pk) (fun q => q.isRight = true) s ∧
    IsQueryBoundP (failClient p e profile A q₂ pk) (fun q => q.isRight = true) s :=
  ((X) pk).issuer_calls ((AD) pk) (q₂+4) s (hs pk) pk

theorem actualForge :
    Pair.onlineForge Live (forgeClient p e profile A q₂) =
      Session.average keys (fun k =>
        Pair.onlineForge ((J) k) (((X) (K k)).forger ((AD) (K k)) (q₂+4))) :=
  forgeByKey Live (fun pk => ((X) pk).forger ((AD) pk) (q₂+4))

theorem actualReport :
    Pair.onlineFail Live (failClient p e profile A q₂) =
      Session.average keys (fun k =>
        Pair.onlineFail ((J) k) (((X) (K k)).reporter ((AD) (K k)) (q₂+4))) :=
  reportByKey Live (fun pk => ((X) pk).reporter ((AD) pk) (q₂+4))

variable [Fintype U]

theorem noRecord
    (hs : ∀ i pk, IsQueryBoundP ((A i).phase1 pk) (fun q => q.isRight = true) s)
    (inj : Function.Injective encode)
    (h₁ : ∀ i pk, IsQueryBoundP ((A i).phase1 pk) (· matches .inl (.inr _)) q₁)
    (h₂ : ∀ i st n, IsQueryBoundP ((A i).phase2 st n) (· matches .inr _) q₂) :
    Pr{let z ← play p e base profile A}[
      (setup z.1 p).AcceptsPacket e encode z.2 ∧ ¬ (setup z.1 p).Supported e z.2] ≤
      (4 * q₁ : ℝ≥0∞) / Fintype.card U +
      ((q₂ + 8) * fourEll profile 4 cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card Resp +
      Session.average keys (reports p e base profile A q₂) := by
  obtain ⟨eq,fail,_⟩ := sampledRecovery p e base encode profile A q₁ q₂ s hs inj
    (fun i pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (h₁ i pk))
    (fun i st n => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (h₂ i st n))
  erw [← eq.prEvent_eq,prEvent_map]
  refine (prEvent_mono _ _ _ ?_).trans fail
  intro z h
  exact ⟨h.1,fun ok => h.2 ((setup z.1.1 p).supported e encode ok)⟩

end DeviceBinding.PSFour.Typed.ByIssuer
