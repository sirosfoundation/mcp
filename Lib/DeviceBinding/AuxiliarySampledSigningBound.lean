-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliarySignedDigestWin

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket CanonicalFourSlot ENNReal

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

theorem average_event_bound {S A B : Type} (draw : ProbComp S) (left : S → ProbComp A) (right : S → ProbComp B)
    (win : A → Prop) (win' : B → Prop) (loss : ℝ≥0∞)
    (h : ∀ s, Pr{let z ← left s}[win z] ≤ Pr{let z ← right s}[win' z] + loss) :
    Pr{let z ← draw >>= left}[win z] ≤ Pr{let z ← draw >>= right}[win' z] + loss := by
  let _ : MeasurableSpace S := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete draw left win, prEvent_bind_eq_lintegral_of_discrete draw right win']
  calc
    _ ≤ ∫⁻ s, (Pr{let z ← right s}[win' z] + loss) ∂evalDist draw := MeasureTheory.lintegral_mono h
    _ = (∫⁻ s, Pr{let z ← right s}[win' z] ∂evalDist draw) + loss * evalDist draw Set.univ := by
      rw [MeasureTheory.lintegral_add_right _ measurable_const,MeasureTheory.lintegral_const]
    _ ≤ _ := add_le_add_right (mul_le_of_le_one_right' (evalDist_apply_univ_le_one draw)) _

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

/-- Two physical passes against an honest signer, with the three auxiliary
SHA domains and both SHAKE words sampled as for the registered search.
The outside public tables are fixed here. The original signed-message digest
is read from the same public table that the signing challenger uses. -/
noncomputable def strongAtDraw (GT HT : Tom) (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray) (outside : ByteArray → BindingDigest)
    (outsideShake : ByteArray → Prefix128) (parsed : ParsedBindingTail pg v)
    (wallet : P256Point → OracleComp Client Out) (secret : P256Scalar) (fallback : ByteArray)
    (x : Sample) (w : World limbs cfg.reps) : ProbComp Bool := by
  classical
  let table := sha outside w
  let hash := InnerDigestSigning.p256Representative ∘ table
  let Q := secret • p256Generator
  let client := fixedSigningClient (profile := profile) pg v GT HT valid k schemaWidth nonce table outsideShake x parsed wallet
  let signer := Signing.signingImpl p256XModOrder p256Generator hash secret
  exact (fun z => decide (Signing.StrongWin p256XModOrder p256Generator Q hash z.2 z.1.1 z.1.2)) <$>
    (simulateQ signer (Signing.lateForgeryReduction client fallback Q)).run []

theorem sampled_physical_candidate_le_strong (GT HT : Tom) (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray) (outside : ByteArray → BindingDigest)
    (outsideShake : ByteArray → Prefix128) (parsed : ParsedBindingTail pg v)
    (wallet : P256Point → OracleComp Client Out) (secret : P256Scalar) (nonzero : secret ≠ 0)
    (fallback : ByteArray) (s T U : Nat) (budget : IsQueryBoundP (wallet (secret • p256Generator))
      (fun t => physicalSignCost t = true) s) :
    let Q := secret • p256Generator
    let report := physicalCandidate (profile := profile) pg v GT HT valid k schemaWidth nonce Q
    let run := registeredSearch (profile := profile) pg v outside secret outsideShake parsed (wallet Q) [] T U
    let reduction := fun x => ($ᵗ World limbs cfg.reps : ProbComp _) >>= strongAtDraw (profile := profile)
      pg v GT HT valid k schemaWidth nonce outside outsideShake parsed wallet secret fallback x
    Pr{let z ← run}[observedOriginalWin secret (report (z.2.1.1 z.2.1.2))] ≤
      Pr{let b ← ($ᵗ Sample : ProbComp _) >>= reduction}[b = true] + s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) := by
  classical
  intro Q report run reduction
  have law := (physicalCandidate_law (profile := profile) pg v GT HT valid k schemaWidth nonce outside secret
    outsideShake (wallet Q) parsed [] T U).prEvent_eq (observedOriginalWin secret)
  rw [prEvent_map] at law
  refine law.le.trans ?_
  apply average_event_bound
  intro x
  simp only [publicPairReport,bind_assoc,pure_bind]
  apply average_event_bound
  intro w
  simpa only [strongAtDraw,prEvent_norm,decide_eq_true_eq] using
    fixed_observed_candidate_le_strong (profile := profile) pg v GT HT valid k schemaWidth nonce (sha outside w)
      outsideShake x parsed wallet secret nonzero fallback s budget

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
