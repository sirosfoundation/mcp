-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaReplayFusion
import DeviceBinding.SharedShaReplayLateWin
import DeviceBinding.SharedShaJointRouter

/-! # The standard byte-message signing game with a public random oracle

The adversary receives the public key and two oracle ports: unrestricted byte
signing and public raw SHA. The challenger samples one table for those ports
and its final check. The original-run event below includes a recovered
signature; the probability of recovering one from verifier acceptance is
a separate extraction obligation.
-/
namespace DeviceBinding.SharedShaReplay.PublicSigning
open OracleComp OracleSpec ENNReal SharedShaXmd
set_option exponentiation.threshold 1024
set_option maxRecDepth 3500
private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

abbrev Adversary := P256Point → OracleComp PublicPhysical TargetCandidate

open Classical in
noncomputable def program (adversary : Adversary) (secret : P256Scalar) : OracleComp Raw Bool := do
  let (candidate, log) ← byteSigningProgram secret (adversary (secret • p256Generator)) []
  let digest ← raw candidate.1
  pure (decide (Signing.StrongWin p256XModOrder p256Generator (secret • p256Generator)
    (fun _ => InnerDigestSigning.p256Representative digest) log candidate.1 candidate.2))

noncomputable def trial (adversary : Adversary) (secret : P256Scalar) (initial : Cache) : ProbComp Bool :=
  Signing.Table.run (fun _ => $ᵗ BindingDigest) (program adversary secret) initial

/-- An adaptive caller, the genuine randomized signer and verification all
use the same function when the public table is fixed. The challenger uses
the original message bytes for its full log and for the final score. -/
private theorem compiled_fixed {A : Type} (physical : ByteArray → BindingDigest) (secret : P256Scalar)
    (P : OracleComp PublicPhysical A) (log : SigningLog) :
    simulateQ (Signing.Table.fixed physical) (byteSigningProgram secret P log) =
      (simulateQ (Signing.signingImpl p256XModOrder p256Generator
        (InnerDigestSigning.p256Representative ∘ physical) secret)
        (simulateQ (Signing.ReplayAuxiliary.resolve (Aux := InnerDigestNative.DigestPort) physical) P)).run log := by
  induction P using OracleComp.inductionOn generalizing log with
  | pure _ => rfl
  | query_bind t next ih =>
    have step {B : Type} (P : OracleComp PublicPhysical B) (f : B → OracleComp PublicPhysical A) :
        byteSigningProgram secret (P >>= f) log = byteSigningProgram secret P log >>= fun z =>
          byteSigningProgram secret (f z.1) z.2 := by simp only [byteSigningProgram, simulateQ_bind, StateT.run_bind]
    have port (u : PublicPhysical.Domain) :
        simulateQ (Signing.Table.fixed physical) (byteSigningProgram secret (PublicPhysical.query u) log) =
          (simulateQ (Signing.signingImpl p256XModOrder p256Generator
            (InnerDigestSigning.p256Representative ∘ physical) secret)
            (Signing.ReplayAuxiliary.resolve (Aux := InnerDigestNative.DigestPort) physical u)).run log := by
      cases u with
      | inl request =>
        exact Signing.DigestReplay.fixedImpl p256XModOrder p256Generator InnerDigestSigning.p256Representative
          secret physical (Physical.query request) log
      | inr key =>
        change simulateQ (Signing.Table.fixed physical)
          ((StateT.lift (raw key) : StateT SigningLog (OracleComp Raw) BindingDigest).run log) =
            (simulateQ (Signing.signingImpl p256XModOrder p256Generator
              (InnerDigestSigning.p256Representative ∘ physical) secret) (pure (physical key))).run log
        simp only [StateT.run_lift, raw, simulateQ_bind, simulateQ_spec_query, Signing.Table.fixed,
          pure_bind, simulateQ_pure, StateT.run_pure]
    rw [step, simulateQ_bind, port]
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    exact bind_congr fun z => ih z.1 z.2

/-- With one fixed SHA function this is the existing strong ECDSA trial,
with public evaluations available to the adversary through its raw port. -/
theorem fixed_eq (physical : ByteArray → BindingDigest) (adversary : Adversary) (secret : P256Scalar) :
    simulateQ (Signing.Table.fixed physical) (program adversary secret) =
      Signing.strongForgeTrial p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ physical)
        (fun Q => simulateQ (Signing.ReplayAuxiliary.resolve (Aux := InnerDigestNative.DigestPort) physical)
          (adversary Q)) secret := by
  classical
  simp only [program, simulateQ_bind, compiled_fixed, Signing.strongForgeTrial]
  rw [map_eq_bind_pure_comp]
  apply bind_congr
  rintro ⟨⟨msg,sig⟩,log⟩
  simp only [raw, simulateQ_spec_query, Signing.Table.fixed, pure_bind, simulateQ_pure, Function.comp_apply]
  rfl

/-- The lazy public-table trial is the mixture of the ordinary strong
experiments over a common completion of the reachable SHA addresses. The
same completion answers earlier public queries and checks signatures. -/
theorem trial_eq_fixed_mixture (adversary : Adversary) (secret : P256Scalar) (initial : Cache) :
    ∃ keys : List ByteArray, trial adversary secret initial =ᵈ
      (Signing.Table.prefill (fun _ => $ᵗ BindingDigest) keys initial >>= fun cache =>
        let shaFn := fun key => (cache key).getD 0
        Signing.strongForgeTrial p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ shaFn)
          (fun Q => simulateQ (Signing.ReplayAuxiliary.resolve (Aux := InnerDigestNative.DigestPort) shaFn)
            (adversary Q)) secret) := by
  obtain ⟨keys, covers⟩ := Signing.Table.finiteKeys (program adversary secret)
  exact ⟨keys, by simpa only [trial,fixed_eq] using
    (Signing.Table.fixedTableFrom (fun _ => $ᵗ BindingDigest) (program adversary secret) keys 0 initial covers).symm⟩

/-- For every pair of original and replay callbacks, the shared-table strong
score is the byte-message challenger applied to a public-key-only adversary. -/
theorem replay_eq (secret : P256Scalar) (shake : ByteArray → Prefix128) (client : ReplayClient)
    (fallback : ByteArray) : strongProgram secret shake client fallback =
      program (externalLateAdversary shake client fallback) secret :=
  strongProgram_via_byte secret shake client fallback

/-- The probability of a fresh original-log recovery is bounded by the
ordinary public-SHA strong trial and the probability that a replay signs
with the same nonce point up to sign. No programming error enters this
comparison, since both experiments already use the same physical table. -/
theorem recovered_le_byteTrial (secret : P256Scalar) (hSecret : secret ≠ 0) (shake : ByteArray → Prefix128)
    (client : ReplayClient) (fallback : ByteArray) (initial : Cache) (q : Nat)
    (budget : ∀ st, IsQueryBoundP (client.replays (secret • p256Generator) st)
      (fun t => physicalSignCost t = true) q) :
    Pr{let z ← Signing.Table.run (fun _ => $ᵗ BindingDigest) (lateProgram secret shake client fallback) initial}[observedOriginalWin secret z] ≤
      Pr{let b ← trial (externalLateAdversary shake client fallback) secret initial}[b = true] +
        q * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) := by
  unfold trial
  rw [← replay_eq]
  exact lateProgram_original_le_strong secret hSecret shake client fallback initial q budget

/-- A recovered original-log win in the chronological joint-target replay
is bounded by the ordinary public-SHA byte challenger. This transports the
recovery event through the joint router with its explicit programming loss. -/
theorem jointTargets_recovered_le_byteTrial {limbs reps : Nat} (fits : limbs * reps ≤ 65536)
    (secret : P256Scalar) (hSecret : secret ≠ 0) (shake : ByteArray → Prefix128)
    (client : ReplayClient) (fallback : ByteArray) (initial : Cache) (keys : Finset ByteArray)
    (covered : Covers keys initial) (qOriginal qReplays qReplaySign : Nat)
    (hOriginal : PFunctor.FreeM.IsChargeBound
      (client.original (secret • p256Generator)) clientShaCharge qOriginal)
    (hReplays : ∀ state, PFunctor.FreeM.IsChargeBound
      (client.replays (secret • p256Generator) state) clientShaCharge qReplays)
    (hSigns : ∀ state, IsQueryBoundP (client.replays (secret • p256Generator) state)
      (fun t => physicalSignCost t = true) qReplaySign) :
    let q := qOriginal + qReplays + 1
    let routed := Signing.Table.run (fun _ => $ᵗ Word48)
      (JointRouter.jointClient limbs reps (lateProgram secret shake client fallback) initial) (fun _ => none)
    Pr{let z ← routed}[∃ out, z.1 = some out ∧ observedOriginalWin secret out] ≤
      Pr{let b ← trial (externalLateAdversary shake client fallback) secret initial}[b = true] +
        qReplaySign * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) +
        (q : ℝ≥0∞) * stageLoss (keys.card + 4*q) 0 := by
  intro q routed
  have charged := lateProgram_sha_budget secret shake client fallback qOriginal qReplays hOriginal hReplays
  have hop := (JointRouter.publicSha_jointTargets fits (lateProgram secret shake client fallback)
    q charged initial keys covered (observedOriginalWin secret)).2
  exact hop.trans (add_le_add
    (recovered_le_byteTrial secret hSecret shake client fallback initial qReplaySign hSigns) le_rfl)

open Classical in
/-- The enrollment secret is sampled once, independently of the initial SHA
cache. The same adversary, taking only the public key, works for every key.
An earlier public prefix can be supplied through the initial cache. -/
theorem randomKey_recovered_le_byteTrial (shake : ByteArray → Prefix128) (client : ReplayClient)
    (fallback : ByteArray) (initial : Cache) (q : Nat)
    (budget : ∀ (secret : {d : P256Scalar // d ≠ 0}) st,
      IsQueryBoundP (client.replays (secret.val • p256Generator) st) (fun t => physicalSignCost t = true) q) :
    let keys := Signing.sampleSigningKey P256Scalar
    let original := keys >>= fun s =>
      (fun z => decide (observedOriginalWin s.val z)) <$>
        Signing.Table.run (fun _ => $ᵗ BindingDigest) (lateProgram s.val shake client fallback) initial
    let physical := keys >>= fun s => trial (externalLateAdversary shake client fallback) s.val initial
    Pr{let b ← original}[b = true] ≤ Pr{let b ← physical}[b = true] +
      q * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) := by
  classical
  intro keys original physical
  let _ : MeasurableSpace {s : P256Scalar // s ≠ 0} := ⊤
  dsimp only [original,physical]
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  let loss : ℝ≥0∞ := q * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞))
  let prob := fun s : {s : P256Scalar // s ≠ 0} =>
    Pr{let b ← trial (externalLateAdversary shake client fallback) s.val initial}[b = true]
  calc _ ≤ ∫⁻ s, (prob s + loss) ∂evalDist keys := by
          apply MeasureTheory.lintegral_mono
          intro s
          simpa only [prEvent_map, decide_eq_true_eq] using
            recovered_le_byteTrial s.val s.property shake client fallback initial q (budget s)
       _ = (∫⁻ s, prob s ∂evalDist keys) + loss * evalDist keys Set.univ := by
          rw [MeasureTheory.lintegral_add_right _ measurable_const, MeasureTheory.lintegral_const]
       _ ≤ _ := add_le_add_right (mul_le_of_le_one_right' (evalDist_apply_univ_le_one keys)) _

end DeviceBinding.SharedShaReplay.PublicSigning
