-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CanonicalLiveAuthentication
import DeviceBinding.SigningAdversaryBudget
import Socket.Proofs.Unforge.Main

namespace DeviceBinding.Signing

open OracleComp OracleSpec

open Classical in
/-- Uniform enrollment secret, using the same sampler as the ordinary strong game. -/
noncomputable def sampleSigningKey (F : Type) [Field F] [Fintype F] :
    ProbComp {d : F // d ≠ 0} :=
  let _ : Nonempty {d : F // d ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  let _ := SampleableType.ofFintype {d : F // d ≠ 0}
  $ᵗ {d : F // d ≠ 0}

section StrongGame

variable {F P Msg : Type} [Field F] [Fintype F] [AddCommGroup P] [Module F P]
variable (xModOrder : P → F) (G : P) (hash : Msg → F)
variable (adv : P → OracleComp (SigningSpec F Msg) (Msg × Signature F))

open Classical in
/-- The strong game after its hidden signing key has been sampled. -/
noncomputable def strongForgeTrial (d : F) : ProbComp Bool :=
  (fun z => decide (StrongWin xModOrder G (d • G) hash z.2 z.1.1 z.1.2)) <$>
    (simulateQ (signingImpl xModOrder G hash d) (adv (d • G))).run []

theorem strongForgeTrial_prEvent (d : F) :
    Pr{let b ← (strongForgeTrial xModOrder G hash adv d)}[b = true] =
      Pr{let z ← ((simulateQ (signingImpl xModOrder G hash d) (adv (d • G))).run [])}[
        StrongWin xModOrder G (d • G) hash z.2 z.1.1 z.1.2] := by
  simp [strongForgeTrial, prEvent_norm]

theorem strongForgeExperiment_eq :
    strongForgeExperiment xModOrder G hash adv =
      (sampleSigningKey F >>= fun d => strongForgeTrial xModOrder G hash adv d.val) := by
  simp only [strongForgeExperiment, sampleSigningKey, strongForgeTrial]
  congr 1
  funext d
  rw [map_eq_bind_pure_comp]
  rfl

end StrongGame
end DeviceBinding.Signing

namespace DeviceBinding.CanonicalFourSlot

open OracleComp OracleSpec ENNReal Rewinding Star Socket

set_option exponentiation.threshold 1024

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable {codec : DeviceCanonicalCodecs G1 Tom limbs cfg.reps coreCount}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable (device : CanonicalDevicePort codec Out) (scalar : Fin 3 → ScalarVerifierPort Out)
variable (messageHash : ByteArray → P256Scalar) (pg : PedGens G1) (GT HT : Tom) (ok : Out → Bool)
variable {I : Issuer BLSScalar G1 L}
variable (core : ScalarCorePort (scalar 0) I pg) (plugins : (i : Fin 2) → ScalarPluginPort (scalar i.succ) pg)

local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc
local notation "Output" => Out × (Fin 4 → Answer)
local notation "S" => setting (profile := profile) codec scalar device p256_order_annihilates messageHash pg GT HT ok
local notation "X" => socket (profile := profile) codec scalar device p256_order_annihilates messageHash pg GT HT ok core plugins

/-- The single capped signing adversary used at every public enrollment key. -/
noncomputable def authenticationSigningAdversary
    (P : P256Point → OracleComp (Signing.WithSigner Key Answer P256Scalar ByteArray) Output)
    (q T : ℕ) (fallback : ByteArray) :
    P256Point → OracleComp (Signing.SigningSpec P256Scalar ByteArray) (ByteArray × Signing.Signature P256Scalar) :=
  Signing.lateForgeryReduction
    (Signing.firstAcceptingLiveSigningClient S P (X).slot q T
      (fun _ r => authenticationTarget (profile := profile) device r.out.1)
      (fun raw => raw.bind (fun o => authenticationRecover (profile := profile)
        device scalar messageHash pg GT HT ok core plugins o.1.1 o.2))) fallback

/-- All signing forwards in the random-key reduction include the charged original pass. -/
theorem authenticationSigningAdversary_budget
    (P : P256Point → OracleComp (Signing.WithSigner Key Answer P256Scalar ByteArray) Output)
    (q T per : ℕ) (fallback : ByteArray) (Q : P256Point)
    (hp : IsQueryBoundP (P Q) (fun t => t.isRight = true) per) :
    IsQueryBoundP (authenticationSigningAdversary device scalar messageHash pg GT HT ok core plugins
      P q T fallback Q) (fun t => t.isRight = true) ((T + 1) * per) :=
  Signing.firstAcceptingLiveSigningAdversary_budget S (X).slot P q T per Q fallback _ _ hp

variable [DecidableEq G1] [DecidableEq Tom]

private theorem regroupAuthenticationTerms (loss broken strong collision tail : ℝ≥0∞) :
    loss + broken + strong + collision + tail = broken + (loss + collision + tail) + strong := by
  ac_rfl

set_option maxHeartbeats 800000 in
open Classical in
/-- Average the typed canonical bound over uniform nonzero enrollment secrets.
The public-key-only prover and capped strong adversary are shared by all keys,
and the actual extraction breaks are averaged under the same secret law. -/
theorem randomKeyPresentationAuthentication
    (hwired : (X).Wired) (k : I.K) (schemaWidth : Nat)
    (enrollment : ∀ d : {d : P256Scalar // d ≠ 0}, DeviceEnrollment cfg.bx (d.val • p256Generator))
    (issued : {d : P256Scalar // d ≠ 0} → List (PresentationIssuance L))
    (hscope : ∀ d o, ok o = true → core.pk ((scalar 0).statement o) = I.pk k →
      SingleEnrollmentIssuances (codec := codec) scalar pg core (enrollment d) (issued d) o)
    (P : P256Point → OracleComp (Signing.WithSigner Key Answer P256Scalar ByteArray) Output)
    (q T per : ℕ) (hT : 0 < T)
    (hq : ∀ d : {d : P256Scalar // d ≠ 0},
      IsQueryBoundP (P (d.val • p256Generator)) (fun t => Signing.isChallenge t = true) q)
    (hp : ∀ d : {d : P256Scalar // d ≠ 0},
      IsQueryBoundP (P (d.val • p256Generator)) (fun t => t.isRight = true) per)
    (fallback : ByteArray) :
    let keys := Signing.sampleSigningKey P256Scalar
    let W := AuthenticationEligible (profile := profile) device scalar pg core k schemaWidth
    let verify := fun d : {d : P256Scalar // d ≠ 0} =>
      Signing.deviceRun p256XModOrder p256Generator messageHash d.val
        (Signing.signingVerify S (P (d.val • p256Generator)) q W)
    let breakTrial := fun d : {d : P256Scalar // d ≠ 0} =>
      (fun z => decide (Signing.pairBreak
        (AuthenticationBad (profile := profile) device scalar messageHash pg GT HT ok core plugins k (issued d))
        z.1)) <$>
        Signing.deviceRun p256XModOrder p256Generator messageHash d.val
          (Signing.signingExtract S (X).slot (P (d.val • p256Generator)) q)
    let adv := authenticationSigningAdversary device scalar messageHash pg GT HT ok core plugins P q T fallback
    Pr{let b ← (keys >>= verify)}[b = true] ≤
      ((q + 4) * fourEll profile limbs cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card Answer +
      Pr{let b ← (keys >>= breakTrial)}[b = true] +
      Pr{let b ← (Signing.strongForgeExperiment p256XModOrder p256Generator messageHash adv)}[b = true] +
      (T * per : ℕ) * (2 / ((p256Order - 9 : ℕ) : ℝ≥0∞)) + (1 + (q + 4 : ℝ≥0∞)) / (T : ℝ≥0∞) := by
  intro keys W verify breakTrial adv
  rw [Signing.strongForgeExperiment_eq]
  let constant := ((q + 4) * fourEll profile limbs cfg.reps cfg.bc : ℝ≥0∞) / Fintype.card Answer +
    (T * per : ℕ) * (2 / ((p256Order - 9 : ℕ) : ℝ≥0∞)) + (1 + (q + 4 : ℝ≥0∞)) / (T : ℝ≥0∞)
  let signTrial := fun d : {d : P256Scalar // d ≠ 0} =>
    Signing.strongForgeTrial p256XModOrder p256Generator messageHash adv d.val
  have hpoint : ∀ d ∈ support keys,
      Pr{let b ← (verify d)}[b = true] ≤
        Pr{let b ← (breakTrial d)}[b = true] + constant + Pr{let b ← (signTrial d)}[b = true] := by
    intro d _
    have h := livePresentationAuthentication device scalar messageHash pg GT HT ok core plugins hwired k
      schemaWidth d.val d.property (enrollment d) (issued d) (hscope d) P q T per hT (hq d) (hp d) fallback
    simp only [constant, signTrial, Signing.strongForgeTrial_prEvent]
    rw [← regroupAuthenticationTerms]
    simpa only [verify, breakTrial, adv, W, prEvent_norm, decide_eq_true_eq,
      Signing.cappedSigningAdvantage, authenticationSigningAdversary] using h
  have he := prEvent_bind_le_add3 keys verify breakTrial signTrial
    (· = true) (· = true) (· = true) constant hpoint
  rw [regroupAuthenticationTerms]
  exact he

end DeviceBinding.CanonicalFourSlot
