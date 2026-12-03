-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.NoncePointPrivacy
import DeviceBinding.ChallengeBound

/-! # Public salted signing with bounded retries

Condition on the already prepared public statement and the digest function.
Every attempt draws a fresh independent 32-octet `nh` and uses SHA-256's
big-endian 256-bit result reduced modulo the P-256 order. The distribution
retains the successful `nh` alongside `K`, or the final cap exhaustion.
The digest function can be arbitrary and the two experiments share it.
-/

namespace DeviceBinding

open OracleComp OracleSpec ENNReal MeasureTheory

set_option exponentiation.threshold 1024

/-- The 32-octet salt interpreted as a fixed-width, big-endian word. -/
abbrev DeviceSignatureSalt := Fin (2 ^ 256)

/-- `OS2IP(SHA256(msg)) mod n` at the decoder's SHA-256 word boundary. -/
def deviceSignatureRepresentative (digest : BindingDigest) : P256Scalar := (digest.val : P256Scalar)

@[simp] theorem deviceSignatureRepresentative_val (digest : BindingDigest) :
    (deviceSignatureRepresentative digest).val = digest.val % p256Order := ZMod.val_natCast _ _

/-- Public output of a `DeviceSignature` attempt. The caller builds the tagged
message from the fixed public statement, public verifier nonce and sampled salt. -/
noncomputable def saltedSignatureAttempt
    (attempt : P256Scalar → ProbComp (Option P256Point))
    (message : DeviceSignatureSalt → ByteArray) (digest : ByteArray → BindingDigest) :
    ProbComp (Option (DeviceSignatureSalt × P256Point)) := do
  let salt ← $ᵗ DeviceSignatureSalt
  Option.map (salt, ·) <$> attempt (deviceSignatureRepresentative (digest (message salt)))

/-- Fresh attempts continue only when the previous attempt returned `none`.
The cap counts all attempts, including the first one. -/
noncomputable def cappedDeviceSignature {A : Type}
    (attempt : ProbComp (Option A)) : Nat → ProbComp (Option A)
  | 0 => pure none
  | n + 1 => do
    match ← attempt with
    | none => cappedDeviceSignature attempt n
    | some output => pure (some output)

private theorem saltedSignatureAttempt_tv {d : P256Scalar} (hd : d ≠ 0)
    (message : DeviceSignatureSalt → ByteArray) (digest : ByteArray → BindingDigest) :
    letI : MeasurableSpace (Option (DeviceSignatureSalt × P256Point)) := ⊤
    measureETVDist (saltedSignatureAttempt (deviceSignaturePointAttempt d) message digest)
      (saltedSignatureAttempt idealDeviceSignaturePointAttempt message digest) ≤
      8 / ((p256Order - 5 : Nat) : ℝ≥0∞) := by
  let : MeasurableSpace DeviceSignatureSalt := ⊤
  let : MeasurableSpace (Option P256Point) := ⊤
  let : MeasurableSpace (Option (DeviceSignatureSalt × P256Point)) := ⊤
  unfold saltedSignatureAttempt
  refine (measureETVDist_bind_bind_le_lintegral _ _ _ Measurable.of_discrete Measurable.of_discrete
    (fun _ => 8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) (ae_of_all _ fun salt => ?_)).trans ?_
  · let h := deviceSignatureRepresentative (digest (message salt))
    let tag := Option.map ((salt, ·) : P256Point → DeviceSignatureSalt × P256Point)
    change measureETVDist (tag <$> deviceSignaturePointAttempt d h)
      (tag <$> idealDeviceSignaturePointAttempt h) ≤ _
    exact (measureETVDist_map_le (deviceSignaturePointAttempt d h)
      (idealDeviceSignaturePointAttempt h) tag Measurable.of_discrete).trans (deviceSignaturePointAttempt_tv hd h)
  · rw [lintegral_const]
    exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)

/-- Changing the per-attempt distribution by at most `δ` changes the output
or cap exhaustion after `n` attempts by at most `n * δ`. -/
private theorem cappedDeviceSignature_tv {real ideal : ProbComp (Option (DeviceSignatureSalt × P256Point))}
    {δ : ℝ≥0∞} (h : letI : MeasurableSpace (Option (DeviceSignatureSalt × P256Point)) := ⊤
      measureETVDist real ideal ≤ δ) (n : Nat) :
    letI : MeasurableSpace (Option (DeviceSignatureSalt × P256Point)) := ⊤
    measureETVDist (cappedDeviceSignature real n) (cappedDeviceSignature ideal n) ≤ n * δ := by
  let : MeasurableSpace (Option (DeviceSignatureSalt × P256Point)) := ⊤
  induction n with
  | zero => simp [cappedDeviceSignature, measureETVDist_self]
  | succ n ih =>
    unfold cappedDeviceSignature
    refine (measureETVDist_bind_bind_le_add_lintegral _ _ _ _ Measurable.of_discrete Measurable.of_discrete
      (fun _ => (n : ℝ≥0∞) * δ) (ae_of_all _ fun x => ?_)).trans ?_
    · cases x
      · exact ih
      · rw [measureETVDist_self]
        exact zero_le
    · calc
        _ ≤ δ + (n : ℝ≥0∞) * δ := by
          rw [lintegral_const]
          exact add_le_add h (mul_le_of_le_one_right' (evalDist_apply_univ_le_one _))
        _ = _ := by push_cast; ring

/-- The public `(nh, K)` and final-abort distribution of the honest raw signer
is close to the key-independent simulator with the same digest and cap.
This holds for any fixed hash function and tagged-message construction. -/
theorem cappedDeviceSignaturePoint_tv {d : P256Scalar} (hd : d ≠ 0)
    (message : DeviceSignatureSalt → ByteArray) (digest : ByteArray → BindingDigest) (n : Nat) :
    letI : MeasurableSpace (Option (DeviceSignatureSalt × P256Point)) := ⊤
    measureETVDist (cappedDeviceSignature (saltedSignatureAttempt (deviceSignaturePointAttempt d) message digest) n)
      (cappedDeviceSignature (saltedSignatureAttempt idealDeviceSignaturePointAttempt message digest) n) ≤
      n * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) :=
  cappedDeviceSignature_tv (saltedSignatureAttempt_tv hd message digest) n

/-- Fraction of the 32-octet salts whose actual representative is zero for
this fixed tagged message construction and digest function. -/
noncomputable def zeroRepresentativeMass (message : DeviceSignatureSalt → ByteArray)
    (digest : ByteArray → BindingDigest) : ℝ≥0∞ :=
  Pr{let salt ← $ᵗ DeviceSignatureSalt}[deviceSignatureRepresentative (digest (message salt)) = 0]

private theorem idealSaltedSignatureAttempt_abort (message : DeviceSignatureSalt → ByteArray)
    (digest : ByteArray → BindingDigest) :
    Pr{let x ← saltedSignatureAttempt idealDeviceSignaturePointAttempt message digest}[x = none] =
      zeroRepresentativeMass message digest := by
  unfold saltedSignatureAttempt zeroRepresentativeMass
  rw [prEvent_bind_eq_tsum]
  conv_rhs => rw [← bind_pure ($ᵗ DeviceSignatureSalt), prEvent_bind_eq_tsum]
  refine tsum_congr fun salt => ?_
  congr 1
  by_cases h : deviceSignatureRepresentative (digest (message salt)) = 0
  · simp [idealDeviceSignaturePointAttempt, h]
  · simp [idealDeviceSignaturePointAttempt, h]

/-- The ideal abort probability is the chance that all sampled salts had zero
representatives. The mass is measured under the fixed digest function. -/
theorem cappedIdealDeviceSignaturePoint_abort (message : DeviceSignatureSalt → ByteArray)
    (digest : ByteArray → BindingDigest) (n : Nat) :
    Pr{let x ← cappedDeviceSignature (saltedSignatureAttempt idealDeviceSignaturePointAttempt message digest) n}[x = none] = zeroRepresentativeMass message digest ^ n := by
  let attempt := saltedSignatureAttempt idealDeviceSignaturePointAttempt message digest
  change Pr{let x ← cappedDeviceSignature attempt n}[x = none] = _
  induction n with
  | zero => simp [cappedDeviceSignature]
  | succ n ih =>
    unfold cappedDeviceSignature
    rw [prEvent_bind_eq_mul_of_unique (x := none) (y := none), ih,
      idealSaltedSignatureAttempt_abort, pow_succ, mul_comm]
    intro x _ hx
    cases x
    · rfl
    · simp at hx

/-- A real cap exhaustion is bounded by the ideal all-zero event and the
explicit signature-stage statistical error. -/
theorem cappedDeviceSignaturePoint_abort_le {d : P256Scalar} (hd : d ≠ 0)
    (message : DeviceSignatureSalt → ByteArray) (digest : ByteArray → BindingDigest) (n : Nat) :
    Pr{let x ← cappedDeviceSignature (saltedSignatureAttempt (deviceSignaturePointAttempt d) message digest) n}[x = none] ≤ zeroRepresentativeMass message digest ^ n + n * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) := by
  let : MeasurableSpace (Option (DeviceSignatureSalt × P256Point)) := ⊤
  refine (prEvent_le_prEvent_add_measureETVDist _
    (cappedDeviceSignature (saltedSignatureAttempt idealDeviceSignaturePointAttempt message digest) n)
    (· = none) Measurable.of_discrete).trans ?_
  exact add_le_add (cappedIdealDeviceSignaturePoint_abort message digest n).le
    (cappedDeviceSignaturePoint_tv hd message digest n)

/-- A public signature output hits a specified list through its exact point. -/
def deviceSignaturePointIn (known : List P256Point) : Option (DeviceSignatureSalt × P256Point) → Prop
  | none => False
  | some (_, K) => K ∈ known

/-- Retrying a zero representative does not amplify the ideal point's hit
probability. The public point draw remains independent of the selected salt. -/
theorem cappedIdealDeviceSignaturePoint_known_le (message : DeviceSignatureSalt → ByteArray)
    (digest : ByteArray → BindingDigest) (known : List P256Point) (n : Nat) :
    Pr{let x ← cappedDeviceSignature (saltedSignatureAttempt idealDeviceSignaturePointAttempt message digest) n}[
      deviceSignaturePointIn known x] ≤ known.length / ((p256Order - 5 : Nat) : ℝ≥0∞) := by
  induction n with
  | zero => simp [cappedDeviceSignature, deviceSignaturePointIn]
  | succ n ih =>
    unfold cappedDeviceSignature saltedSignatureAttempt
    rw [bind_assoc]
    refine prEvent_bind_le_of_forall_le _ _ _ (fun salt => ?_)
    by_cases hz : deviceSignatureRepresentative (digest (message salt)) = 0
    · simpa only [saltedSignatureAttempt, idealDeviceSignaturePointAttempt, ite_eq_left hz,
        map_pure, Option.map_none, pure_bind] using ih
    · simp only [idealDeviceSignaturePointAttempt, ite_eq_right hz, Functor.map_map, bind_map_left,
        Option.map_some, prEvent_norm, deviceSignaturePointIn]
      exact idealNoncePoint_known_le known

/-- A fixed list of prior root-query points can match the real capped signature
point only with the public guessing probability plus the signature-stage
statistical loss. This addresses prior queries via their point component. -/
theorem cappedDeviceSignaturePoint_known_le {d : P256Scalar} (hd : d ≠ 0)
    (message : DeviceSignatureSalt → ByteArray) (digest : ByteArray → BindingDigest)
    (known : List P256Point) (n : Nat) :
    Pr{let x ← cappedDeviceSignature (saltedSignatureAttempt (deviceSignaturePointAttempt d) message digest) n}[
      deviceSignaturePointIn known x] ≤ known.length / ((p256Order - 5 : Nat) : ℝ≥0∞) +
        n * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) := by
  let : MeasurableSpace (Option (DeviceSignatureSalt × P256Point)) := ⊤
  refine (prEvent_le_prEvent_add_measureETVDist _
    (cappedDeviceSignature (saltedSignatureAttempt idealDeviceSignaturePointAttempt message digest) n)
    (deviceSignaturePointIn known) Measurable.of_discrete).trans ?_
  exact add_le_add (cappedIdealDeviceSignaturePoint_known_le message digest known n)
    (cappedDeviceSignaturePoint_tv hd message digest n)

private theorem cappedSuccess_supported {A : Type} {attempt : ProbComp (Option A)}
    {n : Nat} {out : A}
    (ho : some out ∈ support (cappedDeviceSignature attempt n)) : some out ∈ support attempt := by
  induction n with
  | zero => simp [cappedDeviceSignature] at ho
  | succ n ih =>
    rw [cappedDeviceSignature, mem_support_bind_iff] at ho
    obtain ⟨step, hstep, ho⟩ := ho
    cases step with
    | none => exact ih ho
    | some candidate =>
      have he : some out = some candidate := by simpa only [support_pure, Set.mem_singleton_iff] using ho
      exact he ▸ hstep

/-- A successful capped output supplies the exact local verifier's public
signature-stage checks on its own selected salt and digest. -/
theorem cappedDeviceSignaturePoint_supported {d : P256Scalar} (hd : d ≠ 0)
    (message : DeviceSignatureSalt → ByteArray) (digest : ByteArray → BindingDigest) (n : Nat)
    {salt : DeviceSignatureSalt} {K : P256Point}
    (h : some (salt, K) ∈ support
      (cappedDeviceSignature (saltedSignatureAttempt (deviceSignaturePointAttempt d) message digest) n)) :
    let h := deviceSignatureRepresentative (digest (message salt))
    K ≠ 0 ∧ h ≠ 0 ∧ p256XModOrder K ≠ 0 ∧ ¬ signatureChordExceptional d h K := by
  have h := cappedSuccess_supported h
  rw [saltedSignatureAttempt, mem_support_bind_iff] at h
  obtain ⟨nh, _, h⟩ := h
  rw [support_map] at h
  obtain ⟨r, hr, he⟩ := h
  cases r with
  | none => cases he
  | some P =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    exact deviceSignaturePointAttempt_supported hd hr

/-- Every successful public simulated signature supplies the exact public
nonce-point and representative checks at its selected salt. -/
theorem cappedIdealDeviceSignaturePoint_supported
    (message : DeviceSignatureSalt → ByteArray) (digest : ByteArray → BindingDigest) (n : Nat)
    {salt : DeviceSignatureSalt} {K : P256Point}
    (ho : some (salt, K) ∈ support
      (cappedDeviceSignature (saltedSignatureAttempt idealDeviceSignaturePointAttempt message digest) n)) :
    let h := deviceSignatureRepresentative (digest (message salt))
    K ≠ 0 ∧ h ≠ 0 ∧ p256XModOrder K ≠ 0 := by
  have h := cappedSuccess_supported ho
  rw [saltedSignatureAttempt, mem_support_bind_iff] at h
  obtain ⟨nh, _, h⟩ := h
  rw [support_map] at h
  obtain ⟨r, hr, he⟩ := h
  cases r with
  | none => cases he
  | some P =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    unfold idealDeviceSignaturePointAttempt at hr
    split at hr
    · simp at hr
    · rename_i hNonzero
      rw [support_map] at hr
      obtain ⟨Q, hQ, hPQ⟩ := hr
      obtain rfl := Option.some.inj hPQ
      obtain ⟨hn, hx⟩ := idealNoncePoint_supported hQ
      exact ⟨hn, hNonzero, hx⟩

private theorem cappedDeviceSignature_map {A B : Type} (f : A → B) (attempt : ProbComp (Option A)) (n : Nat) :
    Option.map f <$> cappedDeviceSignature attempt n = cappedDeviceSignature (Option.map f <$> attempt) n := by
  induction n with
  | zero => simp [cappedDeviceSignature]
  | succ n ih =>
    simp only [cappedDeviceSignature, map_bind, bind_map_left]
    refine bind_congr fun x => ?_
    cases x
    · exact ih
    · simp

/-- The selected public salt and point, together with the private scale by
which the linked point is multiplied from `K`. -/
abbrev DeviceSignatureWithScale := DeviceSignatureSalt × P256Point × P256Scalar

/-- One fresh raw signing attempt with its salt and private link scale. -/
noncomputable def saltedSignatureWithScale (d : P256Scalar)
    (message : DeviceSignatureSalt → ByteArray) (digest : ByteArray → BindingDigest) :
    ProbComp (Option DeviceSignatureWithScale) := do
  let salt ← $ᵗ DeviceSignatureSalt
  Option.map (salt, ·) <$> deviceSignatureAttemptWithScale d (deviceSignatureRepresentative (digest (message salt)))

/-- The same capped signature stage with the honest private response scalar
retained to generate the link and scalar-multiplication proof. -/
noncomputable def cappedDeviceSignatureWithScale (d : P256Scalar)
    (message : DeviceSignatureSalt → ByteArray) (digest : ByteArray → BindingDigest) (n : Nat) :
    ProbComp (Option DeviceSignatureWithScale) :=
  cappedDeviceSignature (saltedSignatureWithScale d message digest) n

/-- The public readback of the private signature-stage result. -/
def deviceSignaturePublic (sig : DeviceSignatureWithScale) : DeviceSignatureSalt × P256Point :=
  (sig.1, sig.2.1)

/-- The witness-retaining stage has exactly the proved capped public law. -/
theorem cappedDeviceSignatureWithScale_projection (d : P256Scalar)
    (message : DeviceSignatureSalt → ByteArray) (digest : ByteArray → BindingDigest) (n : Nat) :
    Option.map deviceSignaturePublic <$> cappedDeviceSignatureWithScale d message digest n =
      cappedDeviceSignature (saltedSignatureAttempt (deviceSignaturePointAttempt d) message digest) n := by
  unfold cappedDeviceSignatureWithScale
  rw [cappedDeviceSignature_map]
  apply congrArg (fun attempt : ProbComp (Option (DeviceSignatureSalt × P256Point)) => cappedDeviceSignature attempt n)
  unfold saltedSignatureWithScale saltedSignatureAttempt
  rw [map_bind]
  refine bind_congr fun salt => ?_
  rw [← deviceSignatureAttemptWithScale_projection d (deviceSignatureRepresentative (digest (message salt)))]
  simp only [Functor.map_map]
  apply congrArg (fun f : Option (P256Point × P256Scalar) → Option (DeviceSignatureSalt × P256Point) =>
    f <$> deviceSignatureAttemptWithScale d (deviceSignatureRepresentative (digest (message salt))))
  funext x
  cases x <;> rfl

/-- The public representative belongs to the emitted salt, and the private
scale is determined by the actual valid signature at that representative. -/
theorem cappedDeviceSignatureWithScale_supported {d : P256Scalar} (hd : d ≠ 0)
    (message : DeviceSignatureSalt → ByteArray) (digest : ByteArray → BindingDigest) (n : Nat)
    {salt : DeviceSignatureSalt} {K : P256Point} {zeta : P256Scalar}
    (ho : some (salt, K, zeta) ∈ support (cappedDeviceSignatureWithScale d message digest n)) :
    let h := deviceSignatureRepresentative (digest (message salt))
    let _ := p256ScalarModule p256_order_annihilates
    ∃ sig : Signing.Signature P256Scalar,
      SignatureValid p256XModOrder p256Generator (d • p256Generator) h sig.1 sig.2 ∧
      Signing.verificationPoint p256Generator (d • p256Generator) h sig = K ∧
      zeta = sig.2 / sig.1 ∧ h ≠ 0 ∧ ¬ signatureChordExceptional d h K := by
  have h := cappedSuccess_supported ho
  rw [saltedSignatureWithScale, mem_support_bind_iff] at h
  obtain ⟨nh, _, h⟩ := h
  rw [support_map] at h
  obtain ⟨r, hr, he⟩ := h
  rcases r with _ | ⟨p, z⟩
  · cases he
  · obtain ⟨rfl, hp⟩ := Prod.mk.inj (Option.some.inj he)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    exact deviceSignatureAttemptWithScale_supported hd hr

end DeviceBinding
