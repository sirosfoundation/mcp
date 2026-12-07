-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SignatureSaltPrivacy
import DeviceBinding.CanonicalDeviceKey

/-! # Prior logical root queries in the local device privacy experiment

All transfer candidates in a presentation reuse the successful signature
point. If one of their actual canonical logical keys was already queried,
its decoded point was already present in the prior query list. The event is
bounded once for the whole candidate list, without charging each candidate
for a separate draw of the signature point.
-/

namespace DeviceBinding

open OracleComp OracleSpec ENNReal

/-- Bound collisions with a fixed prior list of canonical logical root keys.
The continuation can adaptively generate any number of candidate keys, each
of which uses the sampled point in its decoded first message. This does not
address collisions among the new candidates or downstream digest reuse. -/
theorem cappedSignaturePriorRoot_hit_le {G1 Tom : Type} {limbs reps coreCount : Nat}
    (codec : DeviceCanonicalCodecs G1 Tom limbs reps coreCount) {d : P256Scalar} (hd : d ≠ 0)
    (message : DeviceSignatureSalt → ByteArray) (digest : ByteArray → BindingDigest) (n : Nat)
    (prior : List LogicalDeviceKey)
    (emit : DeviceSignatureSalt → P256Point → ProbComp (List LogicalDeviceKey))
    (htail : ∀ salt K keys, keys ∈ support (emit salt K) → ∀ key ∈ keys,
      ∃ tail, codec.readTail key.2 = some tail ∧ tail.noncePoint = K) :
    Pr{let keys ← (cappedDeviceSignature (saltedSignatureAttempt (deviceSignaturePointAttempt d) message digest) n
      >>= fun x => match x with | none => pure [] | some (salt, K) => emit salt K)}[
      ∃ key ∈ keys, key ∈ prior] ≤ prior.length / ((p256Order - 5 : Nat) : ℝ≥0∞) +
        n * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) := by
  let readPoint (key : LogicalDeviceKey) := (codec.readTail key.2).map DeviceAnnouncementTail.noncePoint
  let points := prior.filterMap readPoint
  let sign := cappedDeviceSignature (saltedSignatureAttempt (deviceSignaturePointAttempt d) message digest) n
  let keysAfter (x : Option (DeviceSignatureSalt × P256Point)) : ProbComp (List LogicalDeviceKey) :=
    match x with | none => pure [] | some (salt, K) => emit salt K
  change Pr{let keys ← sign >>= keysAfter}[∃ key ∈ keys, key ∈ prior] ≤ _
  refine (prEvent_bind_le_prEvent_of_support sign keysAfter (deviceSignaturePointIn points)
    (fun keys => ∃ key ∈ keys, key ∈ prior) ?_).trans ?_
  · rintro (_ | ⟨salt, K⟩) _ hb
    · simp [keysAfter]
    · refine prEvent_eq_zero_of_forall_mem_support (emit salt K) _ fun keys hkeys hit => ?_
      obtain ⟨key, hkey, hprior⟩ := hit
      obtain ⟨tail, hread, hK⟩ := htail salt K keys hkeys key hkey
      exact hb (List.mem_filterMap.mpr ⟨key, hprior, by simp [readPoint, hread, hK]⟩)
  · refine (cappedDeviceSignaturePoint_known_le hd message digest points n).trans (add_le_add ?_ le_rfl)
    exact ENNReal.div_le_div_right (by exact_mod_cast List.length_filterMap_le readPoint prior) _

end DeviceBinding
