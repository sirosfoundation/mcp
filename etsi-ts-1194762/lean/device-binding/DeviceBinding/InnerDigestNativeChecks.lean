-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CanonicalLiveAuthentication
import DeviceBinding.InnerDigestSigning

/-! # The canonical Star checks read one message digest

Compact acceptance and the selected local extractor depend on the message
hash only at the original statement's exact message bytes.
-/

namespace DeviceBinding

open Star Socket

set_option exponentiation.threshold 1024
set_option maxRecDepth 3500
set_option maxHeartbeats 3000000

variable {G1 Tom : Type} [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {limbs : Nat} {profile : Profile} {cfg : TransferConfig}
variable (order : ∀ Q : P256Point, p256Order • Q = 0)
variable (pg : PedGens G1) (GT HT : Tom) (f g : ByteArray → P256Scalar)

/-- The parsed verifier only reads the hash of the bytes in the statement. -/
theorem parsedDeviceVerify_congr_hash (stmt : PublicStatement G1)
    (first : DeviceAnnouncements G1 Tom stmt.commitments.length cfg.reps)
    (words : ChallengeWords profile stmt.commitments.length cfg.reps cfg.bc)
    (reply : DeviceResponses stmt.commitments.length cfg.reps) (h : f stmt.message = g stmt.message) :
    ParsedDeviceVerify order f pg.Y0 pg.Y1 GT HT cfg stmt first words reply ↔
      ParsedDeviceVerify order g pg.Y0 pg.Y1 GT HT cfg stmt first words reply := by
  constructor
  · intro hv
    exact ⟨hv.bitsFromRequest, hv.bitsAllowed, hv.validTransferConfig, hv.viewCount, hv.noncePointFinite,
      by simpa only [← h] using hv.messageHashNonzero, hv.nonceXNonzero,
      by simpa only [← h] using hv.linkCheck, hv.transferChecks, hv.onCurveCheck, hv.smChecks⟩
  · intro hv
    exact ⟨hv.bitsFromRequest, hv.bitsAllowed, hv.validTransferConfig, hv.viewCount, hv.noncePointFinite,
      by simpa only [h] using hv.messageHashNonzero, hv.nonceXNonzero,
      by simpa only [h] using hv.linkCheck, hv.transferChecks, hv.onCurveCheck, hv.smChecks⟩

theorem nativeDeviceChecks_congr_hash (s : DeviceSlotStatement G1 limbs)
    (π : NativeDeviceProof G1 Tom profile limbs cfg) (h : f s.val.message = g s.val.message) :
    nativeDeviceChecks order f pg GT HT s π ↔ nativeDeviceChecks order g pg GT HT s π := by
  unfold nativeDeviceChecks
  exact parsedDeviceVerify_congr_hash order pg GT HT f g s.val _ _ _ h

theorem nativeDeviceFS_checks_congr_hash (s : DeviceSlotStatement G1 limbs)
    (π : NativeDeviceProof G1 Tom profile limbs cfg) (h : f s.val.message = g s.val.message) :
    (nativeDeviceFS order f pg GT HT profile limbs cfg).checks s π =
      (nativeDeviceFS order g pg GT HT profile limbs cfg).checks s π := by
  classical
  change decide (nativeDeviceChecks order f pg GT HT s π) = decide (nativeDeviceChecks order g pg GT HT s π)
  have he := nativeDeviceChecks_congr_hash order pg GT HT f g s π h
  by_cases ha : nativeDeviceChecks order f pg GT HT s π
  · simp [ha, he.mp ha]
  · simp [ha, mt he.mpr ha]

private theorem extract_same_message_hash [DecidableEq Tom] (s : DeviceSlotStatement G1 limbs)
    (π π' : NativeDeviceProof G1 Tom profile limbs cfg)
    (a : nativeDeviceChecks order f pg GT HT s π) (b : nativeDeviceChecks order g pg GT HT s π)
    (hc : Compatible π.2.2 π'.2.2) (h : f s.val.message = g s.val.message) :
    nativeDeviceExtract s π π' a hc = nativeDeviceExtract s π π' b hc := by
  obtain ⟨stmt, hc'⟩ := s
  subst limbs
  unfold nativeDeviceExtract parsedDeviceExtract
  dsimp only
  split
  · rename_i hissued
    have same := show parsedExtractionData a π'.1.reply hc hissued =
        parsedExtractionData b π'.1.reply hc hissued from by
      unfold parsedExtractionData
      dsimp only
      change f stmt.message = g stmt.message at h
      rw [h]
    exact congrArg (fun data : ParsedExtractionData =>
      (match data.collisions.find? (fun col => @decide _ (by unfold ValidTomCollision; infer_instance : Decidable (ValidTomCollision GT HT col))) with
        | some col => .inr col
        | none => .inl ((transferFamily hc.2.2.1 π.1.reply π'.1.reply).map TransferOpenings.blsPair,
          data.signature) : DeviceSignatureResult)) same
  · rfl

/-- Selection keeps the same recovered signature or collision whenever the
functions agree on the statement's exact message. -/
theorem nativeDeviceExt_congr_hash (s : DeviceSlotStatement G1 limbs)
    (π π' : NativeDeviceProof G1 Tom profile limbs cfg) (h : f s.val.message = g s.val.message) :
    nativeDeviceExt order f pg GT HT profile limbs cfg s π π' =
      nativeDeviceExt order g pg GT HT profile limbs cfg s π π' := by
  classical
  unfold nativeDeviceExt
  have he : CompatPair (nativeDeviceFS order f pg GT HT profile limbs cfg)
      (deviceDerivedSlot profile limbs cfg.reps cfg.bc).toPair s π π' ↔
    CompatPair (nativeDeviceFS order g pg GT HT profile limbs cfg)
      (deviceDerivedSlot profile limbs cfg.reps cfg.bc).toPair s π π' := by
    change (_ ∧ _ ∧ _) ∧ _ ↔ (_ ∧ _ ∧ _) ∧ _
    rw [nativeDeviceFS_checks_congr_hash order pg GT HT f g s π h,
      nativeDeviceFS_checks_congr_hash order pg GT HT f g s π' h]
    rfl
  split
  · rename_i ha
    rw [dite_eq_left (he.mp ha)]
    exact extract_same_message_hash order pg GT HT f g s π π' _ _ _ h
  · rename_i ha
    rw [dite_eq_right (ha ∘ he.mpr)]
    rfl

namespace CanonicalFourSlot

open Signing

variable {Out : Type} {coreCount L : Nat}
variable {codec : DeviceCanonicalCodecs G1 Tom limbs cfg.reps coreCount}
variable (device : CanonicalDevicePort codec Out) (scalar : Fin 3 → ScalarVerifierPort Out)
variable (ok : Out → Bool)

local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc
local notation "Output" => Out × (Fin 4 → Answer)
local notation "Candidate" => (Output × Signing.Log P256Scalar ByteArray)
local notation "Scene(" h ")" => setting (profile := profile) codec scalar device order h pg GT HT ok

/-- The active message is the exact byte string already used as the logical
binding key. -/
theorem verRun_congr_message_hash {q : Nat} (i : Fin 4) (r : RunOut 4 q Candidate)
    (x : Answer) (h : f (device.statement r.out.1.1).val = g (device.statement r.out.1.1).val) :
    verRun (loggedSetting Scene(f)) i r x = verRun (loggedSetting Scene(g)) i r x := by
  fin_cases i
  · rfl
  · rfl
  · rfl
  · have hc := nativeDeviceFS_checks_congr_hash order pg GT HT f g
      (codec.nativeStatement (device.statement r.out.1.1) cfg.bx)
      (codec.toMixed (device.statement r.out.1.1)
        ⟨device.first r.out.1.1, device.response r.out.1.1, r.out.1.2 3⟩).1 h
    exact congrArg (fun b => b && decide (r.out.1.2 3 = x)) hc

/-- The full positional acceptance test uses the same one-message locality. -/
theorem accRun_congr_message_hash {q : Nat} (c : Fin (q + 4) → Answer) (r : RunOut 4 q Candidate)
    (h : f (device.statement r.out.1.1).val = g (device.statement r.out.1.1).val) :
    accRun (loggedSetting Scene(f)) c r = accRun (loggedSetting Scene(g)) c r := by
  unfold accRun
  change (ok r.out.1.1 && _) = (ok r.out.1.1 && _)
  congr 1
  apply congrArg (List.all (List.finRange 4))
  funext i
  cases hi : r.idx i with
  | none => rfl
  | some j =>
    change (decide (r.idx i = some j) && verRun (loggedSetting Scene(f)) i r (c j)) =
      (decide (r.idx i = some j) && verRun (loggedSetting Scene(g)) i r (c j))
    rw [verRun_congr_message_hash order pg GT HT f g device scalar ok _ _ _ h]

variable {I : Issuer BLSScalar G1 L}
variable (core : ScalarCorePort (scalar 0) I pg) (plugins : (i : Fin 2) → ScalarPluginPort (scalar i.succ) pg)

/-- Both sides select the same typed outcome from the actual fourth-slot pair. -/
theorem selectedDeviceResult_congr_message_hash (o : Output) (π₂ : (i : Fin 4) → Proof (profile := profile) codec scalar i)
    (h : f (device.statement o.1).val = g (device.statement o.1).val) :
    selectedDeviceResult device scalar order f pg GT HT ok core plugins o π₂ =
      selectedDeviceResult device scalar order g pg GT HT ok core plugins o π₂ := by
  exact nativeDeviceExt_congr_hash order pg GT HT f g
    (codec.nativeStatement (device.statement o.1) cfg.bx)
    (codec.toMixed (device.statement o.1) ⟨device.first o.1, device.response o.1, o.2 3⟩).1
    (codec.toMixed (device.statement o.1) (π₂ 3)).1 h

end CanonicalFourSlot

end DeviceBinding
