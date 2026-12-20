-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ChallengeSlot
import DeviceBinding.LocalExtraction
import DeviceBinding.Meaning

/-! # The parsed verifier and the device socket meaning

Compatibility here is the actual derived socket slot's test on its two
answers. Local checks come from the parsed verifier. An accepted compatible
pair provides the socket's meaning, conditional on the issuance predicate for
the extracted openings, or an explicit Tom-256 collision. Outside issuance
the socket only requires openings and its implication about a witness is vacuous.
-/

namespace DeviceBinding

variable {G1 Tom : Type} [AddCommGroup G1] [Module BLSScalar G1]
  [AddCommGroup Tom] [Module TomScalar Tom]

noncomputable def parsedSocketMeaning (order : ∀ Q : P256Point, p256Order • Q = 0)
    (messageHash : ByteArray → P256Scalar) (GT HT : Tom) :
    Socket.Meaning BLSScalar G1 (PublicStatement G1) :=
  let _ : Module P256Scalar P256Point := p256ScalarModule order
  deviceMeaning (TF := TomScalar) ZMod.val messageHash p256CanonicalCoordinates p256Generator GT HT

variable {order : ∀ Q : P256Point, p256Order • Q = 0} {messageHash : ByteArray → P256Scalar}
  {pg : Socket.PedGens G1} {GT HT : Tom} {cfg : TransferConfig} {stmt : PublicStatement G1} {profile : Profile}
  {first : DeviceAnnouncements G1 Tom stmt.commitments.length cfg.reps}
  {c c' : BindingDigest × ChallengeWords profile stmt.commitments.length cfg.reps cfg.bc}
  {a b : DeviceResponses stmt.commitments.length cfg.reps}

/-- Issuance can be tested using finite limb bounds and the canonical curve congruence. -/
def deviceEncodingDecision (bx : Nat) (ms : List Nat) : Decidable (IsDeviceEncoding bx ms) := by
  unfold IsDeviceEncoding
  infer_instance

private def collisionDecision [DecidableEq Tom] (GT HT : Tom) (col : BindingCollision TomScalar) :
    Decidable (ValidTomCollision GT HT col) := by
  unfold ValidTomCollision
  infer_instance

/-- Use the least differing transfer and SM indices. Under issuance, scan the finite
list of transcript-derived Tom opening pairs and return the first collision.
If the scan finds none, the two selected SM responses determine the signature. -/
def parsedDeviceExtract [DecidableEq Tom]
    {u v : ChallengeWords profile stmt.commitments.length cfg.reps cfg.bc}
    (ha : ParsedDeviceVerify order messageHash pg.Y0 pg.Y1 GT HT cfg stmt first u a)
    (reply : DeviceResponses stmt.commitments.length cfg.reps) (compat : Compatible u v) :
    (parsedSocketMeaning (G1 := G1) order messageHash GT HT).Result :=
  let ops := (transferFamily compat.2.2.1 a reply).map TransferOpenings.blsPair
  let ms := ops.map fun op => op.1.val
  letI := deviceEncodingDecision stmt.limbBits ms
  if hiss : IsDeviceEncoding stmt.limbBits ms then
    let data := parsedExtractionData ha reply compat hiss
    match data.collisions.find? (fun col => @decide _ (collisionDecision GT HT col)) with
    | some col => .inr col
    | none => .inl (ops, data.signature)
  else .inl (ops, (0, 0))

/-- The selected openings bind a signature to the announced point whenever they are issued.
A collision result retains the same explicit pair of unequal openings. -/
def ParsedDeviceResultAt (order : ∀ Q : P256Point, p256Order • Q = 0)
    (messageHash : ByteArray → P256Scalar) (pg : Socket.PedGens G1) (GT HT : Tom)
    (stmt : PublicStatement G1) (K : P256Point) : (parsedSocketMeaning (G1 := G1) order messageHash GT HT).Result → Prop
  | .inl (ops, sig) => List.Forall₂ (Socket.Opens pg) stmt.commitments ops ∧
      (IsDeviceEncoding stmt.limbBits (ops.map fun op => op.1.val) →
        ParsedDeviceSignatureAt order messageHash stmt ops K sig)
  | .inr col => ValidTomCollision GT HT col

/-- The fixed local selection realizes the stronger point-bound meaning. -/
theorem parsedDevice_extract_point_sound [DecidableEq Tom]
    (ha : ParsedDeviceVerify order messageHash pg.Y0 pg.Y1 GT HT cfg stmt first c.2 a)
    (hb : ParsedDeviceVerify order messageHash pg.Y0 pg.Y1 GT HT cfg stmt first c'.2 b)
    (compat : Compatible c.2 c'.2) :
    ParsedDeviceResultAt order messageHash pg GT HT stmt first.noncePoint (parsedDeviceExtract ha b compat) := by
  let ops := (transferFamily compat.2.2.1 a b).map TransferOpenings.blsPair
  let ms := ops.map fun op => op.1.val
  have hopen : List.Forall₂ (Socket.Opens pg) stmt.commitments ops :=
    transferFamily_blsOpens ha hb compat.2.2.1
  let _ := deviceEncodingDecision stmt.limbBits ms
  by_cases hiss : IsDeviceEncoding stmt.limbBits ms
  · unfold parsedDeviceExtract
    rw [dite_eq_left hiss]
    let data := parsedExtractionData ha b compat hiss
    change ParsedDeviceResultAt order messageHash pg GT HT stmt first.noncePoint
      (match data.collisions.find? (fun col => @decide _ (collisionDecision GT HT col)) with
       | some col => .inr col
       | none => .inl (ops, data.signature))
    cases hfind : data.collisions.find? (fun col => @decide _ (collisionDecision GT HT col)) with
    | some col =>
      have htest := List.find?_some hfind
      exact @of_decide_eq_true _ (collisionDecision GT HT col) htest
    | none =>
      refine ⟨hopen, fun _ => ?_⟩
      rcases parsedExtractionData_point_sound ha hb compat hiss with h | ⟨col, hmem, hcol⟩
      · exact h
      · exact (List.find?_eq_none.mp hfind col hmem (@decide_eq_true _ (collisionDecision GT HT col) hcol)).elim
  · unfold parsedDeviceExtract
    rw [dite_eq_right hiss]
    exact ⟨hopen, fun h => (hiss h).elim⟩

/-- The nonce-bound result also satisfies the original socket meaning. -/
theorem ParsedDeviceResultAt.holds {K : P256Point}
    {r : (parsedSocketMeaning (G1 := G1) order messageHash GT HT).Result}
    (h : ParsedDeviceResultAt order messageHash pg GT HT stmt K r) :
    (parsedSocketMeaning order messageHash GT HT).Holds pg stmt r := by
  cases r with
  | inr col => exact h
  | inl os =>
    obtain ⟨ops, sig⟩ := os
    refine ⟨h.1, fun hiss => ?_⟩
    have hIssued : IsDeviceEncoding stmt.limbBits (ops.map fun op => op.1.val) := by
      change IsDeviceEncoding stmt.limbBits ((ops.map Prod.fst).map ZMod.val) at hiss
      simpa only [List.map_map, Function.comp_def] using hiss
    obtain ⟨Q, hQ, hcoords, hsig, _⟩ := h.2 hIssued
    exact ⟨Q, hQ, hcoords, hsig⟩

/-- Issued openings get the inspected message's ECDSA witness or an explicit Tom collision.
Outside issuance, the same transfer openings fulfill the socket meaning. -/
theorem parsedDevice_extract_sound [DecidableEq Tom]
    (ha : ParsedDeviceVerify order messageHash pg.Y0 pg.Y1 GT HT cfg stmt first c.2 a)
    (hb : ParsedDeviceVerify order messageHash pg.Y0 pg.Y1 GT HT cfg stmt first c'.2 b)
    (compat : Compatible c.2 c'.2) :
    (parsedSocketMeaning order messageHash GT HT).Holds pg stmt (parsedDeviceExtract ha b compat) :=
  (parsedDevice_extract_point_sound ha hb compat).holds

/-- The two locally accepted transcripts instantiate the device meaning at the actual slot. -/
theorem parsedDevice_socketResult
    (ha : ParsedDeviceVerify order messageHash pg.Y0 pg.Y1 GT HT cfg stmt first c.2 a)
    (hb : ParsedDeviceVerify order messageHash pg.Y0 pg.Y1 GT HT cfg stmt first c'.2 b)
    (compat : (deviceDerivedSlot profile stmt.commitments.length cfg.reps cfg.bc).toPair.compat c c' = true) :
    ∃ result, (parsedSocketMeaning order messageHash GT HT).Holds pg stmt result := by
  classical
  exact ⟨_, parsedDevice_extract_sound ha hb ((deviceDerivedSlot_compat_iff c c').mp compat)⟩

end DeviceBinding
