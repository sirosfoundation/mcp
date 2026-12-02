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

/-- The two locally accepted transcripts instantiate the device meaning at the actual slot. -/
theorem parsedDevice_socketResult
    (ha : ParsedDeviceVerify order messageHash pg.Y0 pg.Y1 GT HT cfg stmt first c.2 a)
    (hb : ParsedDeviceVerify order messageHash pg.Y0 pg.Y1 GT HT cfg stmt first c'.2 b)
    (compat : (deviceDerivedSlot profile stmt.commitments.length cfg.reps cfg.bc).toPair.compat c c' = true) :
    ∃ result, (parsedSocketMeaning order messageHash GT HT).Holds pg stmt result := by
  have localCompat := (deviceDerivedSlot_compat_iff c c').mp compat
  let ops := (transferFamily localCompat.2.2.1 a b).map TransferOpenings.blsPair
  have hopen : List.Forall₂ (Socket.Opens pg) stmt.commitments ops :=
    transferFamily_blsOpens ha hb localCompat.2.2.1
  by_cases hiss : IsDeviceEncoding stmt.limbBits (ops.map fun op => op.1.val)
  · rcases parsedDevice_signature_or_collision ha hb localCompat hiss with ⟨sig, hSig⟩ | ⟨col, hcol⟩
    · refine ⟨.inl (ops, sig), hopen, ?_⟩
      exact fun _ => hSig
    · exact ⟨.inr col, hcol⟩
  · refine ⟨.inl (ops, (0, 0)), hopen, ?_⟩
    intro h
    exact (hiss (by
      simpa only [parsedSocketMeaning, deviceMeaning, List.map_map, Function.comp_def] using h)).elim

end DeviceBinding
