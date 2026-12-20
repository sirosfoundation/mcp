-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PresentationIssuerLog
import Socket.Statements.UnforgeGame

/-! # Device meaning of the *one* vector satisfying the socket predicate

This is a deterministic interpretation of G9's successful-record predicate.
The device signature verifies on the bytes in the original statement under
the public key determined by that same record's signed limbs. The signing
history is not used by this predicate. -/

namespace DeviceBinding.CanonicalFourSlot

open Star Socket

variable {G1 Tom Out Msg : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable {codec : DeviceCanonicalCodecs G1 Tom limbs cfg.reps coreCount}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable (device : CanonicalDevicePort codec Out) (scalar : Fin 3 → ScalarVerifierPort Out)
variable (hash : ByteArray → P256Scalar) (pg : PedGens G1) (GT HT : Tom) (ok : Out → Bool)
variable {I : Issuer BLSScalar G1 L}
variable (core : ScalarCorePort (scalar 0) I pg) (plugins : (i : Fin 2) → ScalarPluginPort (scalar i.succ) pg)
local notation "Output" => Out × (Fin 4 → MixedChallenge profile limbs cfg.reps cfg.bc)
local notation "X" => socket (profile := profile) codec scalar device p256_order_annihilates hash pg GT HT ok core plugins

private theorem deviceValues_of_signedPositions (enc : Msg → BLSScalar) (M : Fin L → Msg)
    (ops : List (BLSScalar × BLSScalar)) (idx : List (Fin L)) (pos : Fin limbs → Fin coreCount)
    (ids : Fin limbs → Fin L) (hlen : idx.length = coreCount)
    (hpos : ∀ j, idx[(pos j).val]'(by simpa only [hlen] using (pos j).isLt) = ids j)
    (h : ops.map (fun x => some x.1) = (List.ofFn (fun j => (pos j).val)).map
      (fun b => (idx[b]?).map (fun i => enc (M i)))) :
    ops.map (fun x => x.1.val) = List.ofFn (fun j => (enc (M (ids j))).val) := by
  rw [List.map_ofFn] at h
  have indexed : ∀ j : Fin limbs, (idx[(pos j).val]?).map (fun i => enc (M i)) = some (enc (M (ids j))) := by
    intro j
    rw [List.getElem?_eq_getElem (by simpa only [hlen] using (pos j).isLt), Option.map_some, hpos j]
  have hs : ops.map (fun x => some x.1) = List.ofFn (fun j => some (enc (M (ids j)))) := by
    exact h.trans (congrArg List.ofFn (funext indexed))
  have hv := congrArg (List.map (fun x : Option BLSScalar => (x.getD 0).val)) hs
  simpa only [List.map_map, List.map_ofFn, Function.comp_def, Option.getD_some] using hv

/-- On the exact same raw message vector `M` used for all plugin relations,
the device signature is valid under the public key in its issuance record. -/
theorem sat_issued_device_signature (enc : Msg → BLSScalar) (M : Fin L → Msg)
    (disclosed : Output → List (Fin L × Msg)) (o : Output) (ids : Fin limbs → Fin L)
    {Q : P256Point} (reg : DeviceEnrollment cfg.bx Q)
    (hs : Sat X enc disclosed M o)
    (hlen : (core.committedIndexes ((scalar 0).statement o.1)).length = coreCount)
    (hpos : ∀ j, (core.committedIndexes ((scalar 0).statement o.1))[(codec.request.corePosition j).val]'
      (by simpa only [hlen] using (codec.request.corePosition j).isLt) = ids j)
    (hissued : List.ofFn (fun j => (enc (M (ids j))).val) = reg.issuedLimbs) :
    let _ := p256ScalarModule p256_order_annihilates
    ∃ r s, SignatureValid p256XModOrder p256Generator Q (hash (device.statement o.1).val) r s := by
  let _ := p256ScalarModule p256_order_annihilates
  obtain ⟨ops, sig, hwire, _, hrel⟩ := hs.2 (Fin.last 2)
  change List.map (fun x : BLSScalar × BLSScalar => some x.1) ops =
    (List.ofFn (fun j => (codec.request.corePosition j).val)).map (fun b =>
      ((core.committedIndexes ((scalar 0).statement o.1))[b]?).map fun i => enc (M i)) at hwire
  have hlimbs := (deviceValues_of_signedPositions enc M ops _ _ ids hlen hpos hwire).trans hissued
  obtain ⟨q, _, coords, valid⟩ := hrel
  change p256CanonicalCoordinates q = some (keyXY cfg.bx (ops.map fun x => x.1.val)) at coords
  rw [hlimbs] at coords
  have key := p256CanonicalCoordinates_injective (coords.trans reg.publicPoint.symm)
  subst q
  exact ⟨_, _, valid⟩

end DeviceBinding.CanonicalFourSlot
