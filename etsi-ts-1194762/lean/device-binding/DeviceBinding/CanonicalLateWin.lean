-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CanonicalSigningTarget

/-! # The mixed application yields a late device signature or a named break -/

namespace DeviceBinding
open Star Socket

set_option exponentiation.threshold 1024

/-- Read the actual signed values at the device's EV-3 positions. -/
def wiredDeviceLimbValues (wire : List Nat) (openings : DeviceOpenings) : List Nat :=
  wire.map fun i => (openings.getD i (0, 0)).1.val

/-- Identify the signed limb vector of the extracted credential with the enrolled issuance.
    In the game this is established from the original credential's issuance record. -/
def DeviceEnrollment.matchesCore {G1 : Type} {L width : Nat} {Q : P256Point}
    (enrollment : DeviceEnrollment width Q) (wire : List Nat) (result : CoreResult BLSScalar G1 L) : Prop :=
  ∀ openings m A e, result = .sig openings m A e →
    wiredDeviceLimbValues wire openings = enrollment.issuedLimbs

/-- Break witnesses come from the actual core and device extraction results. -/
inductive DeviceSigningBreak {G1 Tom : Type} {L : Nat} [AddCommGroup G1] [Module BLSScalar G1]
    [AddCommGroup Tom] [Module TomScalar Tom] (sg : SigGens G1 L) (pg : PedGens G1)
    (GT HT : Tom) (x dom : BLSScalar) (wire : List Nat)
    (core : CoreResult BLSScalar G1 L) (device : DeviceSignatureResult) : Prop where
  | coreKeyExposure (e : BLSScalar) : core = .key e → x + e = 0 →
      DeviceSigningBreak sg pg GT HT x dom wire core device
  | coreGeneratorRelation (m : Fin L → BLSScalar) : core = .genRel m → Bm sg dom m = 0 →
      DeviceSigningBreak sg pg GT HT x dom wire core device
  | deviceTomCollision (col : BindingCollision TomScalar) : device = .inr col →
      ValidTomCollision GT HT col → DeviceSigningBreak sg pg GT HT x dom wire core device
  | deviceBLSCollision (coreOps : DeviceOpenings) (m : Fin L → BLSScalar) (A : G1) (e : BLSScalar)
      (ops : DeviceOpenings) (sig : Signing.Signature P256Scalar) :
      core = .sig coreOps m A e → device = .inl (ops, sig) →
      (∃ a b, (a, b) ∈ ops.zip (wire.map fun i => coreOps.getD i (0, 0)) ∧ PedRel pg a b) →
      DeviceSigningBreak sg pg GT HT x dom wire core device

namespace CanonicalFourSlot

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable {codec : DeviceCanonicalCodecs G1 Tom limbs cfg.reps coreCount}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [DecidableEq G1] [DecidableEq Tom]
variable (device : CanonicalDevicePort codec Out) (scalar : Fin 3 → ScalarVerifierPort Out)
variable (order : ∀ Q : P256Point, p256Order • Q = 0) (messageHash : ByteArray → P256Scalar)
variable (pg : PedGens G1) (GT HT : Tom) (ok : Out → Bool)
variable {I : Issuer BLSScalar G1 L}
variable (core : ScalarCorePort (scalar 0) I pg) (plugins : (i : Fin 2) → ScalarPluginPort (scalar i.succ) pg)

local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc
local notation "Output" => Out × (Fin 4 → Answer)
local notation "S" => setting (profile := profile) codec scalar device order messageHash pg GT HT ok
local notation "X" => socket (profile := profile) codec scalar device order messageHash pg GT HT ok core plugins

/-- Named breaks at the known issuer key and the actual replay output of the canonical socket. -/
def selectedSigningBreak (k : I.K) (o : Output) (π₂ : (i : Fin 4) → Proof (profile := profile) codec scalar i) : Prop :=
  DeviceSigningBreak core.sg pg GT HT (I.sk k) (core.domain ((scalar 0).statement o.1)) ((X).wire 2 o)
    ((X).coreRes o (π₂ 0)) (selectedDeviceResult device scalar order messageHash pg GT HT ok core plugins o π₂)

/-- A joint extracted pair at a fresh original message gives the actual selected signature
    at the original nonce point under the enrolled key, or a named break. -/
theorem selectedLateOriginalWin_or_break (k : I.K) (Q : P256Point)
    (enrollment : DeviceEnrollment cfg.bx Q) (o : Output)
    (π₂ : (i : Fin 4) → Proof (profile := profile) codec scalar i)
    (originalLog allLog : Signing.Log P256Scalar ByteArray)
    (hpair : CompatPairs S (X).slot o π₂) (hjoint : (X).JointConclusion k o π₂)
    (henrolled : enrollment.matchesCore ((X).wire 2 o) ((X).coreRes o (π₂ 0)))
    (hfresh : Signing.MessageFresh originalLog (signingTarget device o.1).message) :
    let _ := p256ScalarModule order
    Signing.LateOriginalWin p256XModOrder p256Generator Q messageHash
      (selectedLateOutcome device scalar order messageHash pg GT HT ok core plugins o π₂ originalLog allLog) ∨
    selectedSigningBreak device scalar order messageHash pg GT HT ok core plugins k o π₂ := by
  let _ := p256ScalarModule order
  dsimp only
  have hpoint := selectedDeviceResult_pointSound device scalar order messageHash pg GT HT ok core plugins o π₂ hpair
  have hcore := hjoint.1
  cases hc : (X).coreRes o (π₂ 0) with
  | key e =>
      rw [hc] at hcore
      exact Or.inr (.coreKeyExposure e hc hcore)
  | genRel m =>
      rw [hc] at hcore
      exact Or.inr (.coreGeneratorRelation m hc hcore)
  | sig coreOps m A e =>
      have hwired := hjoint.2 m A e coreOps hc 2
      cases hd : selectedDeviceResult device scalar order messageHash pg GT HT ok core plugins o π₂ with
      | inr col =>
          rw [hd] at hpoint
          exact Or.inr (.deviceTomCollision col hd hpoint)
      | inl pair =>
          obtain ⟨ops, sig⟩ := pair
          have hd' : (X).ext 2 ((S).stmt (2 : Fin 3).succ o) ((S).proof (2 : Fin 3).succ o)
              (π₂ (2 : Fin 3).succ) = .inl (ops, sig) := hd
          rw [hd'] at hwired
          rcases hwired with hcollision | ⟨hops, _⟩
          · exact Or.inr (.deviceBLSCollision coreOps m A e ops sig hc hd hcollision)
          · have hv : ops.map (fun op => op.1.val) = enrollment.issuedLimbs := by
              have h := congrArg (List.map fun x : BLSScalar => x.val) hops
              simp only [List.map_map] at h
              change ops.map (fun op => op.1.val) = wiredDeviceLimbValues ((X).wire 2 o) coreOps at h
              exact h.trans (henrolled coreOps m A e hc)
            rw [hd] at hpoint
            have hi : IsDeviceEncoding cfg.bx (ops.map fun op => op.1.val) :=
              hv.symm ▸ enrollment.issued
            have he : p256CanonicalCoordinates Q = some (keyXY cfg.bx (ops.map fun op => op.1.val)) :=
              hv.symm ▸ enrollment.publicPoint
            obtain ⟨hK, hsig⟩ := (hpoint.2 hi).atEnrolledKey he
            refine Or.inl ⟨signingTarget device o.1, sig, rfl, ?_, hfresh, hK, hsig⟩
            simp only [selectedLateOutcome, hd, Sum.getLeft?, Option.map_some]

/-- The selected signature is fresh in the full replay log, or that log contains an
    exact-message response at K or −K, or the mixed extractor returns a named break. -/
theorem selectedLateFullWin_or_replayHit_or_break (k : I.K) (Q : P256Point)
    (enrollment : DeviceEnrollment cfg.bx Q) (o : Output)
    (π₂ : (i : Fin 4) → Proof (profile := profile) codec scalar i)
    (originalLog replayLog : Signing.Log P256Scalar ByteArray)
    (hpair : CompatPairs S (X).slot o π₂) (hjoint : (X).JointConclusion k o π₂)
    (henrolled : enrollment.matchesCore ((X).wire 2 o) ((X).coreRes o (π₂ 0)))
    (hfresh : Signing.MessageFresh originalLog (signingTarget device o.1).message) :
    let _ := p256ScalarModule order
    Signing.LateFullWin p256XModOrder p256Generator Q messageHash
      (selectedLateOutcome device scalar order messageHash pg GT HT ok core plugins o π₂
        originalLog (originalLog ++ replayLog)) ∨
    Signing.PointSeen p256Generator Q messageHash (signingTarget device o.1) replayLog ∨
    selectedSigningBreak device scalar order messageHash pg GT HT ok core plugins k o π₂ := by
  let _ := p256ScalarModule order
  dsimp only
  let outcome := selectedLateOutcome device scalar order messageHash pg GT HT ok core plugins o π₂
    originalLog (originalLog ++ replayLog)
  rcases selectedLateOriginalWin_or_break device scalar order messageHash pg GT HT ok core plugins k Q
    enrollment o π₂ originalLog (originalLog ++ replayLog) hpair hjoint henrolled hfresh with hwin | hbreak
  · by_cases hf : Signing.LateFullWin p256XModOrder p256Generator Q messageHash outcome
    · exact Or.inl hf
    · obtain ⟨target, ht, _, hh⟩ := Signing.lateGap_pointSeen p256XModOrder p256Generator Q messageHash
        outcome hwin hf
      have he : signingTarget device o.1 = target := Option.some.inj ht
      subst target
      obtain ⟨entry, hmem, hmatch⟩ := hh
      rcases List.mem_append.mp hmem with ho | hr
      · exact (hfresh ⟨entry, ho, hmatch.1⟩).elim
      · exact Or.inr (Or.inl ⟨entry, hr, hmatch⟩)
  · exact Or.inr (Or.inr hbreak)

end CanonicalFourSlot

end DeviceBinding
