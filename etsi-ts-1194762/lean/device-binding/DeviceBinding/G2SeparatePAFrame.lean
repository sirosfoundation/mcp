-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2FrameBounds
import DeviceBinding.G2WireAcceptance
import DeviceBinding.FourWalletAdmission

/-! # Conditional separate-PA re-verification of one registered four-entry frame

The shared-bit check is an internal proof obligation on the projection that
forgets the 128 PA words. The holder must retain the private PA preparations
for these announcements and release only the separate-PA frame. The projection
preserves the law of each mixed lookup. No holder run or abort bound is assumed
to follow from that one-step fact.
-/

open OracleComp OracleSpec Socket Star

namespace DeviceBinding.AcceptedTranscript.G2.SeparatePA

open G9 CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

variable {limbs reps bits : Nat}

/-- The private PA responders must belong to the same committed SM rounds. -/
structure PreparedRounds (a : DeviceAnnouncements BlsG1 TomPoint limbs reps) where
  opening : SMRound → PAOpenings TomScalar
  prepared : SMRound → PointAdditionPrivacy.Prepared TomPoint
  opens : ∀ i, PAOpens tomGT tomHT ((a.sm i).paCommitments a.linkedPoint) (opening i)
  chord : ∀ i, PAChord (opening i).pointA (opening i).pointB (opening i).pointS
  supported : ∀ i, prepared i ∈ support (PointAdditionPrivacy.prepare tomGT tomHT
    ((a.sm i).paCommitments a.linkedPoint) (opening i))
  announced : ∀ i, (prepared i).1 = (a.sm i).pa

variable {a : DeviceAnnouncements BlsG1 TomPoint limbs reps}

/-- Supply the field challenge to PARespond while leaving the SM bit response untouched. -/
def PreparedRounds.respond (p : PreparedRounds a) (words : SMRound → FieldWord)
    (r : DeviceResponses limbs reps) : DeviceResponses limbs reps :=
  { r with sm := fun i =>
    { r.sm i with pa := (p.prepared i).2 (fieldChallenge (words i) : TomScalar) } }

/-- Every actual PA response verifies for its own reduced 48-byte word. -/
theorem PreparedRounds.verify (p : PreparedRounds a) (words : SMRound → FieldWord)
    (r : DeviceResponses limbs reps) (i : SMRound) :
    PAVerify tomGT tomHT ((a.sm i).paCommitments a.linkedPoint) (a.sm i).pa
      (fieldChallenge (words i) : TomScalar) ((p.respond words r).sm i).pa := by
  let C := (a.sm i).paCommitments a.linkedPoint
  let e : TomScalar := fieldChallenge (words i)
  have h : PointAdditionPrivacy.finalize e (p.prepared i) ∈
      support (PointAdditionPrivacy.real tomGT tomHT C (p.opening i) e) := by
    rw [PointAdditionPrivacy.real, support_map]
    exact ⟨_, p.supported i, rfl⟩
  rw [support_eq_of_evalDistEq (PointAdditionPrivacy.real_sim tomGT tomHT C (p.opening i) e
    (p.opens i) (p.chord i) (G1.tomHT_span tomGT))] at h
  have ok := PointAdditionPrivacy.sim_verify
    (show tomGT ≠ 0 from WeierstrassCurve.Affine.Point.some_ne_zero _) h
  rw [← p.announced i]
  exact ok

/-- Drop just the independent PA words for the internal shared-bit check. -/
def project (answer : MixedChallenge .separatePA limbs reps bits) :
    MixedChallenge .sharedBit limbs reps bits :=
  let w := answer.2.2
  (answer.1, answer.2.1, ⟨w.transfer, w.onCurve, w.link, w.smBit, ()⟩)

/-- A fresh full answer splits bijectively into the projected answer and
the vector of 128 additional PA words. -/
def split : MixedChallenge .separatePA limbs reps bits ≃
    MixedChallenge .sharedBit limbs reps bits × (SMRound → FieldWord) where
  toFun x := (project x, x.2.2.pa)
  invFun x :=
    let w := x.1.2.2
    (x.1.1, x.1.2.1, ⟨w.transfer, w.onCurve, w.link, w.smBit, x.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

theorem project_uniform (limbs reps bits : Nat) :
    project <$> ($ᵗ (MixedChallenge .separatePA limbs reps bits)) =ᵈ
      ($ᵗ (MixedChallenge .sharedBit limbs reps bits)) := by
  let _ : SampleableType (SMRound → FieldWord) := SampleableType.ofFintype _
  exact uniform_projection_of_equiv split

def projectCache (cache : Cache Key (MixedChallenge .separatePA limbs reps bits)) :
    Cache Key (MixedChallenge .sharedBit limbs reps bits) :=
  fun key => (cache key).map project

/-- A single actual mixed-table lookup commutes in law with projection,
including its state update, on a fresh key or a previously answered key. -/
theorem project_lookup (key : Key) (cache : Cache Key (MixedChallenge .separatePA limbs reps bits)) :
    Prod.map project projectCache <$> (roStep key).run cache =ᵈ
      (roStep key).run (projectCache cache) := by
  cases h : cache key with
  | none =>
    have fresh : projectCache cache key = none := by simp [projectCache, h]
    rw [roStep_run_fresh _ _ h, roStep_run_fresh _ _ fresh, Functor.map_map]
    have law := (project_uniform limbs reps bits).map (fun a =>
      (a, Function.update (projectCache cache) key (some a)))
    rw [Functor.map_map] at law
    have update (a : MixedChallenge .separatePA limbs reps bits) :
        projectCache (Function.update cache key (some a)) =
          Function.update (projectCache cache) key (some (project a)) := by
      funext k
      by_cases e : k = key
      · subst k
        simp [projectCache]
      · simp [projectCache, Function.update_of_ne e]
    simpa only [Function.comp_def, Prod.map_apply, update] using law
  | some a =>
    have hit : projectCache cache key = some (project a) := by simp [projectCache, h]
    rw [Derived.roStep_run_cached _ _ h, Derived.roStep_run_cached _ _ hit, map_pure]
    exact EvalDistEq.rfl

/-- Transfer the non-batched native check using all 128 independent PA words. -/
theorem native {cfg : TransferConfig} {pg : PedGens BlsG1}
    {messageHash : ByteArray → P256Scalar} (s : DeviceSlotStatement BlsG1 limbs)
    {first : DeviceAnnouncements BlsG1 TomPoint limbs cfg.reps}
    (p : PreparedRounds first) (r : DeviceResponses limbs cfg.reps)
    (answer : MixedChallenge .separatePA limbs cfg.reps cfg.bc)
    (old : nativeDeviceChecks (cfg := cfg) p256_order_annihilates messageHash pg tomGT tomHT
      s (⟨first,r⟩, (project answer).2)) :
    nativeDeviceChecks (cfg := cfg) p256_order_annihilates messageHash pg tomGT tomHT
      s (⟨first, p.respond answer.2.2.pa r⟩, answer.2) := by
  rcases s with ⟨s,h⟩
  subst limbs
  change ParsedDeviceVerify p256_order_annihilates messageHash pg.Y0 pg.Y1 tomGT tomHT cfg s
    first (project answer).2.2 r at old
  change ParsedDeviceVerify p256_order_annihilates messageHash pg.Y0 pg.Y1 tomGT tomHT cfg s
    first answer.2.2 (p.respond answer.2.2.pa r)
  refine ⟨old.bitsFromRequest, old.bitsAllowed, old.validTransferConfig, old.viewCount,
    old.noncePointFinite, old.messageHashNonzero, old.nonceXNonzero, old.linkCheck,
    old.transferChecks, old.onCurveCheck, ?_⟩
  intro i
  let _ : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
  have v := old.smChecks i
  exact ⟨v.alphaNonzero, v.alphaCanonical, v.bitValid, v.pointNonidentity, v.openingCheck,
    p.verify answer.2.2.pa r i⟩

variable {coreCount L k : Nat}
variable {base : BbsEphRequest limbs coreCount L}
variable {date : DateRangePortConfig coreCount} {pm : PolynomialPseudonymPortConfig coreCount k}
variable {ctx : RegisteredFrameContext base date pm}

/-- Keep the same request, envelope, scalar proofs and device first messages.
Only the 128 PA responses change in the serialized frame. -/
def reframe (w : HonestWire ctx) (p : PreparedRounds w.deviceFirst) (words : SMRound → FieldWord)
    (raw : ∀ value ∈ ctx.disclosedBytes, value.length ≤ 4096) (valid : base.transfer.Valid) :
    HonestWire ctx :=
  let eph : EPHProofFrame limbs base.transfer.reps :=
    { w.eph with responses := p.respond words w.eph.responses }
  let f := w.device.fits
  let fits : eph.Fits base.transfer :=
    ⟨f.holderNonce, f.noncePoint, f.tomCommitments, f.transferFirst, f.transferZ,
      f.onCurveFirst, f.linkFirst, f.roundFirst, f.roundAlpha⟩
  let d : RegisteredDeviceFrame ctx w.words.commitments eph :=
    ⟨fits, w.device.message, w.device.messageFrame, w.device.tom, w.device.tomFrame,
      w.device.first, w.device.firstFrame⟩
  { w with
    eph := eph
    device := d
    bounds := ctx.presentation_frameBounds w.words w.dateChallenge w.dateDigits w.nym w.pmProof eph
      raw (w.committedWidth.trans (Nat.sub_le ..)) valid fits }

theorem reframe_read (w : HonestWire ctx) (p : PreparedRounds w.deviceFirst) (words : SMRound → FieldWord)
    (raw : ∀ value ∈ ctx.disclosedBytes, value.length ≤ 4096) (valid : base.transfer.Valid) :
    let out := reframe w p words raw valid
    out.envelope = w.envelope ∧ out.deviceKey = w.deviceKey ∧
    readEPH limbs base.transfer (out.eph.encode base.transfer) =
      some { w.eph.wire with responses := p.respond words w.eph.responses } := by
  intro out
  exact ⟨rfl, rfl, readEPH_frame out.eph out.device.fits rfl⟩

private theorem recover {A B : Type} {x : Option A} {b : B} {f : A → B}
    (h : x.map f = some b) : ∃ a, x = some a ∧ f a = b := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, Option.some.inj h⟩

variable (digest : ByteArray → BindingDigest)
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable (messageHash : ByteArray → P256Scalar)

local notation "Answer" => MixedChallenge Profile.separatePA limbs base.transfer.reps base.transfer.bc
local notation "OldAnswer" => MixedChallenge Profile.sharedBit limbs base.transfer.reps base.transfer.bc

/-- Conditional byte-level re-verification on any fixed separate-PA table. The
projected checks require no PA words. The new proofs use exactly the PA words
stored under the unchanged device key, and the verifier leaves the table unchanged. -/
theorem reverify (w : HonestWire ctx) (p : PreparedRounds w.deviceFirst)
    (raw : ∀ value ∈ ctx.disclosedBytes, value.length ≤ 4096) (valid : base.transfer.Valid)
    (schema : NamesSchema ctx.request base.scope.issuerSchema digest)
    (cache : Cache Key Answer) (answers : Fin 4 → OldAnswer)
    (old : GeneratedSlotChecks digest pairing bp2 messageHash w
      (projectCache cache) answers) :
    ∃ answer, cache w.deviceKey = some answer ∧
      (verifyHonestWire (base := base) (date := date) (pm := pm) digest pairing bp2 messageHash
        ctx.request w.envelope (reframe w p answer.2.2.pa raw valid).presentation).run cache =
        pure (true, cache) := by
  obtain ⟨b,hb,eb⟩ := recover old.bbsCache
  obtain ⟨d,hd,ed⟩ := recover old.dateCache
  obtain ⟨m,hm,em⟩ := recover old.pmCache
  obtain ⟨v,hv,ev⟩ := recover old.deviceCache
  refine ⟨v,hv,?_⟩
  let out := reframe w p v.2.2.pa raw valid
  apply verifyHonestWire_cached digest pairing bp2 messageHash out cache ![b,d,m,v] schema
  refine ⟨hb, ?_, hd, ?_, hm, ?_, hv, ?_⟩
  · have h := old.bbsChecks
    rw [← eb] at h
    exact h
  · have h := old.dateChecks
    rw [← ed] at h
    exact h
  · have h := old.pmChecks
    rw [← em] at h
    exact h
  · have h := old.deviceChecks
    rw [← ev] at h
    exact native w.deviceStatement p w.eph.responses v h

end DeviceBinding.AcceptedTranscript.G2.SeparatePA
