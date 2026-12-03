-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsVectorPrivacy
import DeviceBinding.SharedCorePresentationPrivacy

/-! # The uniform-scalar BBS holder followed by device binding

The full-vector BBS core and device share one checked public commitment
vector. The BBS retry law is exact and the device branch is reached only
when the core has a proof. A date step can be inserted at the same admitted
core state when its two-holder date laws agree. -/

namespace DeviceBinding.BbsDevicePresentationPrivacy

open OracleComp OracleSpec ENNReal MeasureTheory
open SharedCorePresentationPrivacy SharedBitLocalPrivacy SharedBitFSPrivacy

variable {F G G₂ H : Type} [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
  {hidden count : Nat} [SampleableType F] [SampleableType G] [DecidableEq H]

/-- Carry the public commitment vector, all entered core attempts and the
scalar oracle cache used by the core. -/
abbrev CoreState (F G H : Type) [Zero G] (hidden count : Nat) :=
  Option (PublicCommitments G count × BbsVectorPrivacy.FSOutput F G H hidden count)

/-- The device and other plugins are skipped after either preparation failure
or exhaustion of the core's proof attempts. -/
def coreAccepted (out : CoreState F G H hidden count) : Bool := out.any fun s => s.2.accepted.isSome

private abbrev CoreStmt := BbsVectorPrivacy.Statement F G G₂ hidden count
private abbrev CoreWit := BbsVectorPrivacy.Witness F G hidden count

private def refWitness (w : CoreWit (F := F) (G := G) (hidden := hidden) (count := count))
    (r : Fin count → F) : CoreWit (F := F) (G := G) (hidden := hidden) (count := count) :=
  { w with openings := r }

private def refStatement (s : CoreStmt (F := F) (G := G) (G₂ := G₂) (hidden := hidden) (count := count))
    (D : PublicCommitments G count) : CoreStmt (F := F) (G := G) (G₂ := G₂) (hidden := hidden) (count := count) :=
  { s with commitments := D.val }

private abbrev Selected (s : BbsVectorPrivacy.Statement F G G₂ hidden count) (w : BbsVectorPrivacy.Witness F G hidden count) :=
  w.messages ∘ s.indices

/-- Precompute the full ordered vector and use it in the four-attempt core.
The canonical address builder sees the same points as the plugin contexts. -/
noncomputable def corePrefix (s : BbsVectorPrivacy.Statement F G G₂ hidden count) (w : BbsVectorPrivacy.Witness F G hidden count)
    (encode : (Fin count → G) → BbsVectorPrivacy.Announcements G count → H) (cache : Socket.Cache H F) :
    ProbComp (CoreState F G H hidden count) :=
  withHolderOpenings s.pedersen (Selected s w) fun input => match input with
  | none => pure none
  | some (D, r) => (fun b => some (D, b)) <$> BbsVectorPrivacy.prove
      (refStatement s D) (refWitness w r) (encode D.val) 4 cache

omit [SampleableType F] [SampleableType G] [DecidableEq H] in
private theorem core_related (s : BbsVectorPrivacy.Statement F G G₂ hidden count)
    (w : BbsVectorPrivacy.Witness F G hidden count) (x : F) (hw : BbsVectorPrivacy.Issued s x w)
    (cyclic : Function.Bijective (fun r : F => r • s.pedersen.Y1)) (D : PublicCommitments G count) :
    BbsVectorPrivacy.Related (refStatement s D) x
      (refWitness w ((commitmentEquiv s.pedersen (Selected s w) cyclic).symm D.val)) := by
  refine ⟨⟨hw.A_nonzero, hw.e_nonzero, hw.x_nonzero, hw.signed_nonzero, hw.signature, hw.issuer⟩, ?_⟩
  intro j
  exact commitmentEquiv_inverse_opens s.pedersen (Selected s w) cyclic D.val j

/-- Before any plugin runs, both holders produce the same joint law of the
whole core vector, the accepted proof or failure and the live cache. -/
theorem corePrefix_eq (s : BbsVectorPrivacy.Statement F G G₂ hidden count)
    (wl wr : BbsVectorPrivacy.Witness F G hidden count) (x : F)
    (hl : BbsVectorPrivacy.Issued s x wl) (hr : BbsVectorPrivacy.Issued s x wr)
    (cyclic : ∀ y : BbsVectorPrivacy.Nonzero G, Function.Bijective (fun r : F => r • y.val))
    (hY : s.pedersen.Y1 ≠ 0)
    (encode : (Fin count → G) → BbsVectorPrivacy.Announcements G count → H) (cache : Socket.Cache H F) :
    corePrefix s wl encode cache =ᵈ corePrefix s wr encode cache := by
  unfold corePrefix
  let hc := cyclic ⟨s.pedersen.Y1, hY⟩
  refine (holderOpenings_eq_publicCommitments _ _ hc _).trans
    (?_ : _ =ᵈ withHolderOpenings s.pedersen (Selected s wr) _)
  refine EvalDistEq.trans ?_ (holderOpenings_eq_publicCommitments _ _ hc _).symm
  unfold withPublicCommitments
  refine EvalDistEq.rfl.bind fun D => ?_
  cases acceptCommitments D with
  | none => exact EvalDistEq.rfl
  | some D =>
    exact (BbsVectorPrivacy.prove_eq (refStatement s D) _ _ x (core_related s wl x hl hc D)
      (core_related s wr x hr hc D) cyclic (encode D.val) 4 cache).map (fun b => some (D, b))

variable {Date : Type}

/-- Execute the date holder only when the exact BBS core succeeded. The
optional date state distinguishes an unentered date step from a date attempt
that kept its own abort or oracle state. -/
noncomputable def withDate (before : ProbComp (CoreState F G H hidden count))
    (date : CoreState F G H hidden count → ProbComp Date) : ProbComp (CoreState F G H hidden count × Option Date) := do
  let state ← before
  if coreAccepted state then (fun d => (state, some d)) <$> date state else pure (state, none)

omit [Field F] [Module F G] [SampleableType F] [SampleableType G] [DecidableEq H] in
/-- Glue the exact core law to a date lemma at the same selected public
commitment. The date premise is only used on a core success. -/
theorem withDate_eq {left right : ProbComp (CoreState F G H hidden count)} (he : left =ᵈ right)
    (dateL dateR : CoreState F G H hidden count → ProbComp Date)
    (hDate : ∀ state, coreAccepted state = true → dateL state =ᵈ dateR state) :
    withDate left dateL =ᵈ withDate right dateR := by
  unfold withDate
  refine he.bind fun state => ?_
  cases h : coreAccepted state with
  | false => exact EvalDistEq.rfl
  | true => exact (hDate state h).map (fun d => (state, some d))

section Composition

variable {G1 Tom : Type} {cfg : TransferConfig} {DeviceAddress : Type}
  [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom] [DecidableEq DeviceAddress]
  [SampleableType G1] [Module BLSScalar G₂]

private abbrev BbsState := CoreState BLSScalar G1 H hidden count
private abbrev CacheFor (C : Context G1 Tom cfg) (Addr : Type) :=
  Socket.Cache Addr (RawDeviceAnswer C.stmt.commitments.length cfg.reps)

/-- The device can only proceed after an accepted BBS core proof. -/
def beforeDeviceAfterCore
    (ctx : BbsState (G1 := G1) (H := H) (hidden := hidden) (count := count) → Context G1 Tom cfg)
    (deviceCache : ∀ a, CacheFor (ctx a) DeviceAddress) :
    BeforeDevice (G1 := G1) (Tom := Tom) (BbsState (G1 := G1) (H := H) (hidden := hidden) (count := count)) DeviceAddress cfg :=
  ⟨ctx, coreAccepted, deviceCache⟩

/-- The device can only proceed after the accepted BBS core and the accepted
selected date step. -/
def beforeDeviceAfterDate
    (ctx : BbsState (G1 := G1) (H := H) (hidden := hidden) (count := count) × Option Date → Context G1 Tom cfg)
    (deviceCache : ∀ a, CacheFor (ctx a) DeviceAddress) (dateAccepted : Date → Bool) :
    BeforeDevice (G1 := G1) (Tom := Tom)
      (BbsState (G1 := G1) (H := H) (hidden := hidden) (count := count) × Option Date) DeviceAddress cfg :=
  ⟨ctx, fun a => coreAccepted a.1 && a.2.any dateAccepted, deviceCache⟩

/-- One complete uniform-scalar BBS holder, followed by one honest-device
entry. The two sides use the same public core statement, witness-free
address builder, issuer exponent and device-context builder. The device
premises connect each accepted core's shared commitments to the device
witness; the earlier core law contributes zero distance. -/
theorem bbsDevice_tv {Observed : Type} [MeasurableSpace Observed]
    (s : BbsVectorPrivacy.Statement BLSScalar G1 G₂ hidden count) (x : BLSScalar)
    (wl wr : BbsVectorPrivacy.Witness BLSScalar G1 hidden count)
    (hwl : BbsVectorPrivacy.Issued s x wl) (hwr : BbsVectorPrivacy.Issued s x wr)
    (cyclic : ∀ y : BbsVectorPrivacy.Nonzero G1, Function.Bijective (fun r : BLSScalar => r • y.val))
    (hY : s.pedersen.Y1 ≠ 0) (coreAddress : (Fin count → G1) → BbsVectorPrivacy.Announcements G1 count → H)
    (coreCache : Socket.Cache H BLSScalar)
    (ctx : BbsState (G1 := G1) (H := H) (hidden := hidden) (count := count) → Context G1 Tom cfg)
    (deviceCache : ∀ a, CacheFor (ctx a) DeviceAddress) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom DeviceAddress)
    (dl dr : ∀ a, Witness (ctx a)) (q : Nat)
    (hl : AdmittedHolder (beforeDeviceAfterCore ctx deviceCache) (corePrefix s wl coreAddress coreCache) dl q)
    (hr : AdmittedHolder (beforeDeviceAfterCore ctx deviceCache) (corePrefix s wr coreAddress coreCache) dr q)
    (observe : ∀ a, Option (Output G1 Tom DeviceAddress cfg (ctx a).stmt.commitments.length) → ProbComp Observed)
    (loss : ℝ≥0∞) (hLoss : ∀ a, coreAccepted a = true →
      rootLoss (ctx a) q + ((ctx a).cap * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) +
        128 * (2 / ((p256Order - 1 : Nat) : ℝ≥0∞))) ≤ loss) :
    measureETVDist
      (realWithDevice (beforeDeviceAfterCore ctx deviceCache) hb enc (corePrefix s wl coreAddress coreCache) dl observe)
      (realWithDevice (beforeDeviceAfterCore ctx deviceCache) hb enc (corePrefix s wr coreAddress coreCache) dr observe) ≤
      loss + loss := by
  have hre := corePrefix_eq s wl wr x hwl hwr cyclic hY coreAddress coreCache
  have h := joint_presentation_tv (beforeDeviceAfterCore ctx deviceCache) hb enc _ _ dl dr q hl hr observe loss 0 hLoss (by
    let : MeasurableSpace (CoreState BLSScalar G1 H hidden count) := ⊤
    rw [Socket.measureETVDist_congr hre EvalDistEq.rfl, measureETVDist_self])
  simpa only [add_zero] using h

/-- Insert the selected date step after BBS and before device binding.
The date premise is the exact law on the shared selected date commitment,
including any scalar cache effects and date failure. It is required only
on an accepted BBS state, as in the envelope procedure. -/
theorem bbsDateDevice_tv {Observed : Type} [MeasurableSpace Observed]
    (s : BbsVectorPrivacy.Statement BLSScalar G1 G₂ hidden count) (x : BLSScalar)
    (wl wr : BbsVectorPrivacy.Witness BLSScalar G1 hidden count)
    (hwl : BbsVectorPrivacy.Issued s x wl) (hwr : BbsVectorPrivacy.Issued s x wr)
    (cyclic : ∀ y : BbsVectorPrivacy.Nonzero G1, Function.Bijective (fun r : BLSScalar => r • y.val))
    (hY : s.pedersen.Y1 ≠ 0) (coreAddress : (Fin count → G1) → BbsVectorPrivacy.Announcements G1 count → H)
    (coreCache : Socket.Cache H BLSScalar)
    (dateL dateR : BbsState (G1 := G1) (H := H) (hidden := hidden) (count := count) → ProbComp Date)
    (hDate : ∀ a, coreAccepted a = true → dateL a =ᵈ dateR a) (dateAccepted : Date → Bool)
    (ctx : BbsState (G1 := G1) (H := H) (hidden := hidden) (count := count) × Option Date → Context G1 Tom cfg)
    (deviceCache : ∀ a, CacheFor (ctx a) DeviceAddress) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom DeviceAddress)
    (dl dr : ∀ a, Witness (ctx a)) (q : Nat)
    (hl : AdmittedHolder (beforeDeviceAfterDate ctx deviceCache dateAccepted)
      (withDate (corePrefix s wl coreAddress coreCache) dateL) dl q)
    (hr : AdmittedHolder (beforeDeviceAfterDate ctx deviceCache dateAccepted)
      (withDate (corePrefix s wr coreAddress coreCache) dateR) dr q)
    (observe : ∀ a, Option (Output G1 Tom DeviceAddress cfg (ctx a).stmt.commitments.length) → ProbComp Observed)
    (loss : ℝ≥0∞) (hLoss : ∀ a, (coreAccepted a.1 && a.2.any dateAccepted) = true →
      rootLoss (ctx a) q + ((ctx a).cap * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) +
        128 * (2 / ((p256Order - 1 : Nat) : ℝ≥0∞))) ≤ loss) :
    measureETVDist
      (realWithDevice (beforeDeviceAfterDate ctx deviceCache dateAccepted) hb enc
        (withDate (corePrefix s wl coreAddress coreCache) dateL) dl observe)
      (realWithDevice (beforeDeviceAfterDate ctx deviceCache dateAccepted) hb enc
        (withDate (corePrefix s wr coreAddress coreCache) dateR) dr observe) ≤ loss + loss := by
  have hre := withDate_eq (corePrefix_eq s wl wr x hwl hwr cyclic hY coreAddress coreCache) dateL dateR hDate
  have h := joint_presentation_tv (beforeDeviceAfterDate ctx deviceCache dateAccepted) hb enc
    _ _ dl dr q hl hr observe loss 0 hLoss (by
      let : MeasurableSpace (CoreState BLSScalar G1 H hidden count × Option Date) := ⊤
      rw [Socket.measureETVDist_congr hre EvalDistEq.rfl, measureETVDist_self])
  simpa only [add_zero] using h

/-- Retain the selected date step and its exact-law premise while running
the actual fresh-salt signer on each reached device entry. An earlier BBS or
date failure leaves the device uncalled. -/
theorem bbsDateDevice_eventual_tv {Observed : Type} [MeasurableSpace Observed]
    (s : BbsVectorPrivacy.Statement BLSScalar G1 G₂ hidden count) (x : BLSScalar)
    (wl wr : BbsVectorPrivacy.Witness BLSScalar G1 hidden count)
    (hwl : BbsVectorPrivacy.Issued s x wl) (hwr : BbsVectorPrivacy.Issued s x wr)
    (cyclic : ∀ y : BbsVectorPrivacy.Nonzero G1, Function.Bijective (fun r : BLSScalar => r • y.val))
    (hY : s.pedersen.Y1 ≠ 0) (coreAddress : (Fin count → G1) → BbsVectorPrivacy.Announcements G1 count → H)
    (coreCache : Socket.Cache H BLSScalar)
    (dateL dateR : BbsState (G1 := G1) (H := H) (hidden := hidden) (count := count) → ProbComp Date)
    (hDate : ∀ a, coreAccepted a = true → dateL a =ᵈ dateR a) (dateAccepted : Date → Bool)
    (ctx : BbsState (G1 := G1) (H := H) (hidden := hidden) (count := count) × Option Date → Context G1 Tom cfg)
    (deviceCache : ∀ a, CacheFor (ctx a) DeviceAddress) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom DeviceAddress)
    (dl dr : ∀ a, Witness (ctx a)) (q : Nat)
    (hl : AdmittedHolder (beforeDeviceAfterDate ctx deviceCache dateAccepted)
      (withDate (corePrefix s wl coreAddress coreCache) dateL) dl q)
    (hr : AdmittedHolder (beforeDeviceAfterDate ctx deviceCache dateAccepted)
      (withDate (corePrefix s wr coreAddress coreCache) dateR) dr q)
    (observe : ∀ a, Option (Output G1 Tom DeviceAddress cfg (ctx a).stmt.commitments.length) → ProbComp Observed)
    (loss : ℝ≥0∞) (hLoss : ∀ a, (coreAccepted a.1 && a.2.any dateAccepted) = true →
      rootLoss (ctx a) q + ((ctx a).cap * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) +
        128 * (2 / ((p256Order - 1 : Nat) : ℝ≥0∞))) ≤ loss) :
    let P := beforeDeviceAfterDate ctx deviceCache dateAccepted
    let beforeL := withDate (corePrefix s wl coreAddress coreCache) dateL
    let beforeR := withDate (corePrefix s wr coreAddress coreCache) dateR
    ∀ (tailL tailR : ℝ≥0∞), HolderRetryBound P beforeL dl tailL → HolderRetryBound P beforeR dr tailR →
      (realWithEventualDevice P hb enc beforeL dl observe).statEDist
        (realWithEventualDevice P hb enc beforeR dr observe) ≤ tailL + (loss + loss) + tailR := by
  dsimp only
  intro tailL tailR retryL retryR
  exact eventual_holders_tv_of_capped (beforeDeviceAfterDate ctx deviceCache dateAccepted) hb enc _ _ dl dr observe
    tailL _ tailR retryL retryR
    (bbsDateDevice_tv s x wl wr hwl hwr cyclic hY coreAddress coreCache dateL dateR hDate dateAccepted ctx deviceCache
      hb enc dl dr q hl hr observe loss hLoss)

end Composition

end DeviceBinding.BbsDevicePresentationPrivacy
