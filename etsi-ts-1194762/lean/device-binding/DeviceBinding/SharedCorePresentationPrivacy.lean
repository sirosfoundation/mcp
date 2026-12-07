-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedBitWirePrivacy

/-! # Public data shared by the core, date and device entries

The public sampler draws the entire ordered core commitment vector once.
Its opening equivalence retains the holder's exact witnesses for the date
position and every EV-3 limb. The composition then separates that common
public draw, the preceding core/plugin responses and the device stage.
-/

namespace DeviceBinding.SharedCorePresentationPrivacy

open OracleComp OracleSpec ENNReal MeasureTheory

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]
variable {total signed : Nat}

/-- The selected positions in exactly one core commitment vector. The signed
message index is determined by the common core map at each chosen position. -/
structure Layout (total signed limbs : Nat) where
  committedIndex : Fin total → Fin signed
  datePosition : Fin total
  devicePosition : Fin limbs → Fin total

/-- The committed messages at the core positions, in their original order. -/
def Layout.committed {limbs : Nat} (layout : Layout total signed limbs) (messages : Fin signed → F) : Fin total → F :=
  messages ∘ layout.committedIndex

/-- The date and device entries select public values from the same core vector. -/
def Layout.views {limbs : Nat} (layout : Layout total signed limbs) (points : Fin total → G) :
    G × (Fin limbs → G) :=
  (points layout.datePosition, points ∘ layout.devicePosition)

/-- The core's Pedersen commitment vector before the nonidentity check. -/
def commitments (pg : Socket.PedGens G) (m r : Fin total → F) : Fin total → G :=
  fun j => m j • pg.Y0 + r j • pg.Y1

/-- For every fixed committed message vector, each public commitment vector
has exactly one opening vector. -/
noncomputable def commitmentEquiv (pg : Socket.PedGens G) (m : Fin total → F)
    (cyclic : Function.Bijective (fun r : F => r • pg.Y1)) : (Fin total → F) ≃ (Fin total → G) :=
  Equiv.piCongrRight fun j => (Equiv.ofBijective _ cyclic).trans (Equiv.addLeft (m j • pg.Y0))

@[simp] theorem commitmentEquiv_apply (pg : Socket.PedGens G) (m r : Fin total → F)
    (cyclic : Function.Bijective (fun x : F => x • pg.Y1)) : commitmentEquiv pg m cyclic r = commitments pg m r := rfl

/-- The inverse used in the public-first law gives openings of every
commitment, including the selected date and device-limb commitments. -/
theorem commitmentEquiv_inverse_opens (pg : Socket.PedGens G) (m : Fin total → F)
    (cyclic : Function.Bijective (fun x : F => x • pg.Y1)) (D : Fin total → G) (j : Fin total) :
    Socket.Opens pg (D j) (m j, (commitmentEquiv pg m cyclic).symm D j) := by
  exact (congrFun ((commitmentEquiv pg m cyclic).apply_symm_apply D) j).symm

/-- The original preparation rejects any identity in the vector. -/
abbrev PublicCommitments (G : Type) [Zero G] (total : Nat) := {D : Fin total → G // ∀ j, D j ≠ 0}

/-- Filter the full draw at the same nonidentity gate as the core parser. -/
noncomputable def acceptCommitments (D : Fin total → G) : Option (PublicCommitments G total) := by
  classical
  exact if h : ∀ j, D j ≠ 0 then some ⟨D, h⟩ else none

variable [SampleableType F] [SampleableType G]

/-- The actual uniform opening branch. BBS and all selected plugins may
read their original openings from the same vector after its public check. -/
noncomputable def withHolderOpenings {Out : Type} (pg : Socket.PedGens G) (m : Fin total → F)
    (next : Option (PublicCommitments G total × (Fin total → F)) → ProbComp Out) : ProbComp Out := do
  let r ← $ᵗ (Fin total → F)
  next ((acceptCommitments (commitments pg m r)).map (·, r))

/-- Sample the entire public vector first. The inverse opening is needed
only by the honest-holder branches, and it is never part of the public
sampler's output. -/
noncomputable def withPublicCommitments {Out : Type} {total : Nat}
    (next : Option (PublicCommitments G total) → ProbComp Out) : ProbComp Out := do
  let D ← $ᵗ (Fin total → G)
  next (acceptCommitments D)

/-- The core, date and device use a single genuinely shared public-data draw,
with the same vector ordering and the same preparation-failure law. -/
theorem holderOpenings_eq_publicCommitments {Out : Type} (pg : Socket.PedGens G) (m : Fin total → F)
    (cyclic : Function.Bijective (fun x : F => x • pg.Y1))
    (next : Option (PublicCommitments G total × (Fin total → F)) → ProbComp Out) :
    withHolderOpenings pg m next =ᵈ withPublicCommitments fun D =>
      next (D.map fun Ds => (Ds, (commitmentEquiv pg m cyclic).symm Ds.val)) := by
  let e := commitmentEquiv pg m cyclic
  have h := (SampleableType.map_uniformSample_evalDistEq_of_bijective e.bijective).bind_left
    (fun D => next ((acceptCommitments D).map fun Ds => (Ds, e.symm Ds.val)))
  rw [bind_map_left] at h
  have he (r : Fin total → F) : (acceptCommitments (e r)).map (·, r) =
      (acceptCommitments (e r)).map (fun D => (D, e.symm D.val)) := by
    classical
    unfold acceptCommitments
    split
    · rename_i hD
      let D : PublicCommitments G total := ⟨e r, hD⟩
      change some (D, r) = some (D, e.symm (e r))
      rw [e.symm_apply_apply]
    · rfl
  unfold withHolderOpenings withPublicCommitments
  refine (EvalDistEq.rfl.bind fun r => ?_).trans h
  change next ((acceptCommitments (e r)).map (·, r)) =ᵈ _
  rw [he]

/-- At fixed public request data, the envelope and both selected plugin
inputs are deterministic reads of the same freshly sampled vector. -/
noncomputable def sampleEnvelope {limbs : Nat} (layout : Layout total signed limbs)
    (encodeEnv : (Fin total → G) → ByteArray) :
    ProbComp (Option (PublicCommitments G total × ByteArray × G × (Fin limbs → G))) :=
  withPublicCommitments fun D => pure (D.map fun ds => (ds, encodeEnv ds.val, layout.views ds.val))

/-- The holder's exact scalar openings and the public-first sampler induce
the same joint envelope, date commitment, and device commitments. -/
theorem holderEnvelope_eq {limbs : Nat} (layout : Layout total signed limbs) (pg : Socket.PedGens G)
    (messages : Fin signed → F) (cyclic : Function.Bijective (fun x : F => x • pg.Y1))
    (encodeEnv : (Fin total → G) → ByteArray) :
    withHolderOpenings pg (layout.committed messages)
      (fun D => pure (D.map fun p => (p.1, encodeEnv p.1.val, layout.views p.1.val))) =ᵈ
      sampleEnvelope layout encodeEnv := by
  have h := holderOpenings_eq_publicCommitments pg (layout.committed messages) cyclic
    (fun D => (pure (D.map fun p => (p.1, encodeEnv p.1.val, layout.views p.1.val)) :
      ProbComp (Option (PublicCommitments G total × ByteArray × G × (Fin limbs → G)))))
  simpa only [sampleEnvelope, Option.map_map, Function.comp_def] using h

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {G1 Tom : Type} {cfg : TransferConfig}
  [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]

/-- The concrete device context reads the EV-3 list from the common core
vector and uses the same commitment generators. -/
structure DeviceWiring {limbs : Nat} (layout : Layout total signed limbs) (pg : Socket.PedGens G1)
    (D : Fin total → G1) (C : SharedBitLocalPrivacy.Context G1 Tom cfg) : Prop where
  Y0 : C.Y0 = pg.Y0
  Y1 : C.Y1 = pg.Y1
  commitments : C.stmt.commitments = List.ofFn (D ∘ layout.devicePosition)

/-- The given device witness uses exactly the signed limb values and openings
selected by the core. The canonical enrollment fixes the coordinate fold. -/
theorem device_admitted_at_core {limbs : Nat} (layout : Layout total signed limbs) (pg : Socket.PedGens G1)
    (D : Fin total → G1) (r : Fin total → BLSScalar) (messages : Fin signed → BLSScalar)
    (hopens : D = commitments pg (layout.committed messages) r)
    (C : SharedBitLocalPrivacy.Context G1 Tom cfg) (wire : DeviceWiring layout pg D C)
    (w : SharedBitLocalPrivacy.Witness C) (hd : w.d ≠ 0)
    (enrollment : DeviceEnrollment cfg.bx (w.d • p256Generator)) (hIssued : List.ofFn w.m = enrollment.issuedLimbs)
    (hSigned : ∀ j : Fin C.stmt.commitments.length,
      (w.m j : BLSScalar) = messages (layout.committedIndex (layout.devicePosition
        (j.cast (wire.commitments ▸ List.length_ofFn)))))
    (hOpening : ∀ j : Fin C.stmt.commitments.length,
      w.s j = r (layout.devicePosition (j.cast (wire.commitments ▸ List.length_ofFn))))
    (hY : ∃ f : BLSScalar, C.Y0 = f • C.Y1) (hTom : ∃ f : TomScalar, C.GT = f • C.HT) :
    SharedBitLocalPrivacy.Admitted C w := by
  apply SharedBitLocalPrivacy.admitted_of_enrollment C w hd enrollment hIssued _ hY hTom
  intro j
  let k := j.cast (wire.commitments ▸ List.length_ofFn)
  have he := congrArg (fun l : List G1 => l[j.val]?) wire.commitments
  have hj : j.val < (List.ofFn (D ∘ layout.devicePosition)).length := by simpa only [← wire.commitments] using j.isLt
  simp only [List.getElem?_eq_getElem j.isLt, List.getElem?_eq_getElem hj, List.getElem_ofFn, Option.some.injEq] at he
  change C.stmt.commitments.get j = D (layout.devicePosition k) at he
  rw [he, hopens, hSigned, hOpening, wire.Y0, wire.Y1]
  rfl

open SharedBitLocalPrivacy SharedBitFSPrivacy

private abbrev RootCache (C : Context G1 Tom cfg) (Addr : Type) :=
  Socket.Cache Addr (RawDeviceAnswer C.stmt.commitments.length cfg.reps)

/-- The state before the device entry contains the common commitments and
whatever the preceding core and plugins released, including their caches.
The device runs only when the earlier stages have accepted. -/
structure BeforeDevice (State Addr : Type) (cfg : TransferConfig) where
  context : State → Context G1 Tom cfg
  proceeds : State → Bool
  cache : (a : State) → RootCache (context a) Addr

/-- The premises needed on each holder's supported state before entering the
same public device simulation. `prior` bounds the actual tuple cache. -/
structure AdmittedHolder {State Addr : Type} (P : BeforeDevice (G1 := G1) (Tom := Tom) State Addr cfg)
    (before : ProbComp State) (w : (a : State) → Witness (P.context a)) (prior : Nat) : Prop where
  admitted : ∀ a ∈ support before, P.proceeds a = true → Admitted (P.context a) (w a)
  blindingNonzero : ∀ a ∈ support before, P.proceeds a = true → (P.context a).HT ≠ 0
  transferNonempty : ∀ a ∈ support before, P.proceeds a = true → 0 < (P.context a).stmt.commitments.length * cfg.reps
  cacheSize : ∀ a ∈ support before, P.proceeds a = true →
    ∃ qs : List Addr, qs.length ≤ prior ∧ ∀ q, (P.cache a q).isSome → q ∈ qs

variable {State Addr : Type} [DecidableEq Addr]

/-- Device bytes and cache effects are produced only after the actual
predecessor stages have succeeded. The observer may emit the full packet,
including the core and earlier plugin outputs in its argument `a`. -/
noncomputable def realWithDevice {Observed : Type} (P : BeforeDevice (G1 := G1) (Tom := Tom) State Addr cfg)
    (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Addr)
    (before : ProbComp State) (w : (a : State) → Witness (P.context a))
    (observe : (a : State) → Option (Output G1 Tom Addr cfg (P.context a).stmt.commitments.length) → ProbComp Observed) :
    ProbComp Observed := do
  let a ← before
  if P.proceeds a then
    real (P.context a) hb enc (w a) (P.cache a) >>= fun out => observe a (some out)
  else observe a none

/-- Simulate only the device stage on the already sampled common public
state. Earlier aborts take the same short-circuit branch. -/
noncomputable def simWithDevice {Observed : Type} (P : BeforeDevice (G1 := G1) (Tom := Tom) State Addr cfg)
    (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Addr) (before : ProbComp State)
    (observe : (a : State) → Option (Output G1 Tom Addr cfg (P.context a).stmt.commitments.length) → ProbComp Observed) :
    ProbComp Observed := do
  let a ← before
  if P.proceeds a then
    sim (P.context a) hb enc (P.cache a) >>= fun out => observe a (some out)
  else observe a none

/-- Change only the device stage of a larger presentation. The input state
and therefore all correlations between the public commitments, earlier
proofs and prior cache have exactly the original distribution. -/
theorem device_stage_tv {Observed : Type} [MeasurableSpace Observed]
    (P : BeforeDevice (G1 := G1) (Tom := Tom) State Addr cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Addr)
    (before : ProbComp State) (w : (a : State) → Witness (P.context a)) (q : Nat)
    (ok : AdmittedHolder P before w q)
    (observe : (a : State) → Option (Output G1 Tom Addr cfg (P.context a).stmt.commitments.length) → ProbComp Observed)
    (loss : ℝ≥0∞) (hLoss : ∀ a ∈ support before, P.proceeds a = true →
      rootLoss (P.context a) q + ((P.context a).cap * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) +
        128 * (2 / ((p256Order - 1 : Nat) : ℝ≥0∞))) ≤ loss) :
    measureETVDist (realWithDevice P hb enc before w observe) (simWithDevice P hb enc before observe) ≤ loss := by
  let : MeasurableSpace State := ⊤
  unfold realWithDevice simWithDevice
  refine (measureETVDist_bind_bind_le_lintegral before _ _ Measurable.of_discrete Measurable.of_discrete
    (fun _ => loss) (ae_evalDist_of_forall_mem_support before fun a ha => ?_)).trans ?_
  · cases hgo : P.proceeds a with
    | false => simp [measureETVDist_self]
    | true =>
      simp only [ite_true]
      obtain ⟨prior, hq, hprior⟩ := ok.cacheSize a ha hgo
      have hm : rootLoss (P.context a) prior.length ≤ rootLoss (P.context a) q := by
        unfold rootLoss
        exact add_le_add (add_le_add (ENNReal.div_le_div_right (by exact_mod_cast hq) _) le_rfl) le_rfl
      exact (real_sim_observer_tv (P.context a) hb enc (w a) (ok.admitted a ha hgo) (ok.blindingNonzero a ha hgo)
        (ok.transferNonempty a ha hgo) (P.cache a) prior hprior (fun out => observe a (some out))).trans
        ((add_le_add hm le_rfl).trans (hLoss a ha hgo))
  · rw [lintegral_const]
    exact mul_le_of_le_one_right' (evalDist_apply_univ_le_one _)

/-- The remaining premise for the two-holder joint presentation comparison
is a bound for the complete public state of the earlier stages. In
particular it must cover the same disclosed values and signed-index map,
the entire core commitment vector, all other plugin outputs and state the
observer can correlate with the enrollment. -/
theorem joint_presentation_tv {Observed : Type} [MeasurableSpace Observed]
    (P : BeforeDevice (G1 := G1) (Tom := Tom) State Addr cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Addr)
    (left right : ProbComp State) (wl wr : (a : State) → Witness (P.context a)) (q : Nat)
    (hl : AdmittedHolder P left wl q) (hr : AdmittedHolder P right wr q)
    (observe : (a : State) → Option (Output G1 Tom Addr cfg (P.context a).stmt.commitments.length) → ProbComp Observed)
    (deviceLoss restLoss : ℝ≥0∞)
    (hLoss : ∀ a, P.proceeds a = true →
      rootLoss (P.context a) q + ((P.context a).cap * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) +
        128 * (2 / ((p256Order - 1 : Nat) : ℝ≥0∞))) ≤ deviceLoss)
    (rest : letI : MeasurableSpace State := ⊤; measureETVDist left right ≤ restLoss) :
    measureETVDist (realWithDevice P hb enc left wl observe) (realWithDevice P hb enc right wr observe) ≤
      deviceLoss + restLoss + deviceLoss := by
  let : MeasurableSpace State := ⊤
  have hmid : measureETVDist (simWithDevice P hb enc left observe) (simWithDevice P hb enc right observe) ≤ restLoss :=
    (measureETVDist_bind_le _ _ _ Measurable.of_discrete).trans rest
  have hleft := device_stage_tv P hb enc left wl q hl observe deviceLoss (fun a _ => hLoss a)
  have hright := device_stage_tv P hb enc right wr q hr observe deviceLoss (fun a _ => hLoss a)
  rw [measureETVDist_comm] at hright
  refine (measureETVDist_triangle _ (simWithDevice P hb enc right observe) _).trans (add_le_add ?_ hright)
  exact (measureETVDist_triangle _ (simWithDevice P hb enc left observe) _).trans (add_le_add hleft hmid)

/-- The signer has positive success and a uniform cutoff tail at each reached
state that actually calls the device. Earlier aborts need no retry premise. -/
abbrev HolderRetryBound (P : BeforeDevice (G1 := G1) (Tom := Tom) State Addr cfg)
    (before : ProbComp State) (w : (a : State) → Witness (P.context a)) (tail : ℝ≥0∞) : Prop :=
  ∀ a ∈ support before, P.proceeds a = true → RetryBound (P.context a) (w a) tail

/-- The complete holder uses fresh salts until the device signs when the
preceding stages succeed. A previous failure takes the original skip branch. -/
noncomputable def realWithEventualDevice {Observed : Type} [MeasurableSpace Observed]
    (P : BeforeDevice (G1 := G1) (Tom := Tom) State Addr cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Addr)
    (before : ProbComp State) (w : (a : State) → Witness (P.context a))
    (observe : (a : State) → Option (Output G1 Tom Addr cfg (P.context a).stmt.commitments.length) → ProbComp Observed) :
    Measure Observed := by
  let : MeasurableSpace State := ⊤
  exact (𝒟[before]).bind fun a => if P.proceeds a then
    realEventualThen (P.context a) hb enc (w a) (P.cache a) (fun out => observe a (some out))
  else 𝒟[observe a none]

/-- The observation law is complete on both branches of the preceding-stage
short-circuit when each reached signer call succeeds almost surely. -/
theorem realWithEventualDevice_univ {Observed : Type} [MeasurableSpace Observed]
    (P : BeforeDevice (G1 := G1) (Tom := Tom) State Addr cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Addr)
    (before : ProbComp State) (w : (a : State) → Witness (P.context a))
    (observe : (a : State) → Option (Output G1 Tom Addr cfg (P.context a).stmt.commitments.length) → ProbComp Observed)
    (tail : ℝ≥0∞) (retry : HolderRetryBound P before w tail) :
    realWithEventualDevice P hb enc before w observe Set.univ = 1 := by
  let : MeasurableSpace State := ⊤
  rw [realWithEventualDevice, Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]
  calc
    _ = ∫⁻ _ : State, 1 ∂𝒟[before] := by
      apply lintegral_congr_ae
      filter_upwards [ae_evalDist_of_forall_mem_support before fun a ha => ha] with a ha
      cases hgo : P.proceeds a with
      | false => simp
      | true =>
        simp only [ite_true]
        exact realEventualThen_univ (P.context a) hb enc (w a) (P.cache a) _ tail (retry a ha hgo)
    _ = 1 := by rw [lintegral_const, evalDist_apply_univ_eq_one, mul_one]

/-- Remove only the artificial signer cutoff. The original state, previous
failure behavior and observer are shared by both branches. -/
theorem holder_retry_tv {Observed : Type} [MeasurableSpace Observed]
    (P : BeforeDevice (G1 := G1) (Tom := Tom) State Addr cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Addr)
    (before : ProbComp State) (w : (a : State) → Witness (P.context a))
    (observe : (a : State) → Option (Output G1 Tom Addr cfg (P.context a).stmt.commitments.length) → ProbComp Observed)
    (tail : ℝ≥0∞) (retry : HolderRetryBound P before w tail) :
    (𝒟[realWithDevice P hb enc before w observe]).statEDist (realWithEventualDevice P hb enc before w observe) ≤ tail := by
  let : MeasurableSpace State := ⊤
  rw [realWithDevice, realWithEventualDevice, evalDist_bind _ _ Measurable.of_discrete]
  refine (Measure.statEDist_bind_bind_le_lintegral _ _ _ Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable (fun _ => tail) (ae_evalDist_of_forall_mem_support before fun a ha => ?_)).trans ?_
  · cases hgo : P.proceeds a with
    | false => simp [Measure.statEDist_self]
    | true =>
      simp only [ite_true]
      exact realEventualThen_tv (P.context a) hb enc (w a) (P.cache a) _ tail (retry a ha hgo)
  · rw [lintegral_const, evalDist_apply_univ_eq_one, mul_one]

/-- The capped simulator for an entire holder also simulates its uncapped
signer call, with the original prior-state sampling and one extra tail. -/
theorem eventual_device_stage_tv {Observed : Type} [MeasurableSpace Observed]
    (P : BeforeDevice (G1 := G1) (Tom := Tom) State Addr cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Addr)
    (before : ProbComp State) (w : (a : State) → Witness (P.context a)) (q : Nat)
    (ok : AdmittedHolder P before w q)
    (observe : (a : State) → Option (Output G1 Tom Addr cfg (P.context a).stmt.commitments.length) → ProbComp Observed)
    (tail loss : ℝ≥0∞) (retry : HolderRetryBound P before w tail)
    (hLoss : ∀ a ∈ support before, P.proceeds a = true →
      rootLoss (P.context a) q + ((P.context a).cap * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) +
        128 * (2 / ((p256Order - 1 : Nat) : ℝ≥0∞))) ≤ loss) :
    (realWithEventualDevice P hb enc before w observe).statEDist (𝒟[simWithDevice P hb enc before observe]) ≤
      tail + loss := by
  have h := holder_retry_tv P hb enc before w observe tail retry
  rw [Measure.statEDist_comm] at h
  exact (Measure.statEDist_triangle _ (𝒟[realWithDevice P hb enc before w observe]) _).trans
    (add_le_add h (device_stage_tv P hb enc before w q ok observe loss hLoss))

/-- Lift an established capped two-holder comparison through both actual
fresh-salt loops. Its error increases by the two conditional cutoff tails. -/
theorem eventual_holders_tv_of_capped {Observed : Type} [MeasurableSpace Observed]
    (P : BeforeDevice (G1 := G1) (Tom := Tom) State Addr cfg) (hb : cfg.bc ≤ 384) (enc : Encoder G1 Tom Addr)
    (left right : ProbComp State) (wl wr : (a : State) → Witness (P.context a))
    (observe : (a : State) → Option (Output G1 Tom Addr cfg (P.context a).stmt.commitments.length) → ProbComp Observed)
    (tailL loss tailR : ℝ≥0∞) (retryL : HolderRetryBound P left wl tailL) (retryR : HolderRetryBound P right wr tailR)
    (capped : measureETVDist (realWithDevice P hb enc left wl observe) (realWithDevice P hb enc right wr observe) ≤ loss) :
    (realWithEventualDevice P hb enc left wl observe).statEDist (realWithEventualDevice P hb enc right wr observe) ≤
      tailL + loss + tailR := by
  have hL := holder_retry_tv P hb enc left wl observe tailL retryL
  have hR := holder_retry_tv P hb enc right wr observe tailR retryR
  rw [Measure.statEDist_comm] at hL
  refine (Measure.statEDist_triangle _ (𝒟[realWithDevice P hb enc right wr observe]) _).trans (add_le_add ?_ hR)
  exact (Measure.statEDist_triangle _ (𝒟[realWithDevice P hb enc left wl observe]) _).trans (add_le_add hL capped)

/-- If the two public transcripts expose different fixed values of an
observer-readable field, their statistical distance is one. This includes
distinct disclosed values and any explicitly exposed enrollment label. -/
theorem distinct_public_projection_tv {Out Public : Type} [MeasurableSpace Out] [DiscreteMeasurableSpace Out]
    (left right : ProbComp Out) (read : Out → Public) {p q : Public} (hpq : p ≠ q)
    (hleft : ∀ x ∈ support left, read x = p) (hright : ∀ x ∈ support right, read x = q) :
    measureETVDist left right = 1 := by
  have hl : Pr{let x ← left}[read x = p] = 1 := by
    rw [prEvent_congr_of_support left _ (fun _ => True) (fun x hx => iff_true_intro (hleft x hx))]
    exact prEvent_true_eq_one left
  have hr : Pr{let x ← right}[read x = p] = 0 := by
    rw [prEvent_congr_of_support right _ (fun _ => False) (fun x hx => iff_false_intro (by
      rw [hright x hx]
      exact Ne.symm hpq))]
    simp
  have h := prEvent_le_prEvent_add_measureETVDist left right (fun x => read x = p) Measurable.of_discrete
  rw [hl, hr, zero_add] at h
  exact le_antisymm (measureETVDist_le_one _ _) h

end DeviceBinding.SharedCorePresentationPrivacy
