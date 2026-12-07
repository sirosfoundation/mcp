-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2FourHolder
import DeviceBinding.G1ScalarContinuation
import Socket.Proofs.Priv.BbsDatePredict

/-! # The registered DATE proof with an independently sampled tape -/

namespace DeviceBinding.AcceptedTranscript.G2

open CanonicalFourSlot Socket OracleComp OracleSpec ENNReal MeasureTheory

set_option exponentiation.threshold 1024
set_option maxRecDepth 8000

private abbrev DateProof := Agm.Range.Proof BLSScalar BlsG1

section Date

variable {N : Nat} (cfg : DateRangePortConfig N) (pg : PedGens BlsG1) (s : DateRangePortStatement)
variable (cyclic : Function.Bijective (fun r : BLSScalar => r • pg.Y1))

abbrev DateScalarTape := DateRange.Tape BLSScalar (BbsDate.Profile.intervalLast (dateWidth cfg))

/-- The actual registered DATE stage with a newly drawn tape, using the
    original commitment and the same mixed oracle lookup as `dateFromTape`. -/
noncomputable def dateFromSampler {Device : Type} [SampleableType Device]
    (opening : BLSScalar × BLSScalar) (draw : ProbComp (DateScalarTape cfg)) : ScalarRun Device DateProof := do
  let tape ← StateT.lift draw
  dateFromTape cfg pg s cyclic opening tape

theorem dateFromSampler_run {Device : Type} [SampleableType Device]
    (opening : BLSScalar × BLSScalar) (draw : ProbComp (DateScalarTape cfg))
    (cache : Cache Key (FieldWord × Device)) :
    (dateFromSampler cfg pg s cyclic opening draw).run cache =
      (draw >>= fun tape => (dateFromTape cfg pg s cyclic opening tape).run cache) := by
  simp only [dateFromSampler, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]

/-- The DATE port recovers a deterministic first message when its external tape
    is frozen, even though its padded challenge answer is still randomized. -/
theorem dateFromTape_first_support {Device : Type} [SampleableType Device]
    (opening : BLSScalar × BLSScalar) (tape : DateScalarTape cfg)
    (cache : Cache Key (FieldWord × Device)) {z : DateProof × Cache Key (FieldWord × Device)}
    (hz : z ∈ support ((dateFromTape cfg pg s cyclic opening tape).run cache)) :
    (cfg.fs pg).firstMsg s z.1 = portDateFirst cfg
      (DateRange.first (dateModel cfg pg s cyclic) (dateWitness cfg opening) tape) := by
  simp only [dateFromTape, StateT.run_bind, StateT.run_pure, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨a, _, rfl⟩ := hz
  exact dateProof_first cfg pg s cyclic opening tape (scalarAnswer a.1.1)

/-- Distinct deterministic DATE first messages separate the complete proof
    and cache laws of fixed-tape invocations. -/
theorem dateFromTape_tv_eq_one {Device : Type} [SampleableType Device]
    (left right : BLSScalar × BLSScalar) (tl tr : DateScalarTape cfg)
    (cache : Cache Key (FieldWord × Device))
    (diff : portDateFirst cfg (DateRange.first (dateModel cfg pg s cyclic) (dateWitness cfg left) tl) ≠
      portDateFirst cfg (DateRange.first (dateModel cfg pg s cyclic) (dateWitness cfg right) tr)) :
    letI : MeasurableSpace (DateProof × Cache Key (FieldWord × Device)) := ⊤
    measureETVDist ((dateFromTape cfg pg s cyclic left tl).run cache)
      ((dateFromTape cfg pg s cyclic right tr).run cache) = 1 := by
  let : MeasurableSpace (DateProof × Cache Key (FieldWord × Device)) := ⊤
  let first := portDateFirst cfg (DateRange.first (dateModel cfg pg s cyclic) (dateWitness cfg left) tl)
  let event (o : DateProof × Cache Key (FieldWord × Device)) := (cfg.fs pg).firstMsg s o.1 = first
  let leftRun : ProbComp _ := (dateFromTape cfg pg s cyclic left tl).run cache
  let rightRun : ProbComp _ := (dateFromTape cfg pg s cyclic right tr).run cache
  have hleft : Pr{let z ← leftRun}[event z] = 1 :=
    (prEvent_eq_one_iff _ _).mpr (fun _ hz => dateFromTape_first_support cfg pg s cyclic left tl cache hz)
  have hright : Pr{let z ← rightRun}[event z] = 0 :=
    (prEvent_eq_zero_iff _ _).mpr fun _ hz hEvent =>
      diff (hEvent.symm.trans (dateFromTape_first_support cfg pg s cyclic right tr cache hz))
  have apart := measure_absDiff_apply_le_measureETVDist leftRun rightRun (s := {z | event z})
    MeasurableSet.of_discrete
  rw [← prEvent_eq_evalDist_of_discrete leftRun event, ← prEvent_eq_evalDist_of_discrete rightRun event,
    hleft, hright] at apart
  exact le_antisymm (measureETVDist_le_one _ _) (by simpa using apart)

/-- Drawing the DATE tape at its reached slot gives the same wallet law as
    choosing it independently before the four slots and using the fixed-tape
    wallet at the chosen value. The BBS stage sees the original cache. -/
theorem fourStages_dateFromSampler_eq {Device B P E : Type} [SampleableType Device]
    (bbs : ScalarRun Device (Option B)) (pm : B → DateProof → ScalarRun Device (Option P))
    (device : B → DateProof → P → ScalarRun Device (Option E))
    (opening : BLSScalar × BLSScalar) (draw : ProbComp (DateScalarTape cfg))
    (cache : Cache Key (FieldWord × Device)) :
    (fourStages bbs (fun _ => dateFromSampler cfg pg s cyclic opening draw) pm device).run cache =ᵈ
      (draw >>= fun tape => (fourStages bbs (fun _ => dateFromTape cfg pg s cyclic opening tape) pm device).run cache) := by
  let run (bc : Option B × Cache Key (FieldWord × Device)) (tape : DateScalarTape cfg) : ProbComp _ := do
    let (b, next) := bc
    let some b := b | return (none, next)
    let (proof, next) ← (dateFromTape cfg pg s cyclic opening tape).run next
    let (p, next) ← (pm b proof).run next
    let some p := p | return (none, next)
    let (e, next) ← (device b proof p).run next
    return (e.map (fun x => (b, proof, p, x)), next)
  have swap := EvalDistEq.bind_bind_swap draw (bbs.run cache) (fun tape bc => run bc tape)
  refine EvalDistEq.trans ?_ swap.symm
  change (fourStages bbs (fun _ => dateFromSampler cfg pg s cyclic opening draw) pm device).run cache =ᵈ
    (bbs.run cache >>= fun bc => draw >>= run bc)
  unfold fourStages
  refine EvalDistEq.bind_right (bbs.run cache) fun bc => ?_
  obtain ⟨_ | b, next⟩ := bc
  · exact (EvalDistEq.bind_const _ _).symm
  · simp only [run, dateFromSampler_run, bind_assoc]
    exact EvalDistEq.rfl

/-- The public tape coordinates are the initial digit commitments and the
    response triples. Initial points are sampled via scalar multiplication. -/
private noncomputable def publicDateCoordinates : DateScalarTape cfg ≃
    DateRange.Transcript BLSScalar BlsG1 (BbsDate.Profile.intervalLast (dateWidth cfg)) :=
  Equiv.prodCongr (Equiv.piCongrRight fun _ => Equiv.ofBijective _ cyclic) (Equiv.refl _)

private def dateSimulationProof (c : BLSScalar) (tape : DateScalarTape cfg) : DateProof :=
  let model := dateModel cfg pg s cyclic
  let D := DateRange.fillLast model.bases model.Cprime (fun i => tape.1 i • pg.Y1)
  ⟨c, List.ofFn fun i => (D i, tape.2 i)⟩

/-- Reindex the honest tape at the selected challenge by the simulator's
    public coordinates. This reindexing does use the opening, only in the proof. -/
private noncomputable def dateTapeReindex (opening : BLSScalar × BLSScalar) (c : BLSScalar) :
    DateScalarTape cfg ≃ DateScalarTape cfg :=
  (DateRange.transcriptEquiv (dateModel cfg pg s cyclic) (dateWitness cfg opening) c).trans
    (publicDateCoordinates cfg pg cyclic).symm

private theorem dateSimulationProof_reindex (opening : BLSScalar × BLSScalar)
    (hw : DateRange.Related (dateModel cfg pg s cyclic) (dateWitness cfg opening))
    (c : BLSScalar) (tape : DateScalarTape cfg) :
    dateSimulationProof cfg pg s cyclic c (dateTapeReindex cfg pg s cyclic opening c tape) =
      dateProof cfg pg s cyclic opening tape c := by
  let model := dateModel cfg pg s cyclic
  let w := dateWitness cfg opening
  let t := dateTapeReindex cfg pg s cyclic opening c tape
  have coords : publicDateCoordinates cfg pg cyclic t = DateRange.transcriptEquiv model w c tape :=
    (publicDateCoordinates cfg pg cyclic).apply_symm_apply _
  have observed := (congrArg (DateRange.observe model c) coords).trans
    (DateRange.observe_transcriptEquiv model w hw c tape)
  have digits : DateRange.fillLast model.bases model.Cprime (fun i => t.1 i • pg.Y1) =
      DateRange.digitCommitments model w tape.1 :=
    congrArg (fun z => z.1.D) observed
  have responses : t.2 = DateRange.respond model w tape c :=
    Option.some.inj (congrArg Prod.snd observed)
  change Agm.Range.Proof.mk c (List.ofFn fun i =>
    (DateRange.fillLast model.bases model.Cprime (fun j => t.1 j • pg.Y1) i, t.2 i)) = _
  rw [digits, responses]
  rfl

variable {Device : Type} [SampleableType Device]

/-- Simulate the DATE proof and program the full mixed answer at the key the
    registered DATE verifier will actually read. A prior hit aborts unchanged. -/
noncomputable def dateSim : ScalarRun Device (Option DateProof) := fun cache => do
  let answer ← $ᵗ (FieldWord × Device)
  let tape ← $ᵗ DateScalarTape cfg
  let proof := dateSimulationProof cfg pg s cyclic (scalarAnswer answer.1) tape
  pure (ScalarContinuation.program (scalarKey 1 (cfg.payload s ((cfg.fs pg).firstMsg s proof)))
    true proof answer cache)

/-- The simulator writes only to the actual registered key of its own slot. -/
theorem dateSim_offSlot (cache : Cache Key (FieldWord × Device)) (key : Key)
    (off : ∀ text, key ≠ scalarKey 1 text) {z : Option (DateProof) × Cache Key (FieldWord × Device)}
    (hz : z ∈ support ((dateSim cfg pg s cyclic).run cache)) : z.2 key = cache key := by
  simp only [dateSim, StateT.run, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨answer, _, tape, _, rfl⟩ := hz
  exact ScalarContinuation.program_other (off _) _ _ _ _

private def dateText (opening : BLSScalar × BLSScalar) (tape : DateScalarTape cfg) : ByteArray :=
  cfg.payload s (portDateFirst cfg (DateRange.first (dateModel cfg pg s cyclic) (dateWitness cfg opening) tape))

private theorem dateFromTape_lookup (opening : BLSScalar × BLSScalar) (tape : DateScalarTape cfg)
    (cache : Cache Key (FieldWord × Device)) :
    ((fun o => (some o.1, o.2)) <$> (dateFromTape cfg pg s cyclic opening tape).run cache) =
      ScalarContinuation.lookup (scalarKey 1 (dateText cfg pg s cyclic opening tape)) true
        (fun word => dateProof cfg pg s cyclic opening tape (scalarAnswer word)) cache := by
  simp only [dateFromTape, dateText, ScalarContinuation.lookup, StateT.run_bind,
    StateT.run_pure, map_bind, map_pure, ↓reduceIte]

private theorem dateText_point (opening : BLSScalar × BLSScalar)
    (hw : DateRange.Related (dateModel cfg pg s cyclic) (dateWitness cfg opening)) (text : ByteArray) :
    Pr{let t ← $ᵗ DateScalarTape cfg}[dateText cfg pg s cyclic opening t = text] ≤
      (blsOrder : ℝ≥0∞)⁻¹ := by
  classical
  let model := dateModel cfg pg s cyclic
  let w := dateWitness cfg opening
  have textInjective : Function.Injective (fun t => cfg.payload s (portDateFirst cfg t)) := by
    intro a b eq
    have first := (cfg.payload_inj eq).2
    apply DateRange.First.ext <;> funext i
    · simpa [portDateFirst] using congrArg (fun t => t.digits (Fin.cast (dateDigitCount cfg).symm i)) first
    · simpa [portDateFirst] using congrArg (fun t => t.first (Fin.cast (dateDigitCount cfg).symm i)) first
    · simpa [portDateFirst] using congrArg (fun t => t.second (Fin.cast (dateDigitCount cfg).symm i)) first
  by_cases existsText : ∃ t, cfg.payload s (portDateFirst cfg t) = text
  · obtain ⟨t, rfl⟩ := existsText
    refine (prEvent_mono _ _ (fun a => DateRange.first model w a = t)
      (fun a ha => textInjective ha)).trans ?_
    have hb := DateRange.commitPredictable_entry model w t ((DateRange.relatedCheck_iff _ _).mpr hw)
    simpa only [DateRange.entry, prEvent_map, Nat.card_eq_fintype_card, ZMod.card] using hb
  · exact (prEvent_eq_zero_of_forall_not _ _ (fun a h =>
      existsText ⟨DateRange.first model w a, h⟩)).trans_le zero_le

private theorem dateProgram_eq_sim (opening : BLSScalar × BLSScalar)
    (hw : DateRange.Related (dateModel cfg pg s cyclic) (dateWitness cfg opening))
    (cache : Cache Key (FieldWord × Device)) :
    (do
      let tape ← $ᵗ DateScalarTape cfg
      let answer ← $ᵗ (FieldWord × Device)
      pure (ScalarContinuation.program (scalarKey 1 (dateText cfg pg s cyclic opening tape)) true
        (dateProof cfg pg s cyclic opening tape (scalarAnswer answer.1)) answer cache)) =ᵈ
      (dateSim cfg pg s cyclic).run cache := by
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right ($ᵗ (FieldWord × Device)) fun answer => ?_
  let c := scalarAnswer answer.1
  let reindex := dateTapeReindex cfg pg s cyclic opening c
  let render (tape : DateScalarTape cfg) : ProbComp _ :=
    let proof := dateSimulationProof cfg pg s cyclic c tape
    pure (ScalarContinuation.program (scalarKey 1 (cfg.payload s ((cfg.fs pg).firstMsg s proof)))
      true proof answer cache)
  have law := (SampleableType.map_uniformSample_evalDistEq_of_bijective reindex.bijective).bind_left render
  rw [bind_map_left] at law
  refine (EvalDistEq.bind_right ($ᵗ DateScalarTape cfg) (fun tape => ?_)).trans law
  change pure (ScalarContinuation.program _ true (dateProof cfg pg s cyclic opening tape c) answer cache) =ᵈ
    render (reindex tape)
  simp only [render, reindex, dateSimulationProof_reindex cfg pg s cyclic opening hw,
    dateProof_first, dateText]
  exact EvalDistEq.rfl

/-- DATE simulation from every reached cache, charging only prior DATE keys. -/
theorem dateUniform_sim_tv (opening : BLSScalar × BLSScalar)
    (hw : DateRange.Related (dateModel cfg pg s cyclic) (dateWitness cfg opening))
    (cache : Cache Key (FieldWord × Device)) (prior : Finset ByteArray) (cover : CoversScalarSlot 1 prior cache) :
    letI : MeasurableSpace (Option DateProof × Cache Key (FieldWord × Device)) := ⊤
    measureETVDist
      ((fun o => (some o.1, o.2)) <$> (dateFromSampler cfg pg s cyclic opening ($ᵗ DateScalarTape cfg)).run cache)
      ((dateSim cfg pg s cyclic).run cache) ≤
      (prior.card : ℝ≥0∞) * (blsOrder : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace (Option DateProof × Cache Key (FieldWord × Device)) := ⊤
  have law := dateProgram_eq_sim cfg pg s cyclic opening hw cache
  rw [← Socket.measureETVDist_congr EvalDistEq.rfl law]
  have real : ((fun o => (some o.1, o.2)) <$>
        (dateFromSampler cfg pg s cyclic opening ($ᵗ DateScalarTape cfg)).run cache) =
      (($ᵗ DateScalarTape cfg) >>= fun tape =>
        ScalarContinuation.lookup (scalarKey 1 (dateText cfg pg s cyclic opening tape)) true
          (fun word => dateProof cfg pg s cyclic opening tape (scalarAnswer word)) cache) := by
    simp only [dateFromSampler, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind]
    exact bind_congr fun tape => dateFromTape_lookup cfg pg s cyclic opening tape cache
  rw [real]
  exact ScalarContinuation.lookup_program_tv _ 1 _ _ _ cache prior cover
    (dateText_point cfg pg s cyclic opening hw)

end Date

end DeviceBinding.AcceptedTranscript.G2
