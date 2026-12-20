-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1SampleAdaptive
import DeviceBinding.AcceptedBbsPort

/-! # A public source for the BBS auxiliary pair

An earlier accepted typed BBS presentation exposes exactly the two
points needed for the rerandomization of Tessaro and Zhu §5.2. The
verification key and a public pairing test suffice to check the pair.
This does not simulate the earlier presentation. Its public history
and table must have the same distribution in both experiments. -/

namespace DeviceBinding.AcceptedTranscript.G1.Adaptive

open G2 Socket OracleComp OracleSpec ENNReal MeasureTheory BbsVectorPrivacy

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000

local notation "Sample" => IssuerSample BlsG1
local notation "Points" => Option (BlsG1 × BlsG1)

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (pd : Agm.Bbs.PairingData BLSScalar BlsG1 BlsG2 GT)

/-- Read two public points. An absent pair, identity first point or
failed pairing equation yields no usable sample. -/
noncomputable def readSample : Points → Option Sample
  | none => none
  | some (u,v) =>
    if h : u ≠ 0 ∧ pd.pair u pd.W = pd.pair v pd.bp2 then some ⟨⟨u,h.1⟩,v⟩ else none

theorem readSample_valid (x : BLSScalar) (key : pd.W = x • pd.bp2)
    (nd : ∀ D, pd.pair D pd.bp2 = 0 → D = 0)
    {obs : Points} {t : Sample} (hit : readSample pd obs = some t) : t.Valid x := by
  rcases obs with _ | ⟨u,v⟩
  · contradiction
  simp only [readSample] at hit
  split at hit
  next ok =>
    cases hit
    exact IssuerSample.valid_of_pairing pd.pair pd.bp2 pd.W _ x key nd ok.2
  next => contradiction

/-- No signing query, second transcript, extraction or hidden attribute is
needed to obtain the auxiliary pair from an accepted BBS statement. -/
theorem readSample_of_accepts {L N : Nat} {s : BbsPortStatement L N}
    {r : BbsPortRequest L N} {proof : Agm.Bbs.Proof BLSScalar} {answer : Nat}
    (accept : (bbsPortFs r pd).accepts s proof answer = true) :
    readSample pd (some (s.Abar,s.Bbar)) ≠ none := by
  have check : Agm.Bbs.checks pd (s.native r) proof = true := (Bool.and_eq_true _ _).mp accept |>.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hA, -, -, -, -, -, -, -, -, hPair⟩ :=
    Agm.Bbs.checks_spec pd check
  have ok : s.Abar ≠ 0 ∧ pd.pair s.Abar pd.W = pd.pair s.Bbar pd.bp2 := ⟨hA,hPair⟩
  simp only [readSample, dite_eq_left ok, ne_eq, not_false_eq_true, reduceCtorEq]

variable {S R Y Device : Type}

theorem cumulativeLoss_mono (steps : List (Step S R Y Device)) {s d s' d' : Nat}
    (hs : s ≤ s') (hd : d ≤ d') : cumulativeLoss steps s d ≤ cumulativeLoss steps s' d' := by
  induction steps generalizing s d s' d' with
  | nil => exact le_rfl
  | cons step rest ih =>
    rw [cumulativeLoss, cumulativeLoss]
    have a := Nat.add_le_add_right hs step.queries
    have b := Nat.add_le_add_right hd step.queries
    exact add_le_add (callLoss_mono le_rfl a b)
      (ih (Nat.add_le_add_right a 3) (Nat.add_le_add_right b step.maxSets))

namespace Family
variable {limbs L : Nat} {cfg : TransferConfig} (f : Family R limbs L cfg)

/-- The simulated continuation uses only the selected public points.
On a missing sample it returns aborts and leaves the incoming table
unchanged at every wallet step. The observer still runs as usual. -/
noncomputable def priorSim (obs : Points) : Kernel R Visible (Reply limbs cfg) :=
  match readSample pd obs with
  | some t => f.sampleSim t
  | none => fun _ table => pure (none,table)

/-- Keep the entire random prefix, including prefixes without a valid pair.
On a good prefix the observed past may select both the sample and the
incoming table. Count a missing sample once for the whole adaptive run.
No assumption that the observer has already seen a presentation is free. -/
theorem adaptivePrivacyWithPrior {H : Type}
    (w : PrivateCredential L) (x : BLSScalar) (key : pd.W = x • pd.bp2)
    (nd : ∀ D, pd.pair D pd.bp2 = 0 → D = 0) (hHT : tomHT ≠ 0) (entries : 0 < limbs * cfg.reps)
    (steps : List (Step S R Visible (Reply limbs cfg)))
    (history : ProbComp H) (points : H → Points) (state : H → S) (table : H → MixedTable limbs cfg)
    (s d : Nat)
    (active : ∀ h ∈ support history, readSample pd (points h) ≠ none →
      OnPath (f.priorSim pd (points h)) (f.Eligible w x pd.bp2) steps (state h) (table h) ∧
      ∃ prior : PriorAddresses, prior.Covers (table h) ∧ scalarCount prior ≤ s ∧ prior.device.length ≤ d) :
    viewDistance (history >>= fun h => Prod.mk h <$> run (f.real w) steps (state h) (table h))
      (history >>= fun h => Prod.mk h <$> run (f.priorSim pd (points h)) steps (state h) (table h)) ≤
      Pr{let h ← history}[readSample pd (points h) = none] + cumulativeLoss steps s d := by
  let : MeasurableSpace H := ⊤
  let : MeasurableSpace (H × Result S R Visible (Reply limbs cfg)) := ⊤
  let bad : Set H := {h | readSample pd (points h) = none}
  have split := measureETVDist_bind_bind_le_of_bad history
    (fun h => Prod.mk h <$> run (f.real w) steps (state h) (table h))
    (fun h => Prod.mk h <$> run (f.priorSim pd (points h)) steps (state h) (table h))
    Measurable.of_discrete Measurable.of_discrete (bad := bad) MeasurableSet.of_discrete
    (cumulativeLoss steps s d) ?_
  · rw [prEvent_eq_evalDist_of_discrete]
    refine split.trans (add_le_add le_rfl ?_)
    exact mul_le_of_le_one_right' (prob_le_one)
  · apply ae_evalDist_of_forall_mem_support history
    intro h hh good
    obtain ⟨path,prior,cover,hs,hd⟩ := active h hh good
    have hsome : readSample pd (points h) ≠ none := good
    obtain ⟨t,hit⟩ := Option.ne_none_iff_exists'.mp hsome
    have short : f.priorSim pd (points h) = f.sampleSim t := by simp only [priorSim, hit]
    rw [short] at path ⊢
    exact (project_tv (Prod.mk h) _ _).trans
      ((f.adaptivePrivacyFromSample w x pd.bp2 t (readSample_valid pd x key nd hit) hHT entries
        steps (state h) (table h) path prior cover).trans (cumulativeLoss_mono _ hs hd))

/-- In the common-history game with a previous accepted BBS proof, the
extra charge vanishes. The earlier holder, arity, positions and policy
can differ from the new ones. The issuer key must be the same. -/
theorem adaptivePrivacyWithAccepted {H : Type}
    (w : PrivateCredential L) (x : BLSScalar) (key : pd.W = x • pd.bp2)
    (nd : ∀ D, pd.pair D pd.bp2 = 0 → D = 0) (hHT : tomHT ≠ 0) (entries : 0 < limbs * cfg.reps)
    (steps : List (Step S R Visible (Reply limbs cfg)))
    (history : ProbComp H) (points : H → Points) (state : H → S) (table : H → MixedTable limbs cfg)
    (priorAccepted : ∀ h ∈ support history, ∃ (l n : Nat) (r : BbsPortRequest l n)
      (stmt : BbsPortStatement l n) (proof : Agm.Bbs.Proof BLSScalar) (answer : Nat),
      (bbsPortFs r pd).accepts stmt proof answer = true ∧ points h = some (stmt.Abar,stmt.Bbar))
    (s d : Nat)
    (valid : ∀ h ∈ support history,
      OnPath (f.priorSim pd (points h)) (f.Eligible w x pd.bp2) steps (state h) (table h) ∧
      ∃ prior : PriorAddresses, prior.Covers (table h) ∧ scalarCount prior ≤ s ∧ prior.device.length ≤ d) :
    viewDistance (history >>= fun h => Prod.mk h <$> run (f.real w) steps (state h) (table h))
      (history >>= fun h => Prod.mk h <$> run (f.priorSim pd (points h)) steps (state h) (table h)) ≤
      cumulativeLoss steps s d := by
  have hit : Pr{let h ← history}[readSample pd (points h) = none] = 0 := by
    apply (OracleComp.prEvent_eq_zero_iff _ _).mpr
    intro h hh
    obtain ⟨_,_,_,_,_,_,accept,same⟩ := priorAccepted h hh
    rw [same]
    exact readSample_of_accepts pd accept
  have bound := f.adaptivePrivacyWithPrior pd w x key nd hHT entries steps history points state table
    s d (fun h hh _ => valid h hh)
  rwa [hit, zero_add] at bound

end Family
end DeviceBinding.AcceptedTranscript.G1.Adaptive
