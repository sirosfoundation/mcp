-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.BbsDateWordCompleteness
import Socket.Proofs.Priv.DiscardedQueries
import Socket.Proofs.Priv.BbsDateProfileUnlink

/-! # The Annex order for the BBS proof and the date plugin

After BBS has exhausted its retries the holder returns INVALID immediately.
The range proof uses the shared commitment only after successful BBS proof
generation. The public observer has its own adaptive access to the same ROM.
-/
open OracleComp OracleSpec ENNReal
namespace Socket.BbsDate.Profile

variable {F G G₂ : Type} [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
  {u n : Nat} [DecidableEq G] [SampleableType F] [SampleableType (Nonzero F)]
  [SampleableType (Nonzero G)] [DecidableEq (Address F G G₂ u n)]
local notation "H" => Address F G G₂ u n
local notation "Out" => Output F G u n

/-- At a selected commitment, a failed BBS proof terminates the holder call.
Its own hash reads remain visible to the shared random oracle. -/
noncomputable def earlyAt (P : Parameters F G G₂ u n) (cred : Credential F G u n) (p : Nonzero G) :
    OracleObservation.Program H F (Option Out) := do
  let opn := opening P cred p
  let some b ← rawProve (bbsHash (n := n)) (P.core.withCommitment p) (cred.core.withOpening opn) | pure none
  let d ← DateRange.entry.prove (dateHash (G₂ := G₂) (u := u)) (rangeStmt P p) ⟨cred.bits, opn⟩
  pure (d.map fun π => (p,b,π))

noncomputable def earlyPresent (P : Parameters F G G₂ u n) (cred : Credential F G u n) :
    OracleObservation.Program H F (Option Out) := do
  let p ← liftComp ($ᵗ Nonzero G : ProbComp _) (unifSpec + (H →ₒ F))
  earlyAt P cred p

omit [DecidableEq (Address F G G₂ u n)] in
private theorem eager_expand (P : Parameters F G G₂ u n) (cred : Credential F G u n) :
    (honestRaw P).present () cred = (do
      let p ← liftComp ($ᵗ Nonzero G : ProbComp _) (unifSpec + (H →ₒ F))
      let b ← rawProve (bbsHash (n := n)) (P.core.withCommitment p) (cred.core.withOpening (opening P cred p))
      let d ← DateRange.entry.prove (dateHash (G₂ := G₂) (u := u)) (rangeStmt P p) ⟨cred.bits, opening P cred p⟩
      pure (do let b' ← b; let d' ← d; pure (p,b',d'))) := by
  simp only [Honest.present, seqDep, bind_assoc, pure_bind]
  refine bind_congr fun p => bind_congr fun b => bind_congr fun d => ?_
  exact congrArg pure (assemble_pair p b d)

/-- An arbitrary observer can continue to query the oracle after a failed
presentation. The early-return and eager holders have equal observable laws. -/
theorem earlyPresent_observational (P : Parameters F G G₂ u n) (cred : Credential F G u n) :
    OracleObservation.Equivalent (earlyPresent P cred) ((honestRaw P).present () cred) := by
  rw [eager_expand]
  unfold earlyPresent
  refine OracleObservation.bind (fun _ _ => EvalDistEq.rfl) fun p => ?_
  unfold earlyAt
  refine OracleObservation.bind (fun _ _ => EvalDistEq.rfl) fun b => ?_
  cases b with
  | none =>
    intro k c
    simp only [pure_bind, bind_assoc]
    exact (OracleObservation.discard _ (k none) c).symm
  | some b =>
    intro k c
    simp only [bind_assoc, pure_bind]
    have pair (d : Option (DateRange.Proof F G n)) : d.map (fun π => (p,b,π)) =
        (do let b' ← some b; let d' ← d; pure (p,b',d')) := by cases d <;> rfl
    simp_rw [pair]
    rfl

/-- A raw holder service can be expanded inside an ordinary oracle program.
Only its output, and future oracle answers, are exposed to the caller. -/
def withHolder {Key Val ι : Type} {S : OracleSpec ι} (step : QueryImpl S (OracleObservation.Program Key Val)) :
    QueryImpl ((unifSpec + (Key →ₒ Val)) + S) (OracleObservation.Program Key Val)
  | .inl t => liftM ((unifSpec + (Key →ₒ Val)).query t)
  | .inr s => step s

theorem withHolder_run {Key Chal ι A : Type} [DecidableEq Key] [SampleableType Chal]
    {S : OracleSpec ι} (step : QueryImpl S (OracleObservation.Program Key Chal))
    (p : OracleComp ((unifSpec + (Key →ₒ Chal)) + S) A) :
    simulateQ roImpl (simulateQ (withHolder step) p) =
      simulateQ (roImplWith (fun t => simulateQ roImpl (step t))) p := by
  apply QueryImpl.simulateQ_simulateQ_eq_of_apply
  intro t
  cases t with
  | inl t => exact simulateQ_spec_query ..
  | inr _ => rfl

/-- The issued holder as an ordinary query program, before interpreting the
cache. Issuance is sampled anew at each admissible request. -/
noncomputable def holderCall (P : Parameters F G G₂ u n) {Data : Type}
    (issue : IssuerKey P → Data → ProbComp (Credential F G u n)) (adm : Data → Prop)
    (k : IssuerKey P) (present : Credential F G u n → OracleObservation.Program H F (Option Out)) :
    QueryImpl ((Unit × Data) →ₒ Option Out) (OracleObservation.Program H F) := by
  classical
  exact fun q => if adm q.2 then do
    let cred ← liftComp (issue k q.2) (unifSpec + (H →ₒ F))
    present cred
  else pure none

private theorem eagerCall_run (P : Parameters F G G₂ u n) {Data : Type}
    (issue : IssuerKey P → Data → ProbComp (Credential F G u n)) (adm : Data → Prop) (k : IssuerKey P) :
    (fun q => simulateQ roImpl (holderCall P issue adm k ((honestRaw P).present ()) q)) = rawImpl P issue adm k := by
  classical
  funext q σ
  change (simulateQ roImpl _).run σ = (rawImpl P issue adm k q).run σ
  by_cases ha : adm q.2
  · simp only [holderCall, rawImpl, ha, ite_true, simulateQ_bind, StateT.run_bind, StateT.run_lift, roImpl_liftComp,
      bind_map_left, bind_assoc, pure_bind]
  · simp [holderCall, rawImpl, ha]

/-- The Annex-order presentation oracle for an adversary's indexed
credential pairs. -/
noncomputable def earlyUnlinkExp (P : Parameters F G G₂ u n)
    (A : UnlAdv H F Unit (Credential F G u n) Out) (side : Bool) : ProbComp Bool := by
  classical
  exact do
    let ((pairs, state), σ) ← (simulateQ roImpl A.choose).run (fun _ => none)
    let query : QueryImpl ((Unit × Nat) →ₒ Option Out) (OracleObservation.Program H F) := fun q =>
      match pairs[q.2]? with
      | none => pure none
      | some (l,r) => if admissible P q.1 l r then earlyPresent P (if side then r else l) else pure none
    OracleObservation.output (simulateQ (withHolder query) (A.guess state)) σ

theorem earlyUnlink_observational (P : Parameters F G G₂ u n)
    (A : UnlAdv H F Unit (Credential F G u n) Out) (side : Bool) :
    earlyUnlinkExp P A side =ᵈ unlinkExp (honestRaw P) (admissible P) A side := by
  classical
  unfold earlyUnlinkExp unlinkExp
  refine EvalDistEq.bind_right _ fun ⟨⟨pairs, state⟩, σ⟩ => ?_
  let calls (present : Credential F G u n → OracleObservation.Program H F (Option Out)) :
      QueryImpl ((Unit × Nat) →ₒ Option Out) (OracleObservation.Program H F) :=
    fun q => match pairs[q.2]? with
      | none => pure none
      | some (l,r) => if admissible P q.1 l r then present (if side then r else l) else pure none
  let eager := (honestRaw P).present ()
  have stateful : (fun q => simulateQ roImpl (calls eager q)) = presImpl (honestRaw P) (admissible P) pairs side := by
    funext q
    cases hp : pairs[q.2]? with
    | none => simp [calls, presImpl, hp]
    | some row =>
      rcases row with ⟨l,r⟩
      by_cases ha : admissible P q.1 l r <;> simp [calls, eager, presImpl, hp, ha]
  have e := OracleObservation.simulate (withHolder (calls (earlyPresent P))) (withHolder (calls eager))
    (fun t => ?_) (A.guess state)
  · have h := e pure σ
    simpa only [bind_pure, OracleObservation.output, withHolder_run, stateful,
      map_eq_bind_pure_comp, Function.comp_def] using h
  · rcases t with _ | q
    · exact fun _ _ => EvalDistEq.rfl
    · cases hp : pairs[q.2]? with
      | none => simp only [withHolder, calls, hp]; exact fun _ _ => EvalDistEq.rfl
      | some row =>
        rcases row with ⟨l,r⟩
        by_cases ha : admissible P q.1 l r
        · simpa only [withHolder, calls, hp, ha, ite_true, eager] using
            earlyPresent_observational P (if side then r else l)
        · simp only [withHolder, calls, hp, ha, ite_false]; exact fun _ _ => EvalDistEq.rfl

theorem earlyReturn_unlinkability [SampleableType G] (P : Parameters F G G₂ u n)
    (A : UnlAdv H F Unit (Credential F G u n) Out) :
    ENNReal.absDiff (Pr{let b ← earlyUnlinkExp P A false}[b = true])
      (Pr{let b ← earlyUnlinkExp P A true}[b = true]) = 0 := by
  rw [(earlyUnlink_observational P A false).prEvent_eq (· = true),
      (earlyUnlink_observational P A true).prEvent_eq (· = true)]
  exact unlinkAdv_raw_eq_zero P A

variable [DecidableEq F] [SampleableType G]

noncomputable def earlyZKExp (P : Parameters F G G₂ u n) {Data : Type}
    (keyGen : ProbComp (IssuerKey P)) (issue : IssuerKey P → Data → ProbComp (Credential F G u n))
    (adm : Data → Prop) (A : ZKAdv H F G₂ Unit Data Out) : ProbComp Bool :=
  keyGen >>= fun k => OracleObservation.output
    (simulateQ (withHolder (holderCall P issue adm k (earlyPresent P))) (A.run P.core.pk)) (fun _ => none)

omit [DecidableEq F] [SampleableType G] in
theorem earlyZKExp_observational (P : Parameters F G G₂ u n) {Data : Type}
    (keyGen : ProbComp (IssuerKey P)) (issue : IssuerKey P → Data → ProbComp (Credential F G u n))
    (adm : Data → Prop) (A : ZKAdv H F G₂ Unit Data Out) :
    earlyZKExp P keyGen issue adm A =ᵈ zkExpRaw P keyGen issue adm A := by
  classical
  unfold earlyZKExp zkExpRaw
  refine EvalDistEq.bind_right keyGen fun k => ?_
  have eq := OracleObservation.simulate (withHolder (holderCall P issue adm k (earlyPresent P)))
    (withHolder (holderCall P issue adm k ((honestRaw P).present ()))) (fun t => ?_) (A.run P.core.pk)
  · have h := eq pure (fun _ => none)
    simpa only [bind_pure, OracleObservation.output, withHolder_run, eagerCall_run] using h
  · cases t with
    | inl _ => exact fun _ _ => EvalDistEq.rfl
    | inr q =>
      by_cases ha : adm q.2
      · simp only [withHolder, holderCall, ha, ite_true]
        exact OracleObservation.bind (fun _ _ => EvalDistEq.rfl) (earlyPresent_observational P)
      · simp only [withHolder, holderCall, ha, ite_false]
        exact fun _ _ => EvalDistEq.rfl

omit [DecidableEq F] in
/-- The early-return real holder has the existing public-input joint simulator
and the same BBS retry and first-message programming losses. -/
theorem earlyReturn_zeroKnowledge (P : Parameters F G G₂ u n) {Data : Type}
    (keyGen : ProbComp (IssuerKey P)) (issue : IssuerKey P → Data → ProbComp (Credential F G u n))
    (adm : Data → Prop)
    (hIssue : ∀ k d, adm d → ∀ cred ∈ support (issue k d), ValidCredential P cred)
    (A : ZKAdv (Address F G G₂ u n) F G₂ Unit Data (Output F G u n)) (q qp : ℕ)
    (hR : ∀ pk, IsQueryBoundP (A.run pk) (· matches .inl (.inr _)) q)
    (hP : ∀ pk, IsQueryBoundP (A.run pk) (· matches .inr _) qp) :
    let Z := zkSetup P keyGen issue adm
    ENNReal.absDiff (Pr{let b ← earlyZKExp P keyGen issue adm A}[b = true])
      (Pr{let b ← Z.zkExp A true}[b = true]) ≤
      qp * (4 * preFailure F) + qp *
        ∑ i, ((entryAt (F := F) (G := G) (G₂ := G₂) (u := u) (n := n) i).tries : ℝ≥0∞) *
          ((q + qp * 5) * predict F i) := by
  rw [(earlyZKExp_observational P keyGen issue adm A).prEvent_eq (· = true)]
  exact s3Prime_raw P keyGen issue adm hIssue A q qp hR hP

end Socket.BbsDate.Profile
