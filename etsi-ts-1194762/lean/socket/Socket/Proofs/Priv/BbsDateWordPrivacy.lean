-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.BbsDateEarlyTape
import Socket.Proofs.Priv.BbsDateOpeningCost

/-! # Privacy of the unfiltered 48-octet, early-return BBS/date holder -/
open OracleComp OracleSpec ENNReal
open OracleComp.ProgramLogic.Relational
namespace Socket.BbsDate.Profile

variable {F G G₂ : Type} [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
  {u n : ℕ} [DecidableEq G] [SampleableType F] [SampleableType (Nonzero F)]
  [SampleableType (Nonzero G)] [DecidableEq (Address F G G₂ u n)]
local notation "H" => Address F G G₂ u n
local notation "Out" => Output F G u n
local notation "Cred" => Credential F G u n
local notation "Prog" => OracleObservation.Program H F

/-- A common request handler may refuse, select a credential, or issue one
honestly. The holder's randomness and commitment are fresh at each call. -/
noncomputable def provided {Q : Type} (offer : Q → ProbComp (Option Cred)) (holder : Cred → Prog (Option Out)) :
    QueryImpl (Q →ₒ Option Out) Prog := fun q => do
  let oc ← liftComp (offer q) (unifSpec + (H →ₒ F))
  match oc with
  | none => pure none
  | some cred => holder cred

noncomputable def observeHolder {Q : Type} (offer : Q → ProbComp (Option Cred)) (holder : Cred → Prog (Option Out))
    (p : OracleComp ((unifSpec + (H →ₒ F)) + (Q →ₒ Option Out)) Bool) (σ : Cache H F) : ProbComp Bool :=
  OracleObservation.output (simulateQ (withHolder (provided offer holder)) p) σ

omit [DecidableEq G] [SampleableType (Nonzero F)] [SampleableType (Nonzero G)] in
private theorem provided_equiv {Q : Type} (offer : Q → ProbComp (Option Cred))
    (a b : Cred → Prog (Option Out)) (h : ∀ c, OracleObservation.Equivalent (a c) (b c))
    (p : OracleComp ((unifSpec + (H →ₒ F)) + (Q →ₒ Option Out)) Bool) (σ : Cache H F) :
    observeHolder offer a p σ =ᵈ observeHolder offer b p σ := by
  have e := OracleObservation.simulate (withHolder (provided offer a)) (withHolder (provided offer b)) (fun t => ?_) p
  · simpa only [bind_pure, observeHolder] using e pure σ
  · rcases t with _ | q
    · exact fun _ _ => EvalDistEq.rfl
    · unfold withHolder provided
      refine OracleObservation.bind (fun _ _ => EvalDistEq.rfl) fun oc => ?_
      cases oc with
      | none => exact fun _ _ => EvalDistEq.rfl
      | some c => exact h c

set_option exponentiation.threshold 512 in
/-- Uniform octets, identity-opening failure and the early return together
are compared directly to the conditioned ideal holder for any adaptive observer. -/
theorem wordHolder_observer_tv (P : Parameters F G G₂ u n) {r : ℕ} [NeZero r]
    (hr : r ≤ 2 ^ 256) (codec : Fin r ≃ F) {Q : Type} (offer : Q → ProbComp (Option Cred))
    (p : OracleComp ((unifSpec + (H →ₒ F)) + (Q →ₒ Option Out)) Bool)
    (qp : ℕ) (hq : IsQueryBoundP p (· matches .inr _) qp) (σ : Cache H F) :
    letI : MeasurableSpace Bool := ⊤
    measureETVDist
      (observeHolder offer (fun c => wordHolder true P c codec (wordResidue <$> ($ᵗ Fin (2 ^ 384)))) p σ)
      (observeHolder offer ((honestRaw P).present ()) p σ) ≤
      qp * (scalarBudget u n * (2 ^ 128 : ℝ≥0∞)⁻¹ + (Nat.card F : ℝ≥0∞)⁻¹) := by
  let : MeasurableSpace Bool := ⊤
  let : MeasurableSpace (Bool × Cache H F) := ⊤
  let draw : ProbComp (Fin r) := wordResidue <$> ($ᵗ Fin (2 ^ 384))
  let eager := fun c => wordHolder false P c codec draw
  rw [measureETVDist_congr (provided_equiv offer _ eager (fun c => wordHolder_early_equiv P c codec draw) p σ)
    EvalDistEq.rfl]
  simp only [observeHolder, OracleObservation.output, withHolder_run]
  refine (measureETVDist_map_le _ _ Prod.fst Measurable.of_discrete).trans ?_
  refine measureETVDist_simulateQ_run_le_queryBoundP_mul _ _ (· matches .inr _)
    (fun t ht τ => ?_) (fun t ht τ => ?_) p hq σ
  · rcases t with _ | q
    · contradiction
    · let : MeasurableSpace (Option Out × Cache H F) := ⊤
      simp only [roImplWith, provided, simulateQ_bind, StateT.run_bind, roImpl_liftComp, bind_map_left]
      refine tv_bind_discrete_le _ _ _ _ fun oc => ?_
      cases oc with
      | none => simp [measureETVDist_self]
      | some c =>
        change measureETVDist ((simulateQ roImpl (wordHolder false P c codec draw)).run τ)
          ((simulateQ roImpl ((honestRaw P).present () c)).run τ) ≤ _
        rw [wordHolder_eager_run]
        exact wordHolder_conditioned_tv P c hr codec τ
  · rcases t with _ | _
    · rfl
    · exact (ht rfl).elim

open Classical in
noncomputable def issuedOffer (P : Parameters F G G₂ u n) {D : Type}
    (issue : IssuerKey P → D → ProbComp Cred) (adm : D → Prop) (key : IssuerKey P)
    (q : Unit × D) : ProbComp (Option Cred) :=
  if adm q.2 then some <$> issue key q.2 else pure none

private theorem issued_observe_raw (P : Parameters F G G₂ u n) {D : Type}
    (issue : IssuerKey P → D → ProbComp Cred) (adm : D → Prop) (key : IssuerKey P)
    (A : ZKAdv H F G₂ Unit D Out) :
    observeHolder (issuedOffer P issue adm key) ((honestRaw P).present ()) (A.run P.core.pk) (fun _ => none) =
      Prod.fst <$> (simulateQ (roImplWith (rawImpl P issue adm key)) (A.run P.core.pk)).run (fun _ => none) := by
  classical
  have eval : (fun q => simulateQ roImpl (provided (issuedOffer P issue adm key) ((honestRaw P).present ()) q)) =
      rawImpl P issue adm key := by
    funext q τ
    change (simulateQ roImpl _).run τ = (rawImpl P issue adm key q).run τ
    by_cases h : adm q.2
    · simp only [provided, issuedOffer, rawImpl, h, ite_true, simulateQ_bind, StateT.run_bind, roImpl_liftComp,
        bind_map_left, StateT.run_lift, bind_assoc, pure_bind]
    · simp [provided, issuedOffer, rawImpl, h]
  simp only [observeHolder, OracleObservation.output, withHolder_run, eval]

set_option exponentiation.threshold 512 in
noncomputable def wordZKReal (P : Parameters F G G₂ u n) {r : ℕ} [NeZero r] (codec : Fin r ≃ F)
    {D : Type} (keyGen : ProbComp (IssuerKey P)) (issue : IssuerKey P → D → ProbComp Cred) (adm : D → Prop)
    (A : ZKAdv H F G₂ Unit D Out) : ProbComp Bool :=
  keyGen >>= fun key => observeHolder (issuedOffer P issue adm key)
    (fun c => wordHolder true P c codec (wordResidue <$> ($ᵗ Fin (2 ^ 384)))) (A.run P.core.pk) (fun _ => none)

set_option exponentiation.threshold 512 in
theorem wordHolder_zeroKnowledge [SampleableType G] (P : Parameters F G G₂ u n)
    {r : ℕ} [NeZero r] (hr : r ≤ 2 ^ 256) (codec : Fin r ≃ F)
    {D : Type} (keyGen : ProbComp (IssuerKey P)) (issue : IssuerKey P → D → ProbComp Cred) (adm : D → Prop)
    (hIssue : ∀ k d, adm d → ∀ cred ∈ support (issue k d), ValidCredential P cred)
    (A : ZKAdv H F G₂ Unit D Out) (q qp : ℕ)
    (hR : ∀ pk, IsQueryBoundP (A.run pk) (· matches .inl (.inr _)) q)
    (hP : ∀ pk, IsQueryBoundP (A.run pk) (· matches .inr _) qp) :
    let Z := zkSetup P keyGen issue adm
    ENNReal.absDiff (Pr{let b ← wordZKReal P codec keyGen issue adm A}[b = true])
      (Pr{let b ← Z.zkExp A true}[b = true]) ≤
      qp * (scalarBudget u n * (2 ^ 128 : ℝ≥0∞)⁻¹ + (Nat.card F : ℝ≥0∞)⁻¹) +
      (qp * (4 * preFailure F) + qp *
        ∑ i, ((entryAt (F := F) (G := G) (G₂ := G₂) (u := u) (n := n) i).tries : ℝ≥0∞) *
          ((q + qp * 5) * predict F i)) := by
  let : MeasurableSpace Bool := ⊤
  refine (ENNReal.absDiff_triangle _ (Pr{let b ← zkExpRaw P keyGen issue adm A}[b = true]) _).trans
    (add_le_add ?_ (s3Prime_raw P keyGen issue adm hIssue A q qp hR hP))
  refine (absDiff_le_tv _ _).trans ?_
  unfold wordZKReal zkExpRaw
  refine tv_bind_discrete_le _ _ _ _ fun key => ?_
  rw [← issued_observe_raw P issue adm key A]
  refine wordHolder_observer_tv P hr codec _ _ qp ?_ _
  convert hP P.core.pk using 1
  funext t
  cases t <;> rfl

end Socket.BbsDate.Profile
