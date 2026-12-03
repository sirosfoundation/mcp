-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.BbsDateProfile
import Socket.Proofs.ZK.Theorem

/-!
# SOCK-4 for the conditioned group-level BBS and date-range presentation

The key matches the fixed public key and issuance supplies valid group-level witnesses. This
profile uses typed tagged inputs and conditions BBS randomizers to be nonzero in each attempt.
The actual pre-challenge rejection path is covered by the separate cache-privacy and HVZK
theorems in BbsDateResampling.
-/

open OracleComp OracleSpec ENNReal

namespace Socket.BbsDate.Profile

variable {F G G₂ : Type} [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
  {u n : ℕ} [DecidableEq G] [SampleableType F] [SampleableType (Nonzero F)] [SampleableType (Nonzero G)]

/-- The issued signature and the date-digit representation, before refreshing the opening. -/
def ValidCredential (P : Parameters F G G₂ u n) (cred : Credential F G u n) : Prop :=
  Issued P.core cred.core ∧
  DateRange.weighted P.bases (DateRange.Witness.mk cred.bits 0).bit = cred.core.msg P.core.index - P.lo

omit [DecidableEq G] [SampleableType F] [SampleableType (Nonzero F)] [SampleableType (Nonzero G)] in
private theorem opening_eq (P : Parameters F G G₂ u n) (cred : Credential F G u n) (p : Nonzero G) :
    cred.core.msg P.core.index • P.core.Y₀ + opening P cred p • P.core.Y₁ = p.val := by
  let e := commitmentOpeningEquiv P.core.Y₀ P.core.Y₁ (P.core.cyclic ⟨P.core.Y₁, P.Y₁_nonzero⟩)
    (cred.core.msg P.core.index)
  exact congrArg Subtype.val (e.apply_symm_apply p)

private theorem honestValid (P : Parameters F G G₂ u n) (cred : Credential F G u n)
    (hw : ValidCredential P cred) : (honest P).Valid () cred := by
  intro p _ i
  have hp : cred.core.msg P.core.index • P.core.Y₀ + opening P cred p • P.core.Y₁ ≠ 0 :=
    (opening_eq P cred p).trans_ne p.property
  have h : (⟨_, hp⟩ : Nonzero G) = p := Subtype.ext (opening_eq P cred p)
  refine Fin.cases ?_ (fun _ => ?_) i
  · have hb := related_withCommitment P.core cred.core hw.1 (opening P cred p) hp
    rw [h] at hb
    exact (BbsDate.relatedCheck_iff _ _).mpr hb
  · have hr := DateRange.related_commitment P.core.Y₀ P.core.Y₁ P.lo P.bases P.last_nonzero
      (P.core.cyclic ⟨P.core.Y₁, P.Y₁_nonzero⟩) (cred.core.msg P.core.index) (opening P cred p)
      hp cred.bits hw.2
    rw [h] at hr
    exact (DateRange.relatedCheck_iff _ _).mpr hr

variable [SampleableType G] [DecidableEq F] [DecidableEq (Address F G G₂ u n)]

/-- The issuer's exponent is a scalar for the public key in the layout. -/
abbrev IssuerKey (P : Parameters F G G₂ u n) := {x : F // x • P.core.bp₂ = P.core.pk}

/-- The BBS and date simulators have exactly the public inputs available to SOCK-4. -/
noncomputable def zkSetup (P : Parameters F G G₂ u n) {Data : Type}
    (keyGen : ProbComp (IssuerKey P)) (issue : IssuerKey P → Data → ProbComp (Credential F G u n))
    (adm : Data → Prop) : ZKSetup (honest P) where
  K := IssuerKey P
  keyGen := keyGen
  PK := G₂
  pk _ := P.core.pk
  Data := Data
  issue := issue
  PubIn := Unit
  pubIn _ _ := ()
  simPub _ _ _ := $ᵗ Nonzero G
  Adm _ d := adm d
  St := Tapes F u n
  Resp := Responses F u n
  relB := relAt
  ep := entryAt
  sim := Fin.cases (motive := fun i => IssuerKey P → Stmts F G G₂ u n i →
    ProbComp (Option (Firsts G n i × F × Responses F u n i)))
    (fun k s => BbsDate.simulate s k.val) (fun _ _ s => DateRange.simulate s)

noncomputable def predict (F : Type) [Field F] : Fin 2 → ℝ≥0∞ :=
  Fin.cases (Nat.card (Nonzero F) : ℝ≥0∞)⁻¹ (fun _ => (Nat.card F : ℝ≥0∞)⁻¹)

omit [SampleableType G] [DecidableEq F] [DecidableEq (Address F G G₂ u n)] in
theorem honest_queryBound (P : Parameters F G G₂ u n) (req : Unit) (cred : Credential F G u n) :
    IsQueryBoundP ((honest P).present req cred) (· matches .inr _) 5 := by
  unfold Honest.present
  refine isQueryBoundP_bind (m := 5) (n := 0) ?_ (fun o _ => ?_)
  · exact (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp
      (isQueryBoundP_liftComp_zero (H := Address F G G₂ u n) (Chal := F) ((honest P).sampleOpn cred))
  · simp only [seqDep, bind_assoc, pure_bind, EntryProver.prove]
    refine isQueryBoundP_bind (m := 1) (n := 4) ?_ (fun a _ => ?_)
    · exact (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp
        (isQueryBoundP_fsRun BbsDate.entry (hashIn (u := u) (n := n) 0) (P.core.withCommitment o)
          (cred.core.withOpening (opening P cred o)) 4)
    · refine isQueryBoundP_bind (m := 0) (n := 1) ?_ (fun b _ => by simp)
      exact (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp
        (isQueryBoundP_fsRun DateRange.entry (hashIn (u := u) (n := n) 1) (rangeStmt P o)
          ⟨cred.bits, opening P cred o⟩ 1)

omit [DecidableEq F] in

/-- **SOCK-4** for the two-entry conditioned group profile. The exact HVZK simulators contribute
zero local simulation error. The bound charges only the first-message predictability term. -/
theorem s3Prime_conditioned (P : Parameters F G G₂ u n) {Data : Type}
    (keyGen : ProbComp (IssuerKey P)) (issue : IssuerKey P → Data → ProbComp (Credential F G u n))
    (adm : Data → Prop)
    (hIssue : ∀ k d, adm d → ∀ cred ∈ support (issue k d), ValidCredential P cred)
    (A : ZKAdv (Address F G G₂ u n) F G₂ Unit Data (Output F G u n)) (q qp : ℕ)
    (hR : ∀ pk, IsQueryBoundP (A.run pk) (· matches .inl (.inr _)) q)
    (hP : ∀ pk, IsQueryBoundP (A.run pk) (· matches .inr _) qp) :
    let Z := zkSetup P keyGen issue adm
    (Pr{let b ← Z.zkExp A false}[b = true] - Pr{let b ← Z.zkExp A true}[b = true]) +
      (Pr{let b ← Z.zkExp A true}[b = true] - Pr{let b ← Z.zkExp A false}[b = true]) ≤
      qp * ∑ i, ((entryAt (F := F) (G := G) (G₂ := G₂) (u := u) (n := n) i).tries : ℝ≥0∞) *
        ((q + qp * 5) * predict F i) := by
  let Z := zkSetup P keyGen issue adm
  have bound := s3Prime_noSimPredict Z (fun _ => 0) (predict F) 5
    (fun _ => rfl) (fun _ _ _ => Iff.rfl) ?_ ?_ ?_ ?_ (fun req cred => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp
      (honest_queryBound P req cred)) A q qp
    (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hR pk))
    (fun pk => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hP pk))
  · simpa only [zero_add, Nat.cast_ofNat, Z, zkSetup] using bound
  · intro i k d req ha cred hc p hp
    refine Fin.cases ?_ (fun _ => ?_) i
    · let : MeasurableSpace (Option (BbsDate.First G × F × BbsDate.Scalars F u)) := ⊤
      change measureETVDist
          (BbsDate.entry.ids.honestExecution (P.core.withCommitment p)
            (cred.core.withOpening (opening P cred p))) (BbsDate.simulate (P.core.withCommitment p) k.val) ≤ 0
      have hw : BbsDate.Related (P.core.withCommitment p) (cred.core.withOpening (opening P cred p)) :=
        (BbsDate.relatedCheck_iff _ _).mp (honestValid P cred (hIssue k d ha cred hc) p hp 0)
      rw [measureETVDist_congr (BbsDate.honestExecution_eq_simulate _ _ hw k.val k.property)
        EvalDistEq.rfl, measureETVDist_self]
    · let : MeasurableSpace (Option (DateRange.First G n × F × DateRange.Masks F n)) := ⊤
      change measureETVDist
          (DateRange.entry.ids.honestExecution (rangeStmt P p) ⟨cred.bits, opening P cred p⟩)
          (DateRange.simulate (rangeStmt P p)) ≤ 0
      have hw : DateRange.Related (rangeStmt P p) ⟨cred.bits, opening P cred p⟩ :=
        (DateRange.relatedCheck_iff _ _).mp (honestValid P cred (hIssue k d ha cred hc) p hp 1)
      rw [measureETVDist_congr (DateRange.honestExecution_eq_simulate _ _ hw)
        EvalDistEq.rfl, measureETVDist_self]
  · intro i
    exact Fin.cases BbsDate.commitPredictable_entry (fun _ => DateRange.commitPredictable_entry) i
  · intro k req d _
    change (issue k d >>= fun _ => ($ᵗ Nonzero G) >>= pure) =ᵈ ($ᵗ Nonzero G : ProbComp _)
    rw [bind_pure]
    exact EvalDistEq.bind_const _ _
  · intro k req d ha cred hc
    cases req
    exact honestValid P cred (hIssue k d ha cred hc)

end Socket.BbsDate.Profile
