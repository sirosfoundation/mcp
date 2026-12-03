-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.BbsDateAverage
import Socket.Proofs.Priv.ScalarSampling

/-!
# A bounded scalar tape for the joint holder

Reserve one scalar for the shared commitment, a full tape for each of the four possible BBS
attempts, and all date-range masks. A retired attempt's unused entries are ignored. The same
evaluator accepts ideal uniform scalars or 48-octet reductions, and retains the oracle cache
along with the optional output.
-/

open OracleComp OracleSpec ENNReal

namespace Socket.BbsDate.Profile

variable {F G G₂ : Type} [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
  {u n : ℕ}

abbrev AttemptTape (F : Type) (u : ℕ) := (F × F) × Scalars F u
abbrev HolderTape (F : Type) (u n : ℕ) := F × (Fin 4 → AttemptTape F u) × DateRange.Tape F n

/-- Each attempt has two checked randomizers and one mask for every response coordinate. -/
abbrev AttemptIndex (u : ℕ) := Unit ⊕ Unit ⊕ ResponseIndex u
/-- Each digit has the three response masks. -/
abbrev MaskIndex := Unit ⊕ Unit ⊕ Unit
/-- Opening, four complete BBS tapes, and the date tape. -/
abbrev HolderIndex (u n : ℕ) :=
  Unit ⊕ (Fin 4 × AttemptIndex u) ⊕ Fin n ⊕ (Fin (n + 1) × MaskIndex)

/-- The maximum count includes the commitment and every possible BBS retry. Here the number
of hidden messages is u+1 and the number of date digits is n+1. -/
def scalarBudget (u n : ℕ) : ℕ := 1 + 4 * (u + 7) + (4 * n + 3)

theorem holderIndex_card : Fintype.card (HolderIndex u n) = scalarBudget u n := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit,
    scalarBudget]
  omega

/-- Each mask and randomizer occupies exactly one coordinate in the packed tape. -/
def holderTapeEquiv : HolderTape F u n ≃ (HolderIndex u n → F) where
  toFun t
    | .inl _ => t.1
    | .inr (.inl (i, .inl _)) => (t.2.1 i).1.1
    | .inr (.inl (i, .inr (.inl _))) => (t.2.1 i).1.2
    | .inr (.inl (i, .inr (.inr j))) => responseTuple (t.2.1 i).2 j
    | .inr (.inr (.inl i)) => t.2.2.1 i
    | .inr (.inr (.inr (i, .inl _))) => (t.2.2.2 i).1
    | .inr (.inr (.inr (i, .inr (.inl _)))) => (t.2.2.2 i).2.1
    | .inr (.inr (.inr (i, .inr (.inr _)))) => (t.2.2.2 i).2.2
  invFun v :=
    (v (.inl ()), fun i =>
      ((v (.inr (.inl (i, .inl ()))), v (.inr (.inl (i, .inr (.inl ()))))),
        responseTuple.symm (fun j => v (.inr (.inl (i, .inr (.inr j)))))),
      ((fun i => v (.inr (.inr (.inl i)))), fun i =>
        (v (.inr (.inr (.inr (i, .inl ())))), v (.inr (.inr (.inr (i, .inr (.inl ()))))),
          v (.inr (.inr (.inr (i, .inr (.inr ()))))))))
  left_inv t := by simp
  right_inv v := by
    funext j
    rcases j with ⟨⟩ | ⟨i, ⟨⟩ | ⟨⟩ | j⟩ | i | ⟨i, ⟨⟩ | ⟨⟩ | ⟨⟩⟩ <;> simp

private noncomputable def holderIndexFin : HolderIndex u n ≃ Fin (scalarBudget u n) :=
  Fintype.equivFinOfCardEq holderIndex_card

/-- Interpret a full scalar list by the fixed coordinate map. The experiment always draws
exactly the list length in the type of the indexing equivalence. -/
noncomputable def decodeHolderTape {r : ℕ} [NeZero r] (codec : Fin r ≃ F)
    (l : List (Fin r)) : HolderTape F u n :=
  holderTapeEquiv.symm (fun i => codec (l.getD (holderIndexFin i).val 0))

abbrev HolderComp (F G G₂ : Type) [Field F] [AddCommGroup G] [Module F G]
    [AddCommGroup G₂] [Module F G₂] (u n : ℕ) :=
  OracleComp (unifSpec + (Address F G G₂ u n →ₒ F))

def queryChal (a : Address F G G₂ u n) : HolderComp F G G₂ u n F :=
  liftM ((unifSpec + (Address F G G₂ u n →ₒ F)).query (.inr a))

open Classical in
/-- Prepare one attempt from its reserved raw scalar tape. -/
noncomputable def prepareFromTape (s : Statement F G G₂ u) (w : Witness F G u) (a : AttemptTape F u) :
    Option (First G × BbsDate.Tape F u) :=
  if hr : Ready a.1 then
    let t : BbsDate.Tape F u := (readyEquiv ⟨a.1, hr⟩, a.2)
    some (BbsDate.first s w t, t)
  else none

/-- The four-attempt core driven by reserved raw scalar tapes. A pre-challenge rejection uses
no hash query; a response rejection retries with the next tape. -/
noncomputable def coreFromTape (s : Statement F G G₂ u) (w : Witness F G u) :
    {k : ℕ} → (Fin k → AttemptTape F u) → HolderComp F G G₂ u n (Option (BbsDate.Proof F G u))
  | 0, _ => pure none
  | _k + 1, ts => do
    match prepareFromTape s w (ts 0) with
    | none => coreFromTape s w (Fin.tail ts)
    | some (a, t) =>
      let c ← queryChal (bbsHash s a)
      match finalize s a c (responses w t c) with
      | some z => pure (some (a.Abar, a.Bbar, a.D, z, c))
      | none => coreFromTape s w (Fin.tail ts)

/-- The nonaborting date entry on its reserved tape. -/
def dateFromTape (s : DateRange.Statement F G n) (w : DateRange.Witness F n)
    (t : DateRange.Tape F n) : HolderComp F G G₂ u n (Option (DateRange.Proof F G n)) := do
  let a := DateRange.first s w t
  let c ← queryChal (dateHash s a)
  pure (some (c, a.D, DateRange.respond s w t c))

/-- Run both proof entries with one opening and combine their outputs. -/
noncomputable def holderAtFromTape (P : Parameters F G G₂ u n) (cred : Credential F G u n)
    (p : Nonzero G) (o : F) (bt : Fin 4 → AttemptTape F u) (dt : DateRange.Tape F n) :
    HolderComp F G G₂ u n (Option (Output F G u n)) := do
  let b ← coreFromTape (P.core.withCommitment p) (cred.core.withOpening o) bt
  let d ← dateFromTape (rangeStmt P p) ⟨cred.bits, o⟩ dt
  pure (do let b ← b; let d ← d; pure (p, b, d))

open Classical in
/-- Execute the joint holder on a reserved tape. The original unfiltered commitment scalar
is shared by both witnesses and identity commitment generation aborts before either proof. -/
noncomputable def holderFromTape (P : Parameters F G G₂ u n) (cred : Credential F G u n)
    (t : HolderTape F u n) : HolderComp F G G₂ u n (Option (Output F G u n)) := do
  let C := cred.core.msg P.core.index • P.core.Y₀ + t.1 • P.core.Y₁
  if hC : C ≠ 0 then holderAtFromTape P cred ⟨C, hC⟩ t.1 t.2.1 t.2.2
  else pure none

private def vectorFnEquiv (A : Type) (n : ℕ) : List.Vector A n ≃ (Fin n → A) where
  toFun := List.Vector.get
  invFun := List.Vector.ofFn
  left_inv := List.Vector.ofFn_get
  right_inv := fun f => funext (List.Vector.get_ofFn f)

private theorem uniformVector_toList {A : Type} [SampleableType A] (n : ℕ) :
    (List.Vector.toList <$> ($ᵗ List.Vector A n)) =ᵈ OracleComp.replicate n ($ᵗ A) := by
  induction n with
  | zero =>
    simp only [OracleComp.replicate_zero]
    have h : (fun _ : List.Vector A 0 => ([] : List A)) = List.Vector.toList := by
      funext v
      exact (List.eq_nil_of_length_eq_zero (List.Vector.toList_length v)).symm
    rw [← h, map_eq_bind_pure_comp]
    exact EvalDistEq.bind_const _ _
  | succ n ih =>
    refine (EvalDistEq.map (SampleableType.evalDistEq_uniformSample_vector_succ (α := A) n)
      List.Vector.toList).trans ?_
    rw [OracleComp.replicate_succ_bind]
    simp only [map_bind, map_pure, List.Vector.toList_cons]
    refine EvalDistEq.bind_right ($ᵗ A : ProbComp A) fun a => ?_
    simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
      using EvalDistEq.map ih (List.cons a)

private noncomputable def vectorHolderEquiv {r : ℕ} (codec : Fin r ≃ F) :
    List.Vector (Fin r) (scalarBudget u n) ≃ HolderTape F u n :=
  let reindex := (Equiv.piCongrLeft (fun _ => Fin r) (holderIndexFin (u := u) (n := n))).symm
  let decorate : (HolderIndex u n → Fin r) ≃ (HolderIndex u n → F) := Equiv.piCongrRight (fun _ => codec)
  ((vectorFnEquiv _ _).trans reindex).trans (decorate.trans holderTapeEquiv.symm)

omit [Field F] in
/-- The uniform word-list law decodes into the componentwise uniform holder tape, using
every coordinate once. -/
theorem decodeHolderTape_uniform {r : ℕ} [NeZero r] [SampleableType F] (codec : Fin r ≃ F) :
    ((decodeHolderTape (u := u) (n := n) codec) <$>
      OracleComp.replicate (scalarBudget u n) ($ᵗ Fin r)) =ᵈ ($ᵗ HolderTape F u n) := by
  refine (EvalDistEq.map (uniformVector_toList (A := Fin r) (scalarBudget u n)).symm _).trans ?_
  rw [← comp_map]
  have h : decodeHolderTape (u := u) (n := n) codec ∘ List.Vector.toList = vectorHolderEquiv codec := by
    funext v
    change holderTapeEquiv.symm (fun i => codec (v.toList.getD (holderIndexFin i).val 0)) =
      holderTapeEquiv.symm (fun i => codec (v.get (holderIndexFin i)))
    apply congrArg holderTapeEquiv.symm
    funext i
    have hi : (holderIndexFin i).val < v.toList.length := by simp
    rw [List.Vector.get_eq_get_toList, ← List.getElem_eq_getD (h := hi) 0]
    rfl
  rw [h]
  exact SampleableType.map_uniformSample_evalDistEq_of_bijective (vectorHolderEquiv codec).bijective

variable [DecidableEq (Address F G G₂ u n)] [SampleableType F]

/-- Joint holder experiment with a selected source of scalar words. -/
noncomputable def holderWordRun (P : Parameters F G G₂ u n) (cred : Credential F G u n)
    {r : ℕ} [NeZero r] (codec : Fin r ≃ F) (draw : ProbComp (Fin r))
    (σ : Cache (Address F G G₂ u n) F) : ProbComp (Option (Output F G u n) × Cache (Address F G G₂ u n) F) :=
  OracleComp.replicate (scalarBudget u n) draw >>= fun l =>
    (simulateQ roImpl (holderFromTape P cred (decodeHolderTape codec l))).run σ

/-- Independent uniform scalar inputs give the ordinary uniform holder-tape law. -/
theorem holderWordRun_uniform (P : Parameters F G G₂ u n) (cred : Credential F G u n)
    {r : ℕ} [NeZero r] (codec : Fin r ≃ F) (σ : Cache (Address F G G₂ u n) F) :
    holderWordRun P cred codec ($ᵗ Fin r) σ =ᵈ
      (($ᵗ HolderTape F u n) >>= fun t => (simulateQ roImpl (holderFromTape P cred t)).run σ) := by
  simpa only [holderWordRun, bind_map_left, Function.comp_def] using
    EvalDistEq.bind_left (decodeHolderTape_uniform (u := u) (n := n) codec)
      (fun t => (simulateQ roImpl (holderFromTape P cred t)).run σ)

set_option exponentiation.threshold 512 in
/-- Replacing every original 48-octet scalar draw by an independent uniform scalar changes the
full joint holder's proof and cache law by at most the tape count times 2⁻¹²⁸. -/
theorem holder48octets_tv (P : Parameters F G G₂ u n) (cred : Credential F G u n)
    {r : ℕ} [NeZero r] (hr : r ≤ 2 ^ 256) (codec : Fin r ≃ F)
    (σ : Cache (Address F G G₂ u n) F) :
    letI : MeasurableSpace (Option (Output F G u n) × Cache (Address F G G₂ u n) F) := ⊤
    measureETVDist
      (holderWordRun P cred codec (wordResidue <$> ($ᵗ Fin (2 ^ 384))) σ)
      (holderWordRun P cred codec ($ᵗ Fin r) σ) ≤
      scalarBudget u n * (2 ^ 128 : ℝ≥0∞)⁻¹ :=
  wordResidue_48octetTape_tv r hr (scalarBudget u n)
    (fun l => (simulateQ roImpl (holderFromTape P cred (decodeHolderTape codec l))).run σ)

end Socket.BbsDate.Profile
