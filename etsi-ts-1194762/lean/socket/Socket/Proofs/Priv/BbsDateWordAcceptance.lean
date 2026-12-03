-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.BbsDateWordUnlink
import Socket.Proofs.Priv.OracleReadback

/-! # Joint verification of every successful original-sampler BBS/date proof -/
open OracleComp OracleSpec ENNReal Star
namespace Socket.BbsDate.Profile

variable {F G G₂ : Type} [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
  {u n : ℕ} [DecidableEq G] [DecidableEq F] [SampleableType F] [SampleableType (Nonzero F)]
  [SampleableType (Nonzero G)] [DecidableEq (Address F G G₂ u n)]
local notation "H" => Address F G G₂ u n
local notation "Out" => Output F G u n
local notation "Cred" => Credential F G u n

/-- Each verifier reconstructs its challenge input from its own received
proof and the very same public commitment in the presentation. -/
noncomputable def jointVerify (P : Parameters F G G₂ u n) (f : H → F) (out : Out) : Bool :=
  let sb := P.core.withCommitment out.1
  let sd := rangeStmt P out.1
  coreFS.accepts sb out.2.1 (f (bbsHash sb (coreFS.firstMsg sb out.2.1))) &&
    DateRange.compactFS.accepts sd out.2.2 (f (dateHash sd (DateRange.compactFS.firstMsg sd out.2.2)))

omit [DecidableEq G] [SampleableType (Nonzero G)] [DecidableEq H] in
private theorem coreTape_ok (s : Statement F G G₂ u) (w : Witness F G u) (hw : Related s w)
    (f : H → F) (k : ℕ) (ts : Fin k → AttemptTape F u) (π : Proof F G u)
    (h : some π ∈ support (simulateQ (fnImpl f) (coreFromTape s w ts))) :
    coreFS.accepts s π (f (bbsHash s (coreFS.firstMsg s π))) = true := by
  classical
  induction k with
  | zero => simp [coreFromTape] at h
  | succ k ih =>
    simp only [coreFromTape] at h
    cases hp : prepareFromTape s w (ts 0) with
    | none => rw [hp] at h; exact ih (Fin.tail ts) h
    | some value =>
      obtain ⟨a,t⟩ := value
      have ha : a = first s w t := by
        unfold prepareFromTape at hp
        split at hp
        · cases hp; rfl
        · contradiction
      subst a
      rw [hp] at h
      simp only [queryChal, simulateQ_bind, simulateQ_spec_query, fnImpl, pure_bind] at h
      let c := f (bbsHash s (first s w t))
      cases hz : finalize s (first s w t) c (responses w t c) with
      | none =>
        dsimp only [c] at hz
        rw [hz] at h
        exact ih (Fin.tail ts) h
      | some z =>
        dsimp only [c] at hz
        simp only [hz, simulateQ_pure, support_pure, Set.mem_singleton_iff, Option.some.injEq] at h
        obtain ⟨valid,msg⟩ := compact_accepts_response s w hw t c z hz
        rw [h]
        change coreFS.accepts s ((entry (G₂ := G₂)).toProof (first s w t) c z)
          (f (bbsHash s (coreFS.firstMsg s ((entry (G₂ := G₂)).toProof (first s w t) c z)))) = true
        rw [msg]
        exact valid

omit [SampleableType F] [SampleableType (Nonzero F)] [SampleableType (Nonzero G)] [DecidableEq H] in
private theorem dateTape_ok (s : DateRange.Statement F G n) (w : DateRange.Witness F n)
    (hw : DateRange.Related s w) (t : DateRange.Tape F n) (f : H → F) (π : DateRange.Proof F G n)
    (h : some π ∈ support (simulateQ (fnImpl f) (dateFromTape s w t))) :
    DateRange.compactFS.accepts s π (f (dateHash s (DateRange.compactFS.firstMsg s π))) = true := by
  simp only [dateFromTape, queryChal, simulateQ_bind, simulateQ_spec_query, fnImpl, pure_bind,
    simulateQ_pure, support_pure, Set.mem_singleton_iff, Option.some.injEq] at h
  rw [h]
  simp [CompactFS.accepts, DateRange.compactFS, DateRange.weighted_digitCommitments s w hw,
    DateRange.recoverFirst_respond, DateRange.first]

omit [SampleableType (Nonzero G)] [DecidableEq H] in
theorem earlyTape_verify (P : Parameters F G G₂ u n) (cred : Cred) (valid : ValidCredential P cred)
    (t : HolderTape F u n) (f : H → F) (out : Out)
    (h : some out ∈ support (simulateQ (fnImpl f) (earlyFromTape P cred t))) :
    jointVerify P f out = true := by
  classical
  let C := cred.core.msg P.core.index • P.core.Y₀ + t.1 • P.core.Y₁
  by_cases hc : C ≠ 0
  · dsimp only [C] at hc
    have hb := related_withCommitment P.core cred.core valid.1 t.1 hc
    have hd := DateRange.related_commitment P.core.Y₀ P.core.Y₁ P.lo P.bases P.last_nonzero
      (P.core.cyclic ⟨_,P.Y₁_nonzero⟩) (cred.core.msg P.core.index) t.1 hc cred.bits valid.2
    simp only [earlyFromTape, dite_eq_left hc, simulateQ_bind, mem_support_bind_iff] at h
    obtain ⟨b,hb',h⟩ := h
    cases b with
    | none => simp at h
    | some π =>
      simp only [simulateQ_bind, mem_support_bind_iff] at h
      obtain ⟨d,hd',h⟩ := h
      cases d with
      | none => simp at h
      | some τ =>
        simp only [Option.map_some, simulateQ_pure, support_pure, Set.mem_singleton_iff, Option.some.injEq] at h
        rw [h]
        exact Bool.and_eq_true_iff.mpr ⟨coreTape_ok _ _ hb f _ _ π hb',dateTape_ok _ _ hd _ f τ hd'⟩
  · dsimp only [C] at hc
    simp [earlyFromTape, hc] at h

omit [SampleableType (Nonzero G)] in
/-- For every previously used cache and every returned proof, both verifiers
accept with every total oracle that agrees with the holder's final cache. -/
theorem wordHolder_verifies (P : Parameters F G G₂ u n) (cred : Cred) (valid : ValidCredential P cred)
    {r : ℕ} [NeZero r] (codec : Fin r ≃ F) (draw : ProbComp (Fin r))
    (σ τ : Cache H F) (out : Out) (f : H → F) (agree : OracleObservation.Agrees f τ)
    (h : (some out,τ) ∈ support ((simulateQ roImpl (wordHolder true P cred codec draw)).run σ)) :
    jointVerify P f out = true := by
  have hf := (OracleObservation.supported_fixed _ σ τ _ h).2 f agree
  simp only [wordHolder, ite_true, simulateQ_bind, fnImpl_liftComp, mem_support_bind_iff] at hf
  obtain ⟨w,_,hw⟩ := hf
  exact earlyTape_verify P cred valid _ f out hw

/-- The verifier calls the same live oracle again, after seeing the holder's
two compact proofs. It obtains no private opening or signed-date witness. -/
noncomputable def checkOutput (P : Parameters F G G₂ u n) (out : Option Out) :
    HolderComp F G G₂ u n Bool := do
  let some π := out | pure false
  let sb := P.core.withCommitment π.1
  let sd := rangeStmt P π.1
  let cb ← queryChal (bbsHash sb (coreFS.firstMsg sb π.2.1))
  let cd ← queryChal (dateHash sd (DateRange.compactFS.firstMsg sd π.2.2))
  pure (coreFS.accepts sb π.2.1 cb && DateRange.compactFS.accepts sd π.2.2 cd)

omit [SampleableType F] [SampleableType (Nonzero F)] [SampleableType (Nonzero G)] [DecidableEq H] in
private theorem check_fixed (P : Parameters F G G₂ u n) (f : H → F) (out : Option Out) :
    simulateQ (fnImpl f) (checkOutput P out) = pure (out.elim false (jointVerify P f)) := by
  cases out <;> simp [checkOutput,queryChal,fnImpl,jointVerify]

/-- Retain both the actual proof and the result of the verifier. -/
noncomputable def checkedWords (P : Parameters F G G₂ u n) (cred : Cred) {r : ℕ} [NeZero r]
    (codec : Fin r ≃ F) (draw : ProbComp (Fin r)) : HolderComp F G G₂ u n (Option Out × Bool) := do
  let out ← wordHolder true P cred codec draw
  let verdict ← checkOutput P out
  pure (out,verdict)

omit [SampleableType (Nonzero G)] in
theorem checkedWords_valid (P : Parameters F G G₂ u n) (cred : Cred) (valid : ValidCredential P cred)
    {r : ℕ} [NeZero r] (codec : Fin r ≃ F) (draw : ProbComp (Fin r)) (σ τ : Cache H F)
    (out : Option Out) (b : Bool) (h : ((out,b),τ) ∈ support ((simulateQ roImpl (checkedWords P cred codec draw)).run σ)) :
    b = out.isSome := by
  let f (k : H) := (τ k).getD 0
  have ha : OracleObservation.Agrees f τ := fun k v hv => by simp [f,hv]
  have hw := (OracleObservation.supported_fixed _ σ τ _ h).2 f ha
  simp only [checkedWords, simulateQ_bind, check_fixed, pure_bind, simulateQ_pure, mem_support_bind_iff,
    support_pure, Set.mem_singleton_iff,Prod.mk.injEq] at hw
  obtain ⟨o,ho,rfl,rfl⟩ := hw
  cases out with
  | none => rfl
  | some π =>
    simp only [wordHolder, ite_true, simulateQ_bind, fnImpl_liftComp, mem_support_bind_iff] at ho
    obtain ⟨w,_,ht⟩ := ho
    exact earlyTape_verify P cred valid _ f π ht

set_option exponentiation.threshold 512 in
/-- Probability that the honest presentation and the subsequent two-entry
verifier together return failure, starting from an empty shared ROM. -/
theorem wordHolder_verifier_failure_le (P : Parameters F G G₂ u n) (cred : Cred) (valid : ValidCredential P cred)
    {r : ℕ} [NeZero r] (hr : r ≤ 2 ^ 256) (codec : Fin r ≃ F) :
    Pr{let z ← ((simulateQ roImpl (checkedWords P cred codec (wordResidue <$> ($ᵗ Fin (2 ^ 384))))).run
      (fun _ => none))}[z.1.2 = false] ≤ ((u + 9 : ℕ) : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹ +
        scalarBudget u n * (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  let draw : ProbComp (Fin r) := wordResidue <$> ($ᵗ Fin (2 ^ 384))
  let run := (simulateQ roImpl (checkedWords P cred codec draw)).run (fun _ => none)
  change Pr{let z ← run}[z.1.2 = false] ≤ _
  rw [prEvent_congr_of_support run (fun z => z.1.2 = false) (fun z => z.1.1 = none) (by
    rintro ⟨⟨o,b⟩,τ⟩ hz
    rw [checkedWords_valid P cred valid codec draw (fun _ => none) τ o b hz]
    cases o <;> simp)]
  let holder := (simulateQ roImpl (wordHolder true P cred codec draw)).run (fun _ => none)
  have he : ((Prod.fst ∘ Prod.fst) <$> run) =ᵈ (Prod.fst <$> holder) := by
    simp only [run, holder, checkedWords, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
      map_bind, map_pure,Function.comp_apply]
    rw [map_eq_bind_pure_comp]
    exact EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_const _ _
  have hop := he.prEvent_eq (· = none)
  simp only [prEvent_map,Function.comp_apply] at hop
  exact hop.le.trans (early48octets_fresh_abort_le P cred valid hr codec)

end Socket.BbsDate.Profile
