-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.BbsDateTapeCorrespondence
import Socket.Proofs.Priv.BbsDateProfileAverage

/-! # Averaged joint completeness with the original 48-octet sampler -/

open OracleComp OracleSpec ENNReal

namespace Socket.BbsDate.Profile

variable {F G G₂ : Type} [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
  {u n : ℕ} [DecidableEq G] [SampleableType F] [SampleableType (Nonzero F)]
  [SampleableType (Nonzero G)] [DecidableEq (Address F G G₂ u n)]

omit [SampleableType (Nonzero F)] [SampleableType (Nonzero G)] in
private theorem dateFromTape_uniform_eq (s : DateRange.Statement F G n) (w : DateRange.Witness F n)
    (σ : Cache (Address F G G₂ u n) F) :
    (($ᵗ DateRange.Tape F n) >>= fun t => (simulateQ roImpl (dateFromTape s w t)).run σ) =
      (simulateQ roImpl (DateRange.entry.prove (dateHash (G₂ := G₂) (u := u)) s w)).run σ := by
  rw [show DateRange.entry.prove (dateHash (G₂ := G₂) (u := u)) s w =
      DateRange.entry.fsRun (dateHash (G₂ := G₂) (u := u)) s w 1 by rfl, run_fsRun_succ]
  simp only [dateFromTape, queryChal, simulateQ_bind, StateT.run_bind, simulateQ_spec_query,
    DateRange.entry, bind_map_left, pure_bind, bind_assoc, simulateQ_pure, StateT.run_pure, roImpl]


private theorem holderAt_uniform_eq (P : Parameters F G G₂ u n) (cred : Credential F G u n)
    (p : Nonzero G) (σ : Cache (Address F G G₂ u n) F) :
    (($ᵗ (Fin 4 → AttemptTape F u)) >>= fun bt => ($ᵗ DateRange.Tape F n) >>= fun dt =>
      (simulateQ roImpl (holderAtFromTape P cred p (opening P cred p) bt dt)).run σ) =ᵈ
      (simulateQ roImpl ((honestAt P p).present () cred)).run σ := by
  let s := P.core.withCommitment p
  let w := cred.core.withOpening (opening P cred p)
  let sR := rangeStmt P p
  let wR : DateRange.Witness F n := ⟨cred.bits, opening P cred p⟩
  let B (bt : Fin 4 → AttemptTape F u) :=
    (simulateQ roImpl (coreFromTape (n := n) s w bt)).run σ
  let B' := (simulateQ roImpl (rawProve (bbsHash (n := n)) s w)).run σ
  let D (τ : Cache (Address F G G₂ u n) F) (dt : DateRange.Tape F n) :=
    (simulateQ roImpl (dateFromTape (u := u) sR wR dt)).run τ
  let D' (τ : Cache (Address F G G₂ u n) F) :=
    (simulateQ roImpl (DateRange.entry.prove (dateHash (G₂ := G₂) (u := u)) sR wR)).run τ
  let finish (b : Option (BbsDate.Proof F G u) × Cache (Address F G G₂ u n) F)
      (d : Option (DateRange.Proof F G n) × Cache (Address F G G₂ u n) F) :
      ProbComp (Option (Output F G u n) × Cache (Address F G G₂ u n) F) :=
    pure ((do let b' ← b.1; let d' ← d.1; pure (p, b', d')), d.2)
  have eL : (($ᵗ (Fin 4 → AttemptTape F u)) >>= fun bt => ($ᵗ DateRange.Tape F n) >>= fun dt =>
      (simulateQ roImpl (holderAtFromTape P cred p (opening P cred p) bt dt)).run σ) =
      (($ᵗ (Fin 4 → AttemptTape F u)) >>= fun bt => ($ᵗ DateRange.Tape F n) >>= fun dt =>
        B bt >>= fun b => D b.2 dt >>= finish b) := by
    simp only [holderAtFromTape, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure,
      B, D, s, w, sR, wR, finish]
  have eR : (simulateQ roImpl ((honestAt P p).present () cred)).run σ =
      B' >>= fun b => D' b.2 >>= finish b := by
    simp only [Honest.present, simulateQ_bind, StateT.run_bind, roImpl_liftComp, map_pure, pure_bind,
      bind_assoc, seqDep, simulateQ_pure, StateT.run_pure]
    change (B' >>= fun b => D' b.2 >>= fun d => pure
      ((allSome (β := fun i => Proofs F G u n i) (Fin.cons b.1 (Fin.cons d.1 fun i => i.elim0))).map
        (fun z => (p, z 0, z 1)), d.2)) = _
    refine bind_congr fun b => bind_congr fun d => ?_
    exact congrArg (fun x => pure (x, d.2)) (assemble_pair p b.1 d.1)
  rw [eL, eR]
  have hSwap := EvalDistEq.bind_right ($ᵗ (Fin 4 → AttemptTape F u) : ProbComp _) fun bt =>
    EvalDistEq.bind_bind_swap ($ᵗ DateRange.Tape F n : ProbComp _) (B bt)
      (fun dt b => D b.2 dt >>= finish b)
  refine hSwap.trans ?_
  rw [← bind_assoc]
  refine EvalDistEq.bind (coreFromTape_uniform_eq s w 4 σ) fun b => ?_
  rw [← bind_assoc, dateFromTape_uniform_eq]

/-- Uniform words reserve exactly the same masks and pre-challenge rejections as the online
holder, with the original full-field opening and identity rejection. -/
theorem holderWordRun_uniform_online_eq (P : Parameters F G G₂ u n) (cred : Credential F G u n)
    {r : ℕ} [NeZero r] (codec : Fin r ≃ F) (σ : Cache (Address F G G₂ u n) F) :
    holderWordRun P cred codec ($ᵗ Fin r) σ =ᵈ openingRun P cred σ := by
  classical
  refine (holderWordRun_uniform P cred codec σ).trans ?_
  rw [SampleableType.uniformSample_prod_eq_bind (α := F) (β := (Fin 4 → AttemptTape F u) × DateRange.Tape F n)]
  simp only [bind_assoc, pure_bind, openingRun]
  refine EvalDistEq.bind_right ($ᵗ F : ProbComp F) fun o => ?_
  rw [SampleableType.uniformSample_prod_eq_bind (α := Fin 4 → AttemptTape F u) (β := DateRange.Tape F n)]
  simp only [bind_assoc, pure_bind]
  by_cases h : cred.core.msg P.core.index • P.core.Y₀ + o • P.core.Y₁ ≠ 0
  · have hb : opening P cred ⟨cred.core.msg P.core.index • P.core.Y₀ + o • P.core.Y₁, h⟩ = o := by
      let e := commitmentOpeningEquiv P.core.Y₀ P.core.Y₁ (P.core.cyclic ⟨P.core.Y₁, P.Y₁_nonzero⟩)
        (cred.core.msg P.core.index)
      exact congrArg Subtype.val (e.symm_apply_apply ⟨o, h⟩)
    simpa only [holderFromTape, dite_eq_left h, hb] using holderAt_uniform_eq P cred ⟨_, h⟩ σ
  · simp only [holderFromTape, dite_eq_right h, simulateQ_pure, StateT.run_pure]
    refine (EvalDistEq.bind_right _ fun _ => EvalDistEq.bind_const _ _).trans ?_
    exact EvalDistEq.bind_const _ _

set_option exponentiation.threshold 512 in
/-- Under an initially empty ROM, an unfiltered opening and independent 48-octet inputs,
the joint holder's average failure rate has a field-size term and the full scalar-tape term. -/
theorem holder48octets_fresh_abort_le (P : Parameters F G G₂ u n) (cred : Credential F G u n)
    (hw : ValidCredential P cred) {r : ℕ} [NeZero r] (hr : r ≤ 2 ^ 256) (codec : Fin r ≃ F) :
    Pr{let z ← holderWordRun P cred codec (wordResidue <$> ($ᵗ Fin (2 ^ 384))) (fun _ => none)}[
      z.1 = none] ≤ ((u + 9 : ℕ) : ℝ≥0∞) * (Nat.card F : ℝ≥0∞)⁻¹ +
        scalarBudget u n * (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace (Option (Output F G u n) × Cache (Address F G G₂ u n) F) := ⊤
  refine (prEvent_le_prEvent_add_measureETVDist _ (holderWordRun P cred codec ($ᵗ Fin r) (fun _ => none))
    (fun z : Option (Output F G u n) × Cache (Address F G G₂ u n) F => z.1 = none)
      Measurable.of_discrete).trans ?_
  rw [(holderWordRun_uniform_online_eq P cred codec (fun _ => none)).prEvent_eq (fun z => z.1 = none)]
  exact add_le_add (freshOpeningRun_abort_le P cred hw) (holder48octets_tv P cred hr codec (fun _ => none))

end Socket.BbsDate.Profile
