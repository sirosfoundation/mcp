-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.CachedSignerRefusals

/-! # Projecting refused private signing cells after hash separation -/
namespace Agm.Bbs

open OracleComp OracleSpec ENNReal

set_option maxHeartbeats 1500000
set_option maxRecDepth 3500

variable {F G Out : Type} [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G] [SampleableType F]
variable (ip : IssuerParams F) (gv : Nat → G) (x : F) (L : Nat)

/-- After the public hash has been separated, the issuer can keep only the
private cells of messages which can yield a signature. Zero signing scalars
are still handled by a separate refusal after the draw. -/
def signEligible (m : List F) : Bool := decide (x ≠ 0 ∧ m.length = L ∧ issuerB ip gv m ≠ 0)

/-- Project out only private addresses that can never yield a signature. -/
def eligibleCells (st : ScalarTable F) : ScalarTable F :=
  fun m => if signEligible ip gv x L m then st m else none

/-- The guarded signer on the original private cache. The numerator is tested
after reading the scalar, so an identity numerator can leave a cached draw. -/
noncomputable def lateCheckedSigner : QueryImpl (signSpec F G) (StateT (ScalarTable F) ProbComp) :=
  fun m => if x = 0 ∨ m.length ≠ L then pure none else checkedSignature <$> signImpl ip gv x m

/-- On the projected cache, the publicly decidable checks can precede the draw. -/
noncomputable def earlyCheckedSigner : QueryImpl (signSpec F G) (StateT (ScalarTable F) ProbComp) :=
  fun m => if signEligible ip gv x L m then refuseZeroSigner ip gv x m else pure none

omit [SampleableType F] in
private theorem eligibleCells_update (st : ScalarTable F) (m : List F) (e : F) :
    eligibleCells ip gv x L (Function.update st m (some e)) =
      if signEligible ip gv x L m then Function.update (eligibleCells ip gv x L st) m (some e)
      else eligibleCells ip gv x L st := by
  funext v
  by_cases hm : v = m
  · subst v
    cases hv : signEligible ip gv x L m <;> simp [eligibleCells, hv]
  · cases hv : signEligible ip gv x L m <;> simp [eligibleCells, Function.update_of_ne hm]

omit [SampleableType F] in
private theorem checkedSignature_noIdentity (m : List F) (e : F) (hB : issuerB ip gv m ≠ 0) :
    checkedSignature (if x + e = 0 then none else some ((x + e)⁻¹ • issuerB ip gv m, e)) =
      dropZero (if x + e = 0 then none else some ((x + e)⁻¹ • issuerB ip gv m, e)) := by
  by_cases he : x + e = 0
  · simp [he, checkedSignature, dropZero]
  · simp [he, checkedSignature, dropZero, inv_ne_zero he, hB]

private theorem eligibleStep (m : List F) (st : ScalarTable F) :
    Prod.map id (eligibleCells ip gv x L) <$> (lateCheckedSigner ip gv x L m).run st =ᵈ
      (earlyCheckedSigner ip gv x L m).run (eligibleCells ip gv x L st) := by
  by_cases h : x = 0 ∨ m.length ≠ L
  · have no : signEligible ip gv x L m = false := by
      rcases h with hx | hl
      · simp [signEligible, hx]
      · simp [signEligible, hl]
    simp [lateCheckedSigner, earlyCheckedSigner, h, no, Prod.map]
  · have hx : x ≠ 0 := fun hx => h (Or.inl hx)
    have hl : m.length = L := not_ne_iff.mp (fun hl => h (Or.inr hl))
    simp only [lateCheckedSigner, h, ite_false, StateT.run_map, Functor.map_map, Prod.map, id]
    by_cases hB : issuerB ip gv m = 0
    · have no : signEligible ip gv x L m = false := by simp [signEligible, hB]
      have eq : (fun a => (checkedSignature a.1, eligibleCells ip gv x L a.2)) <$>
          (signImpl ip gv x m).run st =ᵈ (pure (none, eligibleCells ip gv x L st) : ProbComp (Option (G × F) × ScalarTable F)) := by
        rw [signImpl_run]
        have checked (e : F) : checkedSignature (if x + e = 0 then none else some ((x + e)⁻¹ • issuerB ip gv m, e)) = none := by
          by_cases he : x + e = 0 <;> simp [he, hB, checkedSignature]
        cases hc : st m with
        | none =>
          simp only [map_bind, map_pure, checked, eligibleCells_update, no, Bool.false_eq_true, ite_false]
          exact OracleComp.EvalDistEq.bind_const _ _
        | some e => simp only [map_pure, checked, eligibleCells_update, no, Bool.false_eq_true, ite_false]
                    exact EvalDistEq.rfl
      exact eq.trans (by simp [earlyCheckedSigner, no])
    · have yes : signEligible ip gv x L m = true := by simp [signEligible, hx, hl, hB]
      have hv : eligibleCells ip gv x L st m = st m := by simp [eligibleCells, yes]
      simp only [earlyCheckedSigner, yes, ite_true, refuseZeroSigner, StateT.run_map]
      rw [signImpl_run, signImpl_run, hv]
      cases hs : st m <;> simp only [map_bind, map_pure, eligibleCells_update, yes, ite_true,
        checkedSignature_noIdentity ip gv x m _ hB] <;> exact EvalDistEq.rfl

/-- Public hash cells are preserved exactly. Private cells are projected only
after moving to separate signing and public hash tables. -/
noncomputable def lateCheckedSplit :
    QueryImpl (SignHashSpec F G) (StateT (ScalarTable F × ScalarTable F) ProbComp)
  | .inl n => StateT.lift (liftM (unifSpec.query n))
  | .inr (.inl a) => fun st => do
      let (e, pub) ← (readScalar a).run st.1
      pure (e, pub, st.2)
  | .inr (.inr m) => fun st => do
      let (sig, sk) ← (lateCheckedSigner ip gv x L m).run st.2
      pure (sig, st.1, sk)

noncomputable def earlyCheckedSplit :
    QueryImpl (SignHashSpec F G) (StateT (ScalarTable F × ScalarTable F) ProbComp)
  | .inl n => StateT.lift (liftM (unifSpec.query n))
  | .inr (.inl a) => fun st => do
      let (e, pub) ← (readScalar a).run st.1
      pure (e, pub, st.2)
  | .inr (.inr m) => fun st => do
      let (sig, sk) ← (earlyCheckedSigner ip gv x L m).run st.2
      pure (sig, st.1, sk)

private def eligibleBoth (st : ScalarTable F × ScalarTable F) := (st.1, eligibleCells ip gv x L st.2)

private theorem eligibleSplitStep (u : (SignHashSpec F G).Domain) (st : ScalarTable F × ScalarTable F) :
    Prod.map id (eligibleBoth ip gv x L) <$> (lateCheckedSplit ip gv x L u).run st =ᵈ
      (earlyCheckedSplit ip gv x L u).run (eligibleBoth ip gv x L st) := by
  rcases u with n | (a | m)
  · simp only [lateCheckedSplit, earlyCheckedSplit, StateT.run_lift, bind_pure_comp, Functor.map_map]
    exact EvalDistEq.rfl
  · change (Prod.map id (eligibleBoth ip gv x L) <$> ((readScalar a).run st.1 >>= fun z =>
        pure (z.1, z.2, st.2))) =ᵈ ((readScalar a).run st.1 >>= fun z => pure (z.1, z.2, (eligibleBoth ip gv x L st).2))
    simp only [map_bind, map_pure]
    exact EvalDistEq.rfl
  · have he := (eligibleStep ip gv x L m st.2).map (fun z => (z.1, st.1, z.2))
    change (Prod.map id (eligibleBoth ip gv x L) <$> ((lateCheckedSigner ip gv x L m).run st.2 >>= fun z =>
      pure (z.1, st.1, z.2))) =ᵈ ((earlyCheckedSigner ip gv x L m).run (eligibleBoth ip gv x L st).2 >>= fun z =>
      pure (z.1, (eligibleBoth ip gv x L st).1, z.2))
    simp only [Functor.map_map, bind_pure_comp, eligibleBoth, Prod.map, id] at he ⊢
    exact he

/-- A late identity refusal may change a private cell of the original run.
No continuation can observe it in the separated experiment, even across any
number of adaptive public hash queries and later signing attempts. -/
theorem checkedSplit_eligible (p : OracleComp (SignHashSpec F G) Out) (st : ScalarTable F × ScalarTable F) :
    Prod.map id (eligibleBoth ip gv x L) <$> (simulateQ (lateCheckedSplit ip gv x L) p).run st =ᵈ
      (simulateQ (earlyCheckedSplit ip gv x L) p).run (eligibleBoth ip gv x L st) := by
  induction p using OracleComp.inductionOn generalizing st with
  | pure _ => simp
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    refine (EvalDistEq.bind_right ((lateCheckedSplit ip gv x L t).run st)
      fun (z : (SignHashSpec F G).Range t × (ScalarTable F × ScalarTable F)) => ih z.1 z.2).trans ?_
    let cont := fun z : (SignHashSpec F G).Range t × (ScalarTable F × ScalarTable F) =>
      (simulateQ (earlyCheckedSplit ip gv x L) (next z.1)).run z.2
    change ((lateCheckedSplit ip gv x L t).run st >>= fun z => cont (Prod.map id (eligibleBoth ip gv x L) z)) =ᵈ _
    rw [← bind_map_left]
    exact EvalDistEq.bind (eligibleSplitStep ip gv x L t st) (fun _ => EvalDistEq.rfl)

section PublicKey

variable {G2 : Type} [AddCommGroup G2] [Module F G2] [DecidableEq G2]

private theorem checked_split_step (base : G2) (hb : base ≠ 0) (t : (SignHashSpec F G).Domain) :
    simulateQ (splitSignHash ip gv x) (checkedSignInterface L (x • base) t) = lateCheckedSplit ip gv x L t := by
  rcases t with n | (a | m)
  · simp [checkedSignInterface, splitSignHash, lateCheckedSplit]
  · simp [checkedSignInterface, splitSignHash, lateCheckedSplit]
  · apply StateT.ext
    intro st
    by_cases valid : x = 0 ∨ m.length ≠ L
    · simp [checkedSignInterface, lateCheckedSplit, lateCheckedSigner, StateT.run, hb, valid]
      rfl
    · simp only [checkedSignInterface, smul_eq_zero, hb, or_false, valid, ite_false, simulateQ_map,
        simulateQ_spec_query, splitSignHash, StateT.run_map, lateCheckedSplit, lateCheckedSigner]
      simp only [StateT.run, map_bind, map_pure, bind_map_left]

/-- The guarded client in the independent public-hash experiment runs the
same late scalar guard at each step. This only uses a nonidentity BP2. -/
theorem checkedSign_split (base : G2) (hb : base ≠ 0) (p : OracleComp (SignHashSpec F G) Out) :
    simulateQ (splitSignHash ip gv x) (simulateQ (checkedSignInterface L (x • base)) p) =
      simulateQ (lateCheckedSplit ip gv x L) p := by
  induction p using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, checked_split_step ip gv x L base hb]
    exact bind_congr ih

/-- The original shared-hash CoreSign experiment and the projected signer
remain separate games. The only loss here is the probability of key recovery
for the actual public signing-hash client, before the zero-scalar hop. -/
theorem coreSignTypedTrial_early (n0 nh : Nat) (g : G) (base : G2) (hb : base ≠ 0)
    (client : G → (Fin (n0 + nh) → G) → G2 → OracleComp (SignHashSpec F G) Out) (win : Out → Prop) :
    let earlyTrial := (do
      let y ← $ᵗ (Fin (n0 + nh) → F)
      let x ← $ᵗ F
      let points := fun i => y i • g
      let gen := genVal g fun i : Fin n0 => points (Fin.castAdd nh i)
      (simulateQ (earlyCheckedSplit ip gen x L) (client g points (x • base))).run' (fun _ => none, fun _ => none))
    let filtered := fun g points W => simulateQ (checkedSignInterface L W) (client g points W)
    Pr{let o ← coreSignTypedTrial ip L n0 nh g base client}[win o] ≤
      Pr{let o ← earlyTrial}[win o] +
      Pr{let b ← keyRecExperiment ip n0 nh g base (signingHashKeyRecovery base filtered)}[b = true] := by
  intro earlyTrial filtered
  refine (coreSignTypedTrial_keyRecovery ip L n0 nh g base hb client win).trans ?_
  have law : publicHashSigningTrial ip false n0 nh g base filtered =ᵈ earlyTrial := by
    unfold publicHashSigningTrial earlyTrial filtered
    simp only [Bool.false_eq_true, ite_false, StateT.run'_eq, checkedSign_split ip _ _ L base hb]
    apply EvalDistEq.bind_right
    intro y
    apply EvalDistEq.bind_right
    intro secret
    have he := (checkedSplit_eligible ip (genVal g fun i : Fin n0 => y (Fin.castAdd nh i) • g) secret L
      (client g (fun i => y i • g) (secret • base)) (fun _ => none, fun _ => none)).map Prod.fst
    have hz : eligibleBoth ip (genVal g fun i : Fin n0 => y (Fin.castAdd nh i) • g) secret L
        (fun _ => none, fun _ => none) = (fun _ => none, fun _ => none) := by
      apply Prod.ext
      · rfl
      · funext msg
        change (if signEligible ip (genVal g fun i : Fin n0 => y (Fin.castAdd nh i) • g) secret L msg then none else none) = none
        split <;> rfl
    simpa only [Functor.map_map, Prod.map_fst, id, hz] using he
  exact add_le_add (law.prEvent_eq win).le le_rfl

end PublicKey

end Agm.Bbs
