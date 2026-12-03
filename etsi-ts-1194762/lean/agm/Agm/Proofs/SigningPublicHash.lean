-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.SigningCut

/-! # Public signing-hash queries at a secret-prefixed address

The signing and public interfaces share one lazy ideal scalar table. Until an
adaptive client puts the signing secret in the leading scalar of a public
query, its view agrees with an independent public table and the cached signer.
The test for that event uses the issuer's public key and BP2.
-/

namespace Agm.Bbs
open OracleComp OracleSpec ENNReal

variable {F G G2 Out : Type}
abbrev SignHashSpec (F G : Type) := unifSpec + ((List F →ₒ F) + signSpec F G)
abbrev ScalarTable (F : Type) := List F → Option F

def publicSlice [DecidableEq F] (x : F) (table : ScalarTable F) : ScalarTable F :=
  fun a => if a.head? = some x then none else table a

private theorem signingSlice_publicUpdate [DecidableEq F] (x d : F) (table : ScalarTable F)
    (a : List F) (e : F) (safe : a.head? ≠ some x) :
    signingSlice x d (Function.update table a (some e)) = signingSlice x d table := by
  funext m
  have ne : signingFields x d m ≠ a := fun h => safe (by rw [← h]; rfl)
  exact Function.update_of_ne ne _ _

private theorem publicSlice_secretUpdate [DecidableEq F] (x d : F) (table : ScalarTable F)
    (m : List F) (e : F) :
    publicSlice x (Function.update table (signingFields x d m) (some e)) = publicSlice x table := by
  funext a
  by_cases secret : a.head? = some x
  · simp [publicSlice, secret]
  · have ne : a ≠ signingFields x d m := fun h => secret (by rw [h]; rfl)
    simp [publicSlice, secret, Function.update_of_ne ne]

private theorem publicSlice_publicUpdate [DecidableEq F] (x : F) (table : ScalarTable F)
    (a : List F) (e : F) (safe : a.head? ≠ some x) :
    publicSlice x (Function.update table a (some e)) = Function.update (publicSlice x table) a (some e) := by
  funext b
  by_cases eq : b = a
  · subst b
    simp [publicSlice, safe]
  · simp [publicSlice, Function.update_of_ne eq]

variable [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [SampleableType F]
variable (ip : IssuerParams F) (gv : Nat → G) (x : F)

noncomputable def readScalar (a : List F) : StateT (ScalarTable F) ProbComp F := fun table => do
  let e ← match table a with
    | some e => pure e
    | none => $ᵗ F
  pure (e, Function.update table a (some e))

noncomputable def sharedSignHash : QueryImpl (SignHashSpec F G) (StateT (ScalarTable F) ProbComp)
  | .inl n => StateT.lift (liftM (unifSpec.query n))
  | .inr (.inl a) => readScalar a
  | .inr (.inr m) => keyedSignImpl ip gv x m

noncomputable def splitSignHash : QueryImpl (SignHashSpec F G) (StateT (ScalarTable F × ScalarTable F) ProbComp)
  | .inl n => StateT.lift (liftM (unifSpec.query n))
  | .inr (.inl a) => fun st => do
    let (e, pub) ← (readScalar a).run st.1
    pure (e, pub, st.2)
  | .inr (.inr m) => fun st => do
    let (sig, sk) ← (signImpl ip gv x m).run st.2
    pure (sig, st.1, sk)

variable [AddCommGroup G2] [Module F G2] [DecidableEq G2]

def signingKeyGuess (base W : G2) : Nat ⊕ List F ⊕ List F → Option F
  | .inr (.inl (v :: _)) => if v • base = W then some v else none
  | _ => none

omit [AddCommGroup G] [Module F G] [DecidableEq F] [SampleableType F] in
theorem signingKeyGuess_value (base : G2) (hb : base ≠ 0) (t : (SignHashSpec F G).Domain)
    (v : F) (guessed : signingKeyGuess base (x • base) t = some v) : v = x := by
  rcases t with n | (a | m) <;> try contradiction
  cases a with
  | nil => contradiction
  | cons y ys =>
    simp only [signingKeyGuess] at guessed
    split at guessed
    next sm =>
      have yx : y = x := by
        have h : (y - x) • base = 0 := by rw [sub_smul, sm, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hb)
      exact (Option.some.inj guessed).symm.trans yx
    next => contradiction

def signerTables (table : ScalarTable F) := (publicSlice x table, signingSlice x ip.domain table)

private theorem signHash_safe_step (base : G2) (t : (SignHashSpec F G).Domain)
    (table : ScalarTable F) (safe : signingKeyGuess base (x • base) t = none) :
    Prod.map id (signerTables ip x) <$> (sharedSignHash ip gv x t).run table =
      (splitSignHash ip gv x t).run (signerTables ip x table) := by
  rcases t with n | (a | m)
  · simp [sharedSignHash, splitSignHash, StateT.run_lift, liftM]
  · have off : a.head? ≠ some x := by
      intro hx
      cases a with
      | nil => contradiction
      | cons y ys =>
        simp only [List.head?_cons, Option.some.injEq] at hx
        subst y
        simp [signingKeyGuess] at safe
    cases hv : table a <;> simp [sharedSignHash, splitSignHash, readScalar, StateT.run, signerTables,
      publicSlice, off, hv, publicSlice_publicUpdate _ _ _ _ off, signingSlice_publicUpdate _ _ _ _ _ off, Prod.map]
  · cases hv : table (signingFields x ip.domain m) <;>
      have hs : signingSlice x ip.domain table m = _ := hv <;>
      simp [sharedSignHash, splitSignHash, keyedSignImpl, signImpl, StateT.run, signerTables, hv, hs,
        signingSlice_update, publicSlice_secretUpdate, Prod.map]

/-- Every public hash and issuer reply before the first key guess is coupled,
including the exact first returned guess, repeat queries and both final caches. -/
theorem sharedSigningHash_untilKey (base : G2) (p : OracleComp (SignHashSpec F G) Out) (table : ScalarTable F) :
    Prod.map id (signerTables ip x) <$>
        (simulateQ (sharedSignHash ip gv x) (cutAtKey (signingKeyGuess base (x • base)) p)).run table =
      (simulateQ (splitSignHash ip gv x) (cutAtKey (signingKeyGuess base (x • base)) p)).run (signerTables ip x table) := by
  induction p using OracleComp.inductionOn generalizing table with
  | pure _ => simp [cutAtKey_pure]
  | query_bind t next ih =>
    rw [cutAtKey_query]
    cases h : signingKeyGuess base (x • base) t with
    | some v => simp
    | none =>
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
      rw [← signHash_safe_step ip gv x base t table h, bind_map_left]
      exact bind_congr (fun z => ih z.1 z.2)

/-- The extra loss is the probability that the publicly monitored client
actually supplies a candidate for the signing key. It is measured in the
independent-table experiment that provides the ordinary cached signer. -/
theorem sharedSigningHash_loss (base : G2) (p : OracleComp (SignHashSpec F G) Out) (win : Out → Prop)
    (table : ScalarTable F) :
    Pr{let z ← ((simulateQ (sharedSignHash ip gv x) p).run table)}[win z.1] ≤
      Pr{let z ← ((simulateQ (splitSignHash ip gv x) p).run (signerTables ip x table))}[win z.1] +
      Pr{let z ← ((simulateQ (splitSignHash ip gv x) (cutAtKey (signingKeyGuess base (x • base)) p)).run
        (signerTables ip x table))}[z.1.isLeft] := by
  let hit := signingKeyGuess (F := F) base (x • base)
  let stopped := cutAtKey hit p
  let state := signerTables ip x table
  let cut := (simulateQ (splitSignHash ip gv x) stopped).run state
  let survived := fun (z : (F ⊕ Out) × (ScalarTable F × ScalarTable F)) => z.1.elim (fun _ => False) win
  have same := congrArg (fun pc : ProbComp ((F ⊕ Out) × (ScalarTable F × ScalarTable F)) =>
    Pr{let z ← pc}[z.1.elim (fun _ => True) win]) (sharedSigningHash_untilKey ip gv x base p table)
  simp only [prEvent_norm, Prod.map_fst, id] at same
  have bound := (full_le_cut hit (sharedSignHash ip gv x) p table win).trans_eq same
  have cover : Pr{let z ← cut}[z.1.elim (fun _ => True) win] ≤
      Pr{let z ← cut}[survived z] + Pr{let z ← cut}[z.1.isLeft] := by
    refine (prEvent_mono cut _ (fun z => survived z ∨ z.1.isLeft) ?_).trans (prEvent_or_le _ _ _)
    intro z h
    rcases z with ⟨v, st⟩
    cases v with
    | inl a => exact Or.inr rfl
    | inr out => exact Or.inl h
  exact bound.trans (cover.trans (add_le_add (cut_le_full hit (splitSignHash ip gv x) p state win) le_rfl))

end Agm.Bbs
