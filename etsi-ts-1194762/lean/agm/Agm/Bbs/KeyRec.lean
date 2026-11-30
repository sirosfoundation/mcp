-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Bbs.Env
import Mathlib.Algebra.Polynomial.Roots

/-!
# B0.14 Lemma L5, second reduction: issued-signature relations and `x = −e` → issuer-key recovery

**Annex assumption a), key half** (`keyRecExperiment`): no efficient adversary with chosen-message
issuance recovers the issuer key `x` from `W = x·BP2` (A.9.3 a): "the secret key cannot be
recovered"). The adversary gets a G1 generator `g`, `n0 + nh` uniform multiples of `g` (the first
`n0` are the generators), `W` and the signing oracle `signSpec`, which the experiment answers
honestly (`signImpl`, built from the generators).

The reduction `annexKeyRecReduction` runs the annex game once (`algRunSt`) inside the experiment:
issuance goes to the signing oracle, hash-to-curve answers are the further `nh` multiples, read
by slot as in `honestEnv` (`signEnv`), and it records the position and `e` of each issued
`A_j`. Its candidates for `x`:
- `−e` from the BBS witness (Lemma L3's alternative (ii));
- the roots of `keyPoly`: for a relation `v` whose translation vanishes, the `P1`-coordinate of
  the translation is `v_{P1} + Σ_j v_{A_j}·(x + e_j)⁻¹ = 0`, and `keyPoly` is it times
  `Π_j (X + e_j)`, a nonzero polynomial when the `e_j` are distinct.
It returns a candidate `c` with `c·BP2 = W`.

**(R2)** `annexKeyRecStatement`: in the annex game with a uniform key, the probability of a
relation whose translation vanishes, or of `x = −e`, is at most the success of the **named
reduction** `annexKeyRecReduction` plus `q_s²/N` (the `e_j` are not distinct).

Definitions only; no proofs.
-/

namespace Agm.Bbs

open OracleComp OracleSpec ENNReal Polynomial Star

variable {F G Lbl : Type} [Field F] [AddCommGroup G] [Module F G]
variable [DecidableEq F] [DecidableEq Lbl] [SampleableType F]

/-- The signing oracle: a scalar message vector → `(A, e)`, or `none` (CoreSign's INVALID). -/
abbrev signSpec (F G : Type) := (List F →ₒ Option (G × F))

/-- The honest signer of the experiment: generators `gv`, key `x`, `e` uniform per vector. -/
noncomputable def signImpl (ip : IssuerParams F) (gv : ℕ → G) (x : F) :
    QueryImpl (signSpec F G) (StateT (List F → Option F) ProbComp) := fun msgs cache => do
  let e ← match cache msgs with
    | some e => pure e
    | none => $ᵗ F
  pure (if x + e = 0 then none else some ((x + e)⁻¹ • issuerB ip gv msgs, e),
    Function.update cache msgs (some e))

/-- **Annex assumption a), key half: the issuer-key recovery experiment.** The adversary gets the
G1 base point `g`, `n0 + nh` uniform multiples of `g` (the first `n0` are the generators, at
positions `1, …, n0` after `g`; the signing oracle is built from them), `W = x·BP2` and the
signing oracle. The further `nh` multiples are independent of `x` and of the signing oracle, so an
adversary given only the `n0` generators can sample its own `y′·g` and run this one unchanged: the
two experiments are equivalent, with no loss (revision 3). -/
noncomputable def keyRecExperiment {G2 : Type} [AddCommGroup G2] [Module F G2]
    (ip : IssuerParams F) (n0 nh : ℕ) (g : G) (bp2 : G2)
    (adv : G → (Fin (n0 + nh) → G) → G2 → OracleComp (unifSpec + signSpec F G) F) :
    ProbComp Bool := do
  let y ← $ᵗ (Fin (n0 + nh) → F)
  let x ← $ᵗ F
  let x' ← (simulateQ (QueryImpl.ofLift unifSpec (StateT (List F → Option F) ProbComp) +
      signImpl ip (genVal g fun i : Fin n0 => y (Fin.castAdd nh i) • g) x)
      (adv g (fun i => y i • g) (x • bp2))).run' fun _ => none
  pure (decide (x' = x))

/-- The reduction's environment state: `e` per issued vector, label positions, issued
`(position, e)`, elements added so far, the next challenge slot. -/
structure RState (F Lbl : Type) where
  eCache : List F → Option F
  h2c : Lbl → Option ℕ
  issued : List (ℕ × F)
  count : ℕ
  slot : ℕ

/-- The reduction's environment: issuance through the signing oracle, hash-to-curve answers read
by slot from the challenge elements `t` (the `n0` generators, then the further `nh` multiples),
exactly as in `honestEnv`, the generators' labels registered as in `honestEnv`; `g` and the `n0`
generators precede the added elements. -/
noncomputable def signEnv (n0 nh : ℕ) (genLbl : List Lbl) (t : Fin (n0 + nh) → G) :
    Env (unifSpec + signSpec F G) G (EReq F Lbl) ERep where
  σ := RState F Lbl
  init := pure ⟨fun _ => none, genPos genLbl n0, [], 0, n0⟩
  step r := by
    cases r with
    | h2c l => exact fun st => match st.h2c l with
        | some k => pure ((k, []), st)
        | none =>
          let k := 1 + n0 + st.count
          let st' : RState F Lbl :=
            ⟨st.eCache, Function.update st.h2c l (some k), st.issued, st.count + 1, st.slot + 1⟩
          pure ((k, [tAt t st.slot]), st')
    | issue msgs => exact fun st => match st.eCache msgs with
        | some e => pure ((some e, []), st)
        | none => do
            let res ← (liftM ((unifSpec + signSpec F G).query (.inr msgs)) :
              OracleComp (unifSpec + signSpec F G) (Option (G × F)))
            match res with
            | none => pure ((none, []), st)
            | some (a, e) =>
                let st' : RState F Lbl := ⟨Function.update st.eCache msgs (some e), st.h2c,
                  st.issued ++ [(1 + n0 + st.count, e)], st.count + 1, st.slot⟩
                pure ((some e, [a]), st')
    | coins n => exact fun st => do
        let v ← (liftM ($ᵗ (Fin (n + 1)) : ProbComp (Fin (n + 1))) :
          OracleComp (unifSpec + signSpec F G) (Fin (n + 1)))
        pure ((v, []), st)

/-- `(v_{P1} + Σ_j v_{A_j}·(X + e_j)⁻¹)·Π_j (X + e_j)`, for the issued `(position, e)` list. -/
noncomputable def keyPoly (iP1 : ℕ) (v : List F) (recs : List (ℕ × F)) : F[X] :=
  C (v.getD iP1 0) * (recs.map fun p => X + C p.2).prod +
    (recs.mapIdx fun j p => C (v.getD p.1 0) * ((recs.eraseIdx j).map fun q => X + C q.2).prod).sum

end Agm.Bbs
