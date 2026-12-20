-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Contract
import Socket.Oracle

/-!
# S0.4 Slot 2: one hash query with derived sub-challenges

A slot-2 plugin (example: device binding, A.7.2.8) makes **one hash query**, the binding digest
`M′`; every sub-challenge is derived from that answer by further oracle queries under the
plugin's own tags. Two transcripts with different answers give a witness unless their derived
sub-challenges collide.

**The model of the socket (one answer).** In the extraction statements the derived
sub-challenges are part of the one answer: `DerivedSlot` reads, from an answer `c : Chal`, the
root `root c` (the digest `M′`) and the sub-challenges `sub c`. Compatibility is a relation on
sub-challenges (`compat`), and `ell` bounds the incompatible answers per centre, so that
`ell / |Chal|` is the slot's stated collision probability. `DerivedSlot.toPair` is the pair slot
that the extraction statements use.

**The bridge to separate oracles (`derivedBridgeStatement`).** In the annex the root comes from
one oracle (SHA-256 on the binding input) and each sub-challenge from a further oracle on
`(M′, i)` (SHA-256, SHAKE-256 and `hash_to_fp` under the plugin's tags, PLAN.md v2 WP0: these as
random oracles). `twoExp` runs a prover against two lazily sampled oracles, root `H →ₒ Root` and
derivation `Root × I →ₒ SubI`, then the verifier's root and derivation queries for the slot-2 hash
inputs `hs o`. `tupleExp` runs the translated prover (`translate`) against one oracle whose
answer is the tuple `(root, sub)`. The statement: the two experiments are within
`(q_H + n)·(q_H + n + q_G) / |Root|` in total variation, for a prover with at most `q_H` root
queries and `q_G` **derivation queries** and at most `n` verifier inputs. The derivation queries
count only here (the separate bound `q_G`); they do not count toward the extraction's `q`.

Definitions and statements only; no proofs.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

/-- **Slot 2**: from an answer, its root (the binding digest) and its derived sub-challenges;
compatibility of sub-challenges and the bound on incompatible answers per centre. -/
structure DerivedSlot (Chal : Type) where
  Root : Type
  Sub : Type
  root : Chal → Root
  sub : Chal → Sub
  /-- Two transcripts whose sub-challenges are compatible give a witness. -/
  compat : Sub → Sub → Bool
  /-- At most `ell` answers are incompatible with any centre, the centre included. -/
  ell : ℕ

/-- The pair slot of a slot-2 plugin. -/
def DerivedSlot.toPair {Chal : Type} (d : DerivedSlot Chal) : PairSlot Chal where
  compat c c' := d.compat (d.sub c) (d.sub c')
  ell := d.ell

variable {H Root I SubI Out : Type} [DecidableEq H] [DecidableEq Root] [DecidableEq I]
  [Fintype I] [SampleableType Root] [SampleableType SubI]

/-- The prover's oracles in the annex's form: coins, the root oracle and the derivation
oracle. -/
abbrev TwoSpec (H Root I SubI : Type) := unifSpec + (H →ₒ Root) + (Root × I →ₒ SubI)

/-- The prover's oracles in the one-answer form: coins and the tuple oracle. -/
abbrev TupleSpec (H Root I SubI : Type) := unifSpec + (H →ₒ Root × (I → SubI))

/-- The two lazily sampled oracles of the annex's form, with coins passed through. -/
def twoImpl : QueryImpl (TwoSpec H Root I SubI)
    (StateT (Cache H Root × Cache (Root × I) SubI) ProbComp) :=
  fun t => match t with
    | .inl (.inl n) => StateT.lift (liftM (unifSpec.query n))
    | .inl (.inr h) => fun st => do
        let (r, c₁) ← (roStep h).run st.1
        pure (r, (c₁, st.2))
    | .inr q => fun st => do
        let (v, c₂) ← (roStep q).run st.2
        pure (v, (st.1, c₂))

/-- **The annex's form**: the prover against the two oracles, then for each slot-2 hash input of
its output the verifier's root query and its derivation queries. -/
noncomputable def twoExp [Inhabited SubI] (hs : Out → List H)
    (P : OracleComp (TwoSpec H Root I SubI) Out) :
    ProbComp (Out × List (Root × (I → SubI))) := do
  let (o, st) ← (simulateQ twoImpl P).run ((fun _ => none), (fun _ => none))
  let (vs, _) ← ((hs o).mapM fun h => do
      let r ← (simulateQ twoImpl (liftM ((TwoSpec H Root I SubI).query (.inl (.inr h))) :
        OracleComp (TwoSpec H Root I SubI) Root))
      let d ← (Finset.univ.toList).mapM fun i =>
        (simulateQ twoImpl (liftM ((TwoSpec H Root I SubI).query (.inr (r, i))) :
          OracleComp (TwoSpec H Root I SubI) SubI))
      pure (r, fun i => (d.getD ((Finset.univ.toList).idxOf i) default))).run st
  pure (o, vs)

/-- The translation of a two-oracle prover into the one-answer form: a root query asks the tuple
oracle and records the tuple; a derivation query on a recorded root reads the tuple, on any other
root it is sampled lazily. -/
def translateImpl [Inhabited SubI] : QueryImpl (TwoSpec H Root I SubI)
    (StateT (Cache Root (I → SubI) × Cache (Root × I) SubI)
      (OracleComp (TupleSpec H Root I SubI))) :=
  fun t => match t with
    | .inl (.inl n) => StateT.lift (liftM ((TupleSpec H Root I SubI).query (.inl n)))
    | .inl (.inr h) => fun st => do
        let (r, d) ← liftM ((TupleSpec H Root I SubI).query (.inr h))
        pure (r, (Function.update st.1 r (some d), st.2))
    | .inr (r, i) => fun st =>
        match st.1 r with
        | some d => pure (d i, st)
        | none => match st.2 (r, i) with
          | some v => pure (v, st)
          | none => do
              let v ← (liftComp ($ᵗ SubI) (TupleSpec H Root I SubI))
              pure (v, (st.1, Function.update st.2 (r, i) (some v)))

/-- The translated prover. -/
def translate [Inhabited SubI] (P : OracleComp (TwoSpec H Root I SubI) Out) :
    OracleComp (TupleSpec H Root I SubI) Out :=
  Prod.fst <$> (simulateQ translateImpl P).run ((fun _ => none), (fun _ => none))

/-- **The one-answer form**: the translated prover against the tuple oracle, then the verifier's
tuple query for each slot-2 hash input. -/
noncomputable def tupleExp [Inhabited SubI] (hs : Out → List H)
    (P : OracleComp (TwoSpec H Root I SubI) Out) :
    ProbComp (Out × List (Root × (I → SubI))) := do
  let (o, st) ← (simulateQ roImpl (translate P)).run (fun _ => none)
  let (vs, _) ← ((hs o).mapM fun h => roStep (D := H) (R := Root × (I → SubI)) h).run st
  pure (o, vs)

/-- **The derived-challenge bridge** (slot 2): for a prover with at most `qH` root queries and
`qG` derivation queries, whose outputs have at most `n` slot-2 hash inputs, the annex's form and
the one-answer form are within `(qH + n)·(qH + n + qG) / |Root|` in total variation. -/
def derivedBridgeStatement [Fintype Root] [Inhabited SubI] (hs : Out → List H) : Prop :=
  ∀ (P : OracleComp (TwoSpec H Root I SubI) Out) (qH qG n : ℕ),
    IsQueryBoundP P (· matches .inl (.inr _)) qH →
    IsQueryBoundP P (· matches .inr _) qG →
    (∀ o, (hs o).length ≤ n) →
    letI : MeasurableSpace (Out × List (Root × (I → SubI))) := ⊤
    measureETVDist (twoExp hs P) (tupleExp hs P) ≤
      ((qH + n) * (qH + n + qG) : ℝ≥0∞) / Fintype.card Root

end Socket
