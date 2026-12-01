-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Statements.UnforgeTreeGame
import Socket.Statements.Unforge

/-!
# T0.5 Unforgeability with tree plugins (U_T): statement (draft, M3 statement round)

**(U_T) `unforgeTreeStatement`**, the same two-phase game (`unforgeExpT`) with (XT) and (J_T) in
place of (X′) and (J): for every `q₂` there is one black-box extractor `E` (fixed before the
adversary) with (XT)'s expected cost, `1 + (q₂+M)·ℓ·Σ_t (K_t − 1)` complete runs for every
phase-2 prover, such that for every adversary with at most `q₁` random-oracle queries in phase 1
and `q₂` in phase 2,

`Pr[win] ≤ q₁·(Σ_i ν_i)/|Nonce| + (q₂+M)·Σ_t κ_t
          + Adv_a,forge(rForgeT) + Adv_a,key(rKeyT) + Adv_b(rRelT) + Adv_c(rCollT)
          + Σ_p Adv_p(rBrkT p)`,

with `Σ_i` over the `M` entries (a tree proof's rounds included), `κ_t` (XT)'s per-proof error,
and the reductions those of (U) built on `E` (`selfExtractT`: the reduction plays the issuer).

Hypotheses: as (U), with the layout's `Consistent` and `Bounded ℓ` of (XT) in place of
`HashMult` and the slot bounds, and `PlugSound` in the slots' forms (`TreeSound` for a tree
plugin). None is a cryptographic assumption.

Definitions and statements only; no proofs.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L P M : ℕ}
  {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
  {S : StarSetting M Stmt Proof Commit H Chal Out} {I : Issuer F G L}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Msg Nonce : Type} [SampleableType Nonce]

/-- The extraction inside a reduction that plays the issuer itself, with `E`. -/
noncomputable def selfExtractT (X : LayoutSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) {q₂ : ℕ}
    (E : LayoutExtractor X q₂) : ProbComp (List (Fin L → Msg) ×
      Option (Out × ((t : Fin (P + 1)) → (X.layout.proof t).Wit S))) := do
  let k ← I.keyGen
  let (st, σ, log) ← (simulateQ (phase1Impl (gameIssue enc issOK k)) (A.phase1 (I.pk k))).run
    ((fun _ => none), [])
  let n ← $ᵗ Nonce
  let r ← extractPhase2T X E A st σ n
  pure (log, r)

open Classical in
/-- The relation of an extraction (as `relOf`). -/
noncomputable def relOfT (X : LayoutSocket F G L P S I) (o : Out)
    (ws : (t : Fin (P + 1)) → (X.layout.proof t).Wit S) : List F :=
  match X.coreRes o (ws 0) with
  | .genRel m => [1, X.dom (S.stmt X.core o)] ++ List.ofFn m ++ [0, 0]
  | .sig opsC _ _ _ =>
      if h : ∃ (p : Fin P) (ops : List (F × F)) (w : (X.meaning p).Wit) (a c : F × F),
          X.plugRes p o (ws p.succ) = .inl (ops, w) ∧
          (a, c) ∈ ops.zip ((X.wire p o).map fun b => opsC.getD b (0, 0)) ∧ PedRel X.pg a c
      then
        let a := (Classical.choose (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec h))))
        let c := Classical.choose (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (Classical.choose_spec h))))
        [0, 0] ++ List.replicate L 0 ++ [a.1 - c.1, a.2 - c.2]
      else []
  | .key _ => []

/-- **`rRelT`** (b)). -/
noncomputable def rRelT (X : LayoutSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) {q₂ : ℕ}
    (E : LayoutExtractor X q₂) : ProbComp (List F) := do
  let (_, r) ← selfExtractT X enc issOK A E
  pure (match r with | some (o, ws) => relOfT X o ws | none => [])

open Classical in
/-- **`rCollT`** (c)). -/
noncomputable def rCollT [Inhabited Msg] (X : LayoutSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (disclosed : Out → List (Fin L × Msg))
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) {q₂ : ℕ} (E : LayoutExtractor X q₂) :
    ProbComp (Msg × Msg) := do
  let (log, r) ← selfExtractT X enc issOK A E
  pure (match r with
    | some (o, _) =>
        if h : ∃ Mv ∈ log, ∃ jv ∈ disclosed o, Mv jv.1 ≠ jv.2 ∧ enc (Mv jv.1) = enc jv.2 then
          let Mv := Classical.choose h
          let jv := Classical.choose (Classical.choose_spec h).2
          (Mv jv.1, jv.2)
        else (default, default)
    | none => (default, default))

/-- **`rBrkT p`** (plugin `p`'s stated events). -/
noncomputable def rBrkT (X : LayoutSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) {q₂ : ℕ}
    (E : LayoutExtractor X q₂) (p : Fin P) :
    ProbComp (Option ((X.plug p).StmtT S × (X.meaning p).Brk)) := do
  let (_, r) ← selfExtractT X enc issOK A E
  pure (match r with
    | some (o, ws) => match X.plugRes p o (ws p.succ) with
      | .inr b => some ((X.plug p).stmtAt S o, b)
      | .inl _ => none
    | none => none)

open Classical in
/-- Plugin `p`'s game: a valid stated failure event. -/
noncomputable def brkExpT (X : LayoutSocket F G L P S I) (p : Fin P)
    (R : ProbComp (Option ((X.plug p).StmtT S × (X.meaning p).Brk))) : ProbComp Bool := do
  match ← R with
  | some (s, b) => pure (decide ((X.meaning p).breaks s b))
  | none => pure false

/-- As `DisclosedOK`. -/
def DisclosedOKT (X : LayoutSocket F G L P S I) (enc : Msg → F)
    (disclosed : Out → List (Fin L × Msg)) : Prop :=
  ∀ o, S.ok o = true → X.discl (S.stmt X.core o) = (disclosed o).map fun jv => (jv.1, enc jv.2)

/-- As `DomOK`. -/
def DomOKT (X : LayoutSocket F G L P S I) : Prop :=
  ∀ o, S.ok o = true → X.dom (S.stmt X.core o) = I.dom (X.pkOf (S.stmt X.core o))

/-- As `IssLink`. -/
def IssLinkT (X : LayoutSocket F G L P S I) (enc : Msg → F) (issOK : (Fin L → Msg) → Prop) :
    Prop :=
  ∀ Mv o (p : Fin P), issOK Mv → (X.meaning p).iss ((X.plug p).stmtAt S o)
    ((X.wire p o).filterMap fun b => ((X.cidx (S.stmt X.core o))[b]?).map fun j => enc (Mv j))

open Classical in
/-- Every statement of entry `i` binds at most `ν i` nonces (as `NonceBound`, over the `M`
entries). -/
noncomputable def NonceBoundT [Fintype Nonce] (binds : (i : Fin M) → Stmt i → Nonce → Prop)
    (ν : Fin M → ℕ) : Prop :=
  ∀ i s, (Finset.univ.filter fun n => binds i s n).card ≤ ν i

/-- **(U_T) Unforgeability with tree plugins** (top; draft; see the module docstring).

Superseded: the cost conjunct is mis-specified for trees with two or more rounds with ell ≥ 2; see treeExtractionStatementK' / unforgeTreeStatementK'. -/
def unforgeTreeStatement [Fintype Nonce] [DecidableEq Msg] [Inhabited Msg] [DecidableEq F]
    (X : LayoutSocket F G L P S I) (enc : Msg → F) (issOK : (Fin L → Msg) → Prop)
    (binds : (i : Fin M) → Stmt i → Nonce → Prop) (ν : Fin M → ℕ)
    (disclosed : Out → List (Fin L × Msg)) (ℓ : ℕ) : Prop :=
  (∀ t, (X.layout.proof t).Consistent S) → (∀ t, (X.layout.proof t).Bounded ℓ) →
  X.CoreSound → X.PlugSound → X.Wired →
  DisclosedOKT X enc disclosed → DomOKT X → IssLinkT X enc issOK → NonceBoundT binds ν →
  ∀ q₂ : ℕ, ∃ E : LayoutExtractor X q₂,
    (∀ Pv : OracleComp (ProverSpec H Chal) Out, IsQueryBoundP Pv (· matches .inr _) q₂ →
      expRuns (Rewinding.fixedTape.attempt (posRun S Pv q₂) E) ≤
        1 + (q₂ + M) * ℓ * ∑ t, ((X.layout.proof t).size - 1 : ℝ≥0∞)) ∧
    ∀ (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₁ : ℕ),
      (∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁) →
      (∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) →
      adv (unforgeExpT X enc issOK binds disclosed A) ≤
        (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
        (q₂ + M) * ∑ t, (X.layout.proof t).kappa (Fintype.card Chal) +
        adv (forgeExp I X.sg (rForgeT X enc issOK A E)) +
        adv (keyExp I (rKeyT X enc issOK A E)) +
        adv (relExp (allGens X.sg X.pg) (rRelT X enc issOK A E)) +
        adv (collExp enc (rCollT X enc issOK disclosed A E)) +
        ∑ p, adv (brkExpT X p (rBrkT X enc issOK A E p))

end Socket
