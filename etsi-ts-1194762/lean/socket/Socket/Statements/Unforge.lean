-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Statements.UnforgeGame

/-!
# S0.13 Unforgeability (WP2d): statement

**Scope.** Issuance before the request nonce, in the random-oracle model (the two-phase game of
`Socket/Statements/UnforgeGame.lean`). Concurrent issuance is covered only in the algebraic group
model (`annexConcrete`, `lean/agm`).

**(U) `unforgeStatement`**, concrete security in the style of `lean/agm`: for every adversary
with at most `q₁` random-oracle queries in phase 1 and `q₂` in phase 2,

`Pr[win] ≤ q₁·(Σ_i ν_i)/|Nonce| + d(q₂+P+1)·ℓ/N
          + Adv_a,forge(rForge) + Adv_a,key(rKey) + Adv_b(rRel) + Adv_c(rColl)
          + Σ_p Adv_p(rBrk p)`.

- `q₁·(Σ_i ν_i)/|Nonce|`: a phase-1 query that is the challenge input of a final proof (each
  input binds at most `ν_i` nonces; the digest term on the nonce path is `ν_i − 1`);
- `d(q₂+P+1)·ℓ/N`: the joint extraction's loss (S2, pair slots), `d` the hash-input
  multiplicity (`Star.HashMult`), `ℓ` bounding every slot's incompatible answers (for slot 2 this
  is its stated collision term; its derivation queries are counted separately by
  `derivedBridgeStatement`);
- one named reduction per assumption: a) forgery and key (with the signing oracle), b) a relation
  among the generators, c) a collision of the message map, and each plugin's stated events.

A vector is issued only when the issuer returns a signature, in the game and in a)'s game alike;
so a vector that `issOK` accepts but the signer refuses (`x + e(M) = 0`) is fresh for `rForge`,
and no separate term is needed for it.

Hypotheses (all on the core, the plugins and the envelope's matching statements; none is a
cryptographic assumption):
- `HashMult S d`; the slot bounds; `CoreSound` (CD-10); `PlugSound`; `Wired` (EV-3);
- `DisclosedOK`: on accepted outputs the core's disclosed scalars are `enc` of the disclosed
  messages (A.7.1.8, `disclosed_scalars`); `DomOK`: the core statement's domain is that of its
  public key (A.6.2.3);
- `IssLink`: the issuer's acceptance gives every plugin's issuance predicate on the committed
  values (the attribute handlers, A.7.1.5);
- `NonceBound ν`: every statement binds at most `ν i` nonces.

Definitions and statements only; no proofs.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L P : ℕ}
  {Stmt Proof Commit : Fin (P + 1) → Type} {H Chal Out : Type}
  {S : StarSetting (P + 1) Stmt Proof Commit H Chal Out} {I : Issuer F G L}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Msg Nonce : Type} [SampleableType Nonce]

/-- The extraction inside a reduction that plays the issuer itself. -/
noncomputable def selfExtract (X : PairSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₂ : ℕ) :
    ProbComp (List (Fin L → Msg) × Option (Out × ((i : Fin (P + 1)) → Proof i))) := do
  let k ← I.keyGen
  let (st, σ, log) ← (simulateQ (phase1Impl (gameIssue enc issOK k)) (A.phase1 (I.pk k))).run
    ((fun _ => none), [])
  let n ← $ᵗ Nonce
  let r ← extractPhase2 X A st σ n q₂
  pure (log, r)

open Classical in
/-- The relation of an extraction: from `B(m) = 0` the vector `(1, domain, m, 0, 0)`; otherwise
from a plugin's Pedersen relation `(a, c)` the vector `(0, …, 0, a.1 − c.1, a.2 − c.2)`. -/
noncomputable def relOf (X : PairSocket F G L P S I) (o : Out)
    (π₂ : (i : Fin (P + 1)) → Proof i) : List F :=
  match X.coreRes o (π₂ 0) with
  | .genRel m => [1, X.dom (S.stmt 0 o)] ++ List.ofFn m ++ [0, 0]
  | .sig opsC _ _ _ =>
      if h : ∃ (p : Fin P) (ops : List (F × F)) (w : (X.meaning p).Wit) (a c : F × F),
          X.ext p (S.stmt p.succ o) (S.proof p.succ o) (π₂ p.succ) = .inl (ops, w) ∧
          (a, c) ∈ ops.zip ((X.wire p o).map fun b => opsC.getD b (0, 0)) ∧ PedRel X.pg a c
      then
        let a := (Classical.choose (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec h))))
        let c := Classical.choose (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (Classical.choose_spec h))))
        [0, 0] ++ List.replicate L 0 ++ [a.1 - c.1, a.2 - c.2]
      else []
  | .key _ => []

/-- **`rRel`** (b)): plays the issuer, extracts, outputs the relation. -/
noncomputable def rRel (X : PairSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₂ : ℕ) :
    ProbComp (List F) := do
  let (_, r) ← selfExtract (Nonce := Nonce) X enc issOK A q₂
  pure (match r with | some (o, π₂) => relOf X o π₂ | none => [])

open Classical in
/-- **`rColl`** (c)): plays the issuer, extracts, and outputs a logged message against a disclosed
one with the same `enc`, if any. -/
noncomputable def rColl [Inhabited Msg] (X : PairSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (disclosed : Out → List (Fin L × Msg))
    (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₂ : ℕ) : ProbComp (Msg × Msg) := do
  let (log, r) ← selfExtract (Nonce := Nonce) X enc issOK A q₂
  pure (match r with
    | some (o, _) =>
        if h : ∃ M ∈ log, ∃ jv ∈ disclosed o, M jv.1 ≠ jv.2 ∧ enc (M jv.1) = enc jv.2 then
          let M := Classical.choose h
          let jv := Classical.choose (Classical.choose_spec h).2
          (M jv.1, jv.2)
        else (default, default)
    | none => (default, default))

/-- **`rBrk p`** (plugin `p`'s stated events): plays the issuer, extracts, outputs plugin `p`'s
statement and failure event, if any. -/
noncomputable def rBrk (X : PairSocket F G L P S I) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₂ : ℕ)
    (p : Fin P) : ProbComp (Option (Stmt p.succ × (X.meaning p).Brk)) := do
  let (_, r) ← selfExtract (Nonce := Nonce) X enc issOK A q₂
  pure (match r with
    | some (o, π₂) => match X.ext p (S.stmt p.succ o) (S.proof p.succ o) (π₂ p.succ) with
      | .inr b => some (S.stmt p.succ o, b)
      | .inl _ => none
    | none => none)

open Classical in
/-- Plugin `p`'s game: a valid stated failure event. -/
noncomputable def brkExp (X : PairSocket F G L P S I) (p : Fin P)
    (R : ProbComp (Option (Stmt p.succ × (X.meaning p).Brk))) : ProbComp Bool := do
  match ← R with
  | some (s, b) => pure (decide ((X.meaning p).breaks s b))
  | none => pure false

/-- On accepted outputs the core's disclosed scalars are `enc` of the disclosed messages. -/
def DisclosedOK (X : PairSocket F G L P S I) (enc : Msg → F)
    (disclosed : Out → List (Fin L × Msg)) : Prop :=
  ∀ o, S.ok o = true → X.discl (S.stmt 0 o) = (disclosed o).map fun jv => (jv.1, enc jv.2)

/-- On accepted outputs the core statement's domain is that of its public key (A.6.2.3). -/
def DomOK (X : PairSocket F G L P S I) : Prop :=
  ∀ o, S.ok o = true → X.dom (S.stmt 0 o) = I.dom (X.pkOf (S.stmt 0 o))

/-- The issuer's acceptance gives every plugin's issuance predicate on the committed values. -/
def IssLink (X : PairSocket F G L P S I) (enc : Msg → F) (issOK : (Fin L → Msg) → Prop) : Prop :=
  ∀ M o (p : Fin P), issOK M → (X.meaning p).iss (S.stmt p.succ o)
    ((X.wire p o).filterMap fun b => ((X.cidx (S.stmt 0 o))[b]?).map fun j => enc (M j))

open Classical in
/-- Every statement of proof `i` binds at most `ν i` nonces. -/
noncomputable def NonceBound [Fintype Nonce] (binds : (i : Fin (P + 1)) → Stmt i → Nonce → Prop)
    (ν : Fin (P + 1) → ℕ) : Prop :=
  ∀ i s, (Finset.univ.filter fun n => binds i s n).card ≤ ν i

/-- **(U) Unforgeability** (top; see the module docstring). -/
def unforgeStatement [Fintype Nonce] [DecidableEq Msg] [Inhabited Msg] [DecidableEq F]
    (X : PairSocket F G L P S I) (enc : Msg → F) (issOK : (Fin L → Msg) → Prop)
    (binds : (i : Fin (P + 1)) → Stmt i → Nonce → Prop) (ν : Fin (P + 1) → ℕ)
    (disclosed : Out → List (Fin L × Msg)) (d ℓ : ℕ) : Prop :=
  HashMult S d → (∀ i, (X.slot i).Bound ∧ (X.slot i).ell ≤ ℓ) → X.CoreSound → X.PlugSound →
  X.Wired →
  DisclosedOK X enc disclosed → DomOK X → IssLink X enc issOK → NonceBound binds ν →
  ∀ (A : UnfAdv H Chal F G Msg Nonce Out I.PK L) (q₁ q₂ : ℕ),
    (∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁) →
    (∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) →
    adv (unforgeExp X enc issOK binds disclosed A) ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
      (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal +
      adv (forgeExp I X.sg (rForge (Nonce := Nonce) X enc issOK A q₂)) +
      adv (keyExp I (rKey (Nonce := Nonce) X enc issOK A q₂)) +
      adv (relExp (allGens X.sg X.pg) (rRel (Nonce := Nonce) X enc issOK A q₂)) +
      adv (collExp enc (rColl (Nonce := Nonce) X enc issOK disclosed A q₂)) +
      ∑ p, adv (brkExp X p (rBrk (Nonce := Nonce) X enc issOK A q₂ p))

end Socket
