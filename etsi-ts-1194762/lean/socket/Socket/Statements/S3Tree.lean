-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.HonestTree
import Socket.RoundProver
import Socket.Statements.S3

/-!
# T0.9 S3 with multi-round provers: statements (draft, M3 statement round)

**(S3_T) `s3TreeStatement`** (top): (S3) for an honest presentation with one prover per proof
(`HonestT`, `Socket/HonestTree.lean`), so a tree plugin's `μ`-round prover is one proof. The game
(`unlinkExpT`), the admissibility hypotheses and the bound are those of (S3), verbatim:
`unlinkAdv ≤ q_p · Σ_t b_t(2q + q_p·Q_p)`. The privacy hypotheses for each oracle state
(`PrivPerfect`, `PrivStat`) never assumed one round, so they are reused unchanged.

**`privOfChallengeTreeStatement`**: the step from the `μ`-round contract form (`RoundProver`) to
those per-state forms, as `privOfChallengeStatement`:
- exact witness indistinguishability for each challenge vector gives `PrivPerfect`;
- with **jointly injective round inputs** (`(r, x) ↦ hin r s x` injective: distinct rounds never
  share a hash input, and each round's input encodes its transcript; the multi-round form of
  `hashIn_inj`), the statistical form `δ` and per-round predictability `β r` give `PrivStat` with
  `tries·δ + tries²·μ·Σ_r β_r` and `tries·Σ_r β_r` (an attempt's round `r` input is fresh unless
  one of the `n + tries·μ` cached points matches it). At `μ = 1` this is the frozen form.

Definitions and statements only; no proofs.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

variable {H Chal : Type} [DecidableEq H] [SampleableType Chal]

/-- **From the `μ`-round contract form to the forms for each oracle state** (draft). -/
def privOfChallengeTreeStatement {μ : ℕ} {Stmt Wit Resp Proof : Type} {Pre : Fin μ → Type}
    (rp : RoundProver μ Stmt Wit Pre Chal Resp Proof) (relB : Stmt → Wit → Bool)
    (hin : (r : Fin μ) → Stmt → Pre r → H) : Prop :=
  (rp.WIPerChallengeT relB → PrivPerfect (fun s w => relB s w = true) (rp.prove hin)) ∧
  ((∀ s, Function.Injective (fun p : (r : Fin μ) × Pre r => hin p.1 s p.2)) →
    ∀ (δ : ℝ≥0∞) (β : Fin μ → ℝ≥0∞),
    rp.WIPerChallengeStatT relB δ → rp.RoundPredictable relB β →
    PrivStat (fun s w => relB s w = true) (rp.prove hin)
      (rp.tries * δ + rp.tries * rp.tries * μ * ∑ r, β r) (rp.tries * ∑ r, β r))

variable [DecidableEq Chal] {n : ℕ} {PStmt PProof : Fin n → Type} {Out : Type}

open Classical in
/-- The presentation oracle on side `b` (as `presImpl`). -/
noncomputable def presImplT (h : HonestT n PStmt PProof H Chal Out)
    (Adm : h.Req → h.Cred → h.Cred → Prop) (pairs : List (h.Cred × h.Cred)) (b : Bool) :
    QueryImpl ((h.Req × ℕ) →ₒ Option Out) (StateT (Cache H Chal) ProbComp) :=
  fun q => match pairs[q.2]? with
    | some (c₀, c₁) =>
        if Adm q.1 c₀ c₁ then simulateQ roImpl (h.present q.1 (if b then c₁ else c₀))
        else pure none
    | none => pure none

/-- The unlinkability game on side `b` (as `unlinkExp`). -/
noncomputable def unlinkExpT (h : HonestT n PStmt PProof H Chal Out)
    (Adm : h.Req → h.Cred → h.Cred → Prop) (A : UnlAdv H Chal h.Req h.Cred Out) (b : Bool) :
    ProbComp Bool := do
  let ((pairs, st), σ) ← (simulateQ roImpl A.choose).run (fun _ => none)
  let (b', _) ← (simulateQ (roImplWith (presImplT h Adm pairs b)) (A.guess st)).run σ
  pure b'

/-- The advantage `|Pr[1 | left] − Pr[1 | right]|` (as `unlinkAdv`). -/
noncomputable def unlinkAdvT (h : HonestT n PStmt PProof H Chal Out)
    (Adm : h.Req → h.Cred → h.Cred → Prop) (A : UnlAdv H Chal h.Req h.Cred Out) : ℝ≥0∞ :=
  (Pr{let b ← unlinkExpT h Adm A false}[b = true] -
      Pr{let b ← unlinkExpT h Adm A true}[b = true]) +
  (Pr{let b ← unlinkExpT h Adm A true}[b = true] - Pr{let b ← unlinkExpT h Adm A false}[b = true])

/-- **(S3_T) Unlinkability, oracle form, one prover per proof** (top; draft). -/
def s3TreeStatement (h : HonestT n PStmt PProof H Chal Out)
    (Adm : h.Req → h.Cred → h.Cred → Prop) (priv : Fin n → PrivKind) (Qp : ℕ) : Prop :=
  (∀ t, (priv t).Holds (h.rel t) (h.prover t)) →
  (∀ req c₀ c₁, Adm req c₀ c₁ → h.Valid req c₀ ∧ h.Valid req c₁) →
  (∀ req c₀ c₁, Adm req c₀ c₁ →
    (h.pub req c₀ <$> h.sampleOpn c₀) =ᵈ (h.pub req c₁ <$> h.sampleOpn c₁)) →
  (∀ req cred, IsQueryBoundP (h.present req cred) (· matches .inr _) Qp) →
  ∀ (A : UnlAdv H Chal h.Req h.Cred Out) (q qp : ℕ),
    IsQueryBoundP A.choose (· matches .inr _) q →
    (∀ st, IsQueryBoundP (A.guess st) (· matches .inl (.inr _)) q) →
    (∀ st, IsQueryBoundP (A.guess st) (· matches .inr _) qp) →
    unlinkAdvT h Adm A ≤ qp * ∑ t, (priv t).bound (2 * q + qp * Qp)

end Socket
