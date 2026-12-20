-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Honest

/-!
# S0.16 S3, unlinkability against a malicious, colluding issuer: statement (oracle form)

**The game** (`unlinkExp b`), with the random oracle available throughout:
1. the adversary (`UnlAdv.choose`) chooses pairs of credentials `(c₀, c₁)`; a credential carries
   the issuer key the adversary chose (any key the core's checks accept, NP-9), the schema, the
   messages and the plugins' own secrets;
2. it makes presentation queries `(req, j)` of its choice (`UnlAdv.guess`); the oracle presents
   pair `j`'s left credential (`b = false`) or right one (`b = true`), all queries on the same side,
   when the pair is **admissible** for `req` (`Adm req c₀ c₁`), and answers `none` otherwise;
3. it outputs a bit. `unlinkAdv` is `|Pr[1 | left] − Pr[1 | right]|`.

`Adm` is the instance's admissibility: both credentials valid under the chosen key, the same
disclosed values, every plugin relation holding, the same plugin public outputs. The statement
uses it through two hypotheses:
- `AdmValid`: an admissible pair has valid credentials (`Honest.Valid`) for the request;
- `AdmHiding`: an admissible pair has the same distribution of public data (the commitments are
  uniform whatever the messages, NP-2; the disclosed values and public outputs are equal).

**Privacy of each proof** (`PrivKind`): perfect (`PrivPerfect`, from NP-2 and RP-5 for the core and
date range) or statistical with `δ`, `β` (`PrivStat`, for aborting plugins such as device
binding).

**(S3) `s3Statement`** (top): for an adversary with at most `q` random-oracle queries in each stage
and `q_p` presentation queries, and presentations with at most `Q_p` oracle queries,
`unlinkAdv ≤ q_p · Σ_i b_i(2q + q_p·Q_p)`, with `b_i = 0` for a perfect proof and
`b_i(n) = δ_i + n·β_i` for a statistical one. For the core and date range the bound is `0`.

No oracle programming is used: from any oracle state, the presentation has the same distribution
for both credentials.

Definitions and statements only; no proofs.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
  {S : StarSetting m Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [SampleableType Chal]

/-- The privacy of one proof: perfect, or statistical with `δ` and `β`. -/
inductive PrivKind where
  | perfect
  | stat (δ β : ℝ≥0∞)

/-- The privacy hypothesis of one proof. -/
def PrivKind.Holds {St Wt Pf : Type} (rel : St → Wt → Prop) (pr : Prover H Chal St Wt Pf) :
    PrivKind → Prop
  | .perfect => PrivPerfect rel pr
  | .stat δ β => PrivStat rel pr δ β

/-- Its term in the bound, with `n` cached points: `0`, or `δ + n·β`. -/
noncomputable def PrivKind.bound (n : ℕ) : PrivKind → ℝ≥0∞
  | .perfect => 0
  | .stat δ β => δ + n * β

/-- **An adversary against unlinkability.** -/
structure UnlAdv (H Chal Req Cred Out : Type) where
  St : Type
  choose : OracleComp (unifSpec + (H →ₒ Chal)) (List (Cred × Cred) × St)
  guess : St → OracleComp (unifSpec + (H →ₒ Chal) + ((Req × ℕ) →ₒ Option Out)) Bool

open Classical in
/-- The presentation oracle on side `b`. -/
noncomputable def presImpl (h : Honest S) (Adm : h.Req → h.Cred → h.Cred → Prop)
    (pairs : List (h.Cred × h.Cred)) (b : Bool) :
    QueryImpl ((h.Req × ℕ) →ₒ Option Out) (StateT (Cache H Chal) ProbComp) :=
  fun q => match pairs[q.2]? with
    | some (c₀, c₁) =>
        if Adm q.1 c₀ c₁ then simulateQ roImpl (h.present q.1 (if b then c₁ else c₀))
        else pure none
    | none => pure none

/-- **The unlinkability game** on side `b`. -/
noncomputable def unlinkExp (h : Honest S) (Adm : h.Req → h.Cred → h.Cred → Prop)
    (A : UnlAdv H Chal h.Req h.Cred Out) (b : Bool) : ProbComp Bool := do
  let ((pairs, st), σ) ← (simulateQ roImpl A.choose).run (fun _ => none)
  let (b', _) ← (simulateQ (roImplWith (presImpl h Adm pairs b)) (A.guess st)).run σ
  pure b'

/-- The advantage `|Pr[1 | left] − Pr[1 | right]|`. -/
noncomputable def unlinkAdv (h : Honest S) (Adm : h.Req → h.Cred → h.Cred → Prop)
    (A : UnlAdv H Chal h.Req h.Cred Out) : ℝ≥0∞ :=
  (Pr{let b ← unlinkExp h Adm A false}[b = true] - Pr{let b ← unlinkExp h Adm A true}[b = true]) +
  (Pr{let b ← unlinkExp h Adm A true}[b = true] - Pr{let b ← unlinkExp h Adm A false}[b = true])

/-- **(S3) Unlinkability, oracle form** (top; see the module docstring). -/
def s3Statement (h : Honest S) (Adm : h.Req → h.Cred → h.Cred → Prop)
    (priv : Fin m → PrivKind) (Qp : ℕ) : Prop :=
  (∀ i, (priv i).Holds (h.rel i) (h.prover i)) →
  (∀ req c₀ c₁, Adm req c₀ c₁ → h.Valid req c₀ ∧ h.Valid req c₁) →
  (∀ req c₀ c₁, Adm req c₀ c₁ →
    (h.pub req c₀ <$> h.sampleOpn c₀) =ᵈ (h.pub req c₁ <$> h.sampleOpn c₁)) →
  (∀ req cred, IsQueryBoundP (h.present req cred) (· matches .inr _) Qp) →
  ∀ (A : UnlAdv H Chal h.Req h.Cred Out) (q qp : ℕ),
    IsQueryBoundP A.choose (· matches .inr _) q →
    (∀ st, IsQueryBoundP (A.guess st) (· matches .inl (.inr _)) q) →
    (∀ st, IsQueryBoundP (A.guess st) (· matches .inr _) qp) →
    unlinkAdv h Adm A ≤ qp * ∑ i, (priv i).bound (2 * q + qp * Qp)

end Socket
