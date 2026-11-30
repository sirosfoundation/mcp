-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Statements.S3Tree
import Socket.Statements.S3Prime

/-!
# T0.10 S3′ with multi-round provers: statement (draft, M3 statement round)

As (S3′) (`Socket/Statements/S3Prime.lean`), for an honest presentation with one prover per proof
(`HonestT`). **Setup** (`ZKSetupT h`): as `ZKSetup`, and per proof `t`:
- its honest prover in the `μ_t`-round contract form (`rp t : RoundProver`, `EntryProver.toRound`
  for a pair proof, `μ = 1`), with its rounds' hash inputs `hin t r s x`, and
  `h.prover t = (rp t).prove (hin t)`;
- its **`μ_t`-round HVZK simulator** (`sim t k s`): a transcript (per round, the transcript so far
  and the challenge) and a response, or `none` for an abort.

**The simulated presentation** (`simPresentT`): per proof, up to `tries` attempts: simulate, and
on a transcript **program the oracle at its `μ` points** (round `r`: `hin t r s x_r ↦ c_r`, in
order; a cached point is left as it is); an aborted attempt programs nothing.

**(S3′_T) `s3PrimeTreeStatement`** (top): `|Pr[1 | real] − Pr[1 | ideal]| ≤
q_p · Σ_t tries_t · (ζ_t + (q + q_p·Q_p)·Σ_r β_{t,r})`, with `ζ_t` proof `t`'s HVZK distance and
`β_{t,r}` its round-`r` predictability. At `μ_t = 1` for all `t` this is the bound of (S3′).

New hypotheses (flagged): the round inputs are jointly injective (`(r, x) ↦ hin t r s x`:
distinct rounds never share a hash input; the multi-round form of `hashIn_inj`, which the frozen
S3′ takes from the star setting); `RoundPredictable` per round. The
simulator's own predictability, which the frozen S3′ assumes but its proof does not use, is
omitted.

Definitions and statements only; no proofs.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

variable {n : ℕ} {PStmt PProof : Fin n → Type} {H Chal Out : Type}
variable [DecidableEq H] [DecidableEq Chal] [SampleableType Chal]
variable {h : HonestT n PStmt PProof H Chal Out}

/-- **The setup of S3′_T** (see the module docstring). -/
structure ZKSetupT (h : HonestT n PStmt PProof H Chal Out) where
  K : Type
  keyGen : ProbComp K
  PK : Type
  pk : K → PK
  Data : Type
  issue : K → Data → ProbComp h.Cred
  PubIn : Type
  pubIn : h.Req → Data → PubIn
  simPub : K → h.Req → PubIn → ProbComp h.Pub
  Adm : h.Req → Data → Prop
  μ : Fin n → ℕ
  Pre : (t : Fin n) → Fin (μ t) → Type
  Resp : Fin n → Type
  relB : (t : Fin n) → PStmt t → h.Wit t → Bool
  rp : (t : Fin n) → RoundProver (μ t) (PStmt t) (h.Wit t) (Pre t) Chal (Resp t) (PProof t)
  hin : (t : Fin n) → (r : Fin (μ t)) → PStmt t → Pre t r → H
  sim : (t : Fin n) → K → PStmt t →
    ProbComp (Option (((r : Fin (μ t)) → Pre t r × Chal) × Resp t))

/-- Proof `t`'s simulated attempts, `j` left: simulate, program the `μ` points, or retry on
abort. -/
def ZKSetupT.simEntry (Z : ZKSetupT h) (t : Fin n) (k : Z.K) (s : PStmt t) :
    ℕ → StateT (Cache H Chal) ProbComp (Option (PProof t))
  | 0 => pure none
  | j + 1 => do
      match ← StateT.lift (Z.sim t k s) with
      | some (tr, z) => do
          let _ ← seqDep (β := fun _ => Bool) fun r => program (Z.hin t r s (tr r).1) (tr r).2
          pure (some ((Z.rp t).toProof tr z))
      | none => Z.simEntry t k s j

/-- **The simulated presentation**, from the key and the simulator's input only. -/
def ZKSetupT.simPresent (Z : ZKSetupT h) (k : Z.K) (req : h.Req) (pin : Z.PubIn) :
    StateT (Cache H Chal) ProbComp (Option Out) := do
  let pb ← StateT.lift (Z.simPub k req pin)
  let rs ← seqDep (β := fun t => Option (PProof t)) fun t =>
    Z.simEntry t k (h.stmt t pb) (Z.rp t).tries
  pure ((allSome rs).map (h.assemble pb))

open Classical in
/-- The presentation oracle: real (`b = false`) or simulated (`b = true`). -/
noncomputable def ZKSetupT.zkImpl (Z : ZKSetupT h) (k : Z.K) (b : Bool) :
    QueryImpl ((h.Req × Z.Data) →ₒ Option Out) (StateT (Cache H Chal) ProbComp) :=
  fun q =>
    if Z.Adm q.1 q.2 then
      if b then Z.simPresent k q.1 (Z.pubIn q.1 q.2)
      else do
        let cred ← StateT.lift (Z.issue k q.2)
        simulateQ roImpl (h.present q.1 cred)
    else pure none

/-- **The zero-knowledge game** on side `b` (as `zkExp`). -/
noncomputable def ZKSetupT.zkExp (Z : ZKSetupT h) (A : ZKAdv H Chal Z.PK h.Req Z.Data Out)
    (b : Bool) : ProbComp Bool := do
  let k ← Z.keyGen
  let (b', _) ← (simulateQ (roImplWith (Z.zkImpl k b)) (A.run (Z.pk k))).run (fun _ => none)
  pure b'

/-- **(S3′_T) Simulation zero knowledge with multi-round provers** (top; draft). -/
def s3PrimeTreeStatement (Z : ZKSetupT h) (ζ : Fin n → ℝ≥0∞)
    (β : (t : Fin n) → Fin (Z.μ t) → ℝ≥0∞) (Qp : ℕ) : Prop :=
  (∀ t, h.prover t = (Z.rp t).prove (Z.hin t)) →
  (∀ t s w, h.rel t s w ↔ Z.relB t s w = true) →
  -- distinct rounds never share a hash input
  (∀ t s, Function.Injective (fun p : (r : Fin (Z.μ t)) × Z.Pre t r => Z.hin t p.1 s p.2)) →
  -- the HVZK simulators, on statements of honestly issued credentials
  (∀ t k d req, Z.Adm req d → ∀ cred ∈ support (Z.issue k d), ∀ o ∈ support (h.sampleOpn cred),
    letI : MeasurableSpace (Option (((r : Fin (Z.μ t)) → Z.Pre t r × Chal) × Z.Resp t)) := ⊤
    measureETVDist ((Z.rp t).honestExecution (h.stmt t (h.pub req cred o)) (h.wit t cred o))
      (Z.sim t k (h.stmt t (h.pub req cred o))) ≤ ζ t) →
  -- every round's transcript is unpredictable
  (∀ t, (Z.rp t).RoundPredictable (Z.relB t) (β t)) →
  -- the public data is simulated exactly, and admissible data gives valid credentials
  (∀ k req d, Z.Adm req d → (do
      let cred ← Z.issue k d
      let o ← h.sampleOpn cred
      pure (h.pub req cred o)) =ᵈ Z.simPub k req (Z.pubIn req d)) →
  (∀ k req d, Z.Adm req d → ∀ cred ∈ support (Z.issue k d), h.Valid req cred) →
  (∀ req cred, IsQueryBoundP (h.present req cred) (· matches .inr _) Qp) →
  ∀ (A : ZKAdv H Chal Z.PK h.Req Z.Data Out) (q qp : ℕ),
    (∀ pk, IsQueryBoundP (A.run pk) (· matches .inl (.inr _)) q) →
    (∀ pk, IsQueryBoundP (A.run pk) (· matches .inr _) qp) →
    (Pr{let b ← Z.zkExp A false}[b = true] - Pr{let b ← Z.zkExp A true}[b = true]) +
      (Pr{let b ← Z.zkExp A true}[b = true] - Pr{let b ← Z.zkExp A false}[b = true]) ≤
      qp * ∑ t, ((Z.rp t).tries : ℝ≥0∞) * (ζ t + (q + qp * Qp) * ∑ r, β t r)

end Socket
