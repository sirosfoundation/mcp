-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Statements.S3

/-!
# S0.17 S3′, simulation zero knowledge with an honest issuer: statement

**Setup** (`ZKSetup h`): an honest issuer (key generation, public key), the data the adversary
chooses (`Data`: messages and the plugins' own secrets), honest issuance (`issue`), the
simulator's input (`pubIn`: the disclosed values and the plugin public outputs), the simulation of
the public data (`simPub`, with the issuer key: the commitments drawn fresh), and per proof:
- its honest prover in the contract's one-round form (`ep i`, VCV-io's identification scheme with
  aborts), with `h.prover i = (ep i).prove (S.hashIn i)`;
- its **HVZK simulator** (`sim i k s`, a hypothesis of the plugin; the core's uses the key `k`): a
  transcript, or `none` for an abort, in VCV-io's form (`IdenSchemeWithAbort.honestExecution`).

**The simulated presentation** (`simPresent`): `pub ← simPub`; per proof, up to `tries` attempts:
`(a, c, z) ← sim`, **program** the oracle at `hashIn s a` with `c` (a collision if it was cached),
and the proof `toProof a c z`; an aborted attempt programs nothing.

**The game** (`zkExp b`): the adversary gets the public key and the random oracle, and asks
presentations `(req, d)`; when admissible (`Adm req d`: the plugin relations hold) the real side
issues and presents, the ideal side simulates from `pubIn req d` and the key.

**(S3′) `s3PrimeStatement`** (top): `|Pr[1 | real] − Pr[1 | ideal]| ≤
q_p · Σ_i tries_i · (ζ_i + (q + q_p·Q_p)·β_i)`, where `ζ_i` is proof `i`'s HVZK distance, `β_i`
bounds the probability of any one first message (honest or simulated: the programming collision),
`q` the adversary's oracle queries, `q_p` its presentation queries and `Q_p` a presentation's.

Definitions and statements only; no proofs.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
  {S : StarSetting m Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [SampleableType Chal]

/-- **The setup of S3′** (see the module docstring). -/
structure ZKSetup (h : Honest S) where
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
  St : Fin m → Type
  Resp : Fin m → Type
  relB : (i : Fin m) → Stmt i → h.Wit i → Bool
  ep : (i : Fin m) → EntryProver (Stmt i) (h.Wit i) (Commit i) (St i) Chal (Resp i) (Proof i)
    (relB i)
  sim : (i : Fin m) → K → Stmt i → ProbComp (Option (Commit i × Chal × Resp i))

variable {h : Honest S}

/-- Proof `i`'s simulated attempts, `n` left: simulate, program, or retry on abort. -/
def ZKSetup.simEntry (Z : ZKSetup h) (i : Fin m) (k : Z.K) (s : Stmt i) :
    ℕ → StateT (Cache H Chal) ProbComp (Option (Proof i))
  | 0 => pure none
  | n + 1 => do
      match ← StateT.lift (Z.sim i k s) with
      | some (a, c, z) => do
          let _ ← program (S.hashIn i s a) c
          pure (some ((Z.ep i).toProof a c z))
      | none => Z.simEntry i k s n

/-- **The simulated presentation**, from the key and the simulator's input only. -/
def ZKSetup.simPresent (Z : ZKSetup h) (k : Z.K) (req : h.Req) (pin : Z.PubIn) :
    StateT (Cache H Chal) ProbComp (Option Out) := do
  let pb ← StateT.lift (Z.simPub k req pin)
  let rs ← seqDep (β := fun i => Option (Proof i)) fun i =>
    Z.simEntry i k (h.stmt i pb) (Z.ep i).tries
  pure ((allSome rs).map (h.assemble pb))

/-- **An adversary against zero knowledge.** -/
structure ZKAdv (H Chal PK Req Data Out : Type) where
  run : PK → OracleComp (unifSpec + (H →ₒ Chal) + ((Req × Data) →ₒ Option Out)) Bool

open Classical in
/-- The presentation oracle: real (`b = false`) or simulated (`b = true`). -/
noncomputable def ZKSetup.zkImpl (Z : ZKSetup h) (k : Z.K) (b : Bool) :
    QueryImpl ((h.Req × Z.Data) →ₒ Option Out) (StateT (Cache H Chal) ProbComp) :=
  fun q =>
    if Z.Adm q.1 q.2 then
      if b then Z.simPresent k q.1 (Z.pubIn q.1 q.2)
      else do
        let cred ← StateT.lift (Z.issue k q.2)
        simulateQ roImpl (h.present q.1 cred)
    else pure none

/-- **The zero-knowledge game** on side `b`. -/
noncomputable def ZKSetup.zkExp (Z : ZKSetup h) (A : ZKAdv H Chal Z.PK h.Req Z.Data Out)
    (b : Bool) : ProbComp Bool := do
  let k ← Z.keyGen
  let (b', _) ← (simulateQ (roImplWith (Z.zkImpl k b)) (A.run (Z.pk k))).run (fun _ => none)
  pure b'

/-- **(S3′) Simulation zero knowledge with an honest issuer** (top; see the module docstring). -/
def s3PrimeStatement (Z : ZKSetup h) (ζ β : Fin m → ℝ≥0∞) (Qp : ℕ) : Prop :=
  (∀ i, h.prover i = (Z.ep i).prove (S.hashIn i)) →
  (∀ i s w, h.rel i s w ↔ Z.relB i s w = true) →
  -- the HVZK simulators, on statements of honestly issued credentials
  (∀ i k d req, Z.Adm req d → ∀ cred ∈ support (Z.issue k d), ∀ o ∈ support (h.sampleOpn cred),
    letI : MeasurableSpace (Option (Commit i × Chal × Z.Resp i)) := ⊤
    measureETVDist ((Z.ep i).ids.honestExecution (h.stmt i (h.pub req cred o)) (h.wit i cred o))
      (Z.sim i k (h.stmt i (h.pub req cred o))) ≤ ζ i) →
  -- first messages, honest and simulated, are unpredictable
  (∀ i, CommitPredictable (Z.ep i) (β i)) →
  (∀ i k s a₀, Pr{let r ← Z.sim i k s}[(r.map Prod.fst) = some a₀] ≤ β i) →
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
      qp * ∑ i, ((Z.ep i).tries : ℝ≥0∞) * (ζ i + (q + qp * Qp) * β i)

end Socket
