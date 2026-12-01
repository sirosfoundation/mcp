-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Oracle
import Star.Setting
import VCVio.CryptoFoundations.IdenSchemeWithAbort

/-!
# S0.6 The plugin contract, prover side: abort semantics, completeness, privacy

**Abort semantics.** A proof's honest prover (`Prover`) runs with coins and the random oracle and
returns `none` for `INVALID`, **after its own retries** (the BBS proof's four attempts, device
binding's spare transfer sets). Its stated abort probability is that of `none`.

**Completeness** (`ProverComplete`, a plugin hypothesis), for every oracle function `f` (it uses no
property of the hash functions, as CD-9): for a valid witness, `none` has probability at most
`δ`, and every returned proof is accepted with the answer `f` gives to its hash input.

**Privacy for each oracle state** (`PrivPerfect`, `PrivStat`): from every cache state, the
distribution of (proof, new cache) is the same, or within `δ + n·β` when at most `n` points are
cached, for any two valid witnesses of one statement. This is the form S3 composes.

**The contract's form for one-round provers** (PLAN.md v2 §2, as RP-5): `EntryProver` is VCV-io's
identification scheme with aborts (`IdenSchemeWithAbort`: commit, respond or abort, verify) with
its number of attempts and the compact proof of a transcript; `EntryProver.prove` is its
Fiat–Shamir prover (an attempt queries the oracle at `hashIn s a`, retries on abort).
- `WIPerChallenge`: for a fixed challenge, the first message and the response (or abort) have the
  same distribution for any two valid witnesses; `WIPerChallengeStat δ` within `δ`.
- `CommitPredictable β`: no first message has probability above `β`.
The step from these to the forms for each oracle state is `privOfChallengeStatement`
(proved in WP3). Its statistical half needs an injective encoding of the first message in the hash
input (`hashIn s` injective), which the contract requires (`hashIn_inj`).

Definitions and statements only; no proofs.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {H Chal Stmt Wit Commit Proof : Type} [DecidableEq H] [DecidableEq Chal]
  [SampleableType Chal]

/-- **A proof's honest prover**: coins and the random oracle; `none` is `INVALID` after its own
retries. -/
abbrev Prover (H Chal Stmt Wit Proof : Type) :=
  Stmt → Wit → OracleComp (unifSpec + (H →ₒ Chal)) (Option Proof)

/-- **Completeness with abort bound `δ`**, for every oracle function (a plugin hypothesis). -/
def ProverComplete (fs : CompactFS Stmt Proof Commit Chal) (hashIn : Stmt → Commit → H)
    (rel : Stmt → Wit → Prop) (pr : Prover H Chal Stmt Wit Proof) (δ : ℝ≥0∞) : Prop :=
  ∀ s w, rel s w → ∀ f : H → Chal,
    Pr{let r ← simulateQ (fnImpl f) (pr s w)}[r = none] ≤ δ ∧
    ∀ π, some π ∈ support (simulateQ (fnImpl f) (pr s w)) →
      fs.accepts s π (f (hashIn s (fs.firstMsg s π))) = true

/-- At most `n` points of the cache are answered. -/
def CacheSize (σ : Cache H Chal) (n : ℕ) : Prop :=
  ∃ l : List H, l.length ≤ n ∧ ∀ h, (σ h).isSome → h ∈ l

/-- **Perfect privacy for each oracle state**: from every cache, (proof, new cache) has the same
distribution for any two valid witnesses. -/
def PrivPerfect (rel : Stmt → Wit → Prop) (pr : Prover H Chal Stmt Wit Proof) : Prop :=
  ∀ s w w', rel s w → rel s w' → ∀ σ : Cache H Chal,
    (simulateQ roImpl (pr s w)).run σ =ᵈ (simulateQ roImpl (pr s w')).run σ

/-- **Statistical privacy for each oracle state**: within `δ + n·β` from every cache with at most
`n` answered points. -/
def PrivStat (rel : Stmt → Wit → Prop) (pr : Prover H Chal Stmt Wit Proof) (δ β : ℝ≥0∞) :
    Prop :=
  ∀ s w w', rel s w → rel s w' → ∀ (σ : Cache H Chal) (n : ℕ), CacheSize σ n →
    letI : MeasurableSpace (Option Proof × Cache H Chal) := ⊤
    measureETVDist ((simulateQ roImpl (pr s w)).run σ) ((simulateQ roImpl (pr s w')).run σ) ≤
      δ + n * β

/-- **A one-round prover in the contract's form**: VCV-io's identification scheme with aborts,
its number of attempts, and the compact proof of a transcript. -/
structure EntryProver (Stmt Wit Commit St Chal Resp Proof : Type) (rel : Stmt → Wit → Bool)
    where
  ids : IdenSchemeWithAbort Stmt Wit Commit St Chal Resp rel
  tries : ℕ
  toProof : Commit → Chal → Resp → Proof

variable {St Resp : Type} {relB : Stmt → Wit → Bool}

/-- The Fiat–Shamir run with `n` attempts left: commit, query the oracle at `hashIn s a`,
respond; on abort, retry. -/
def EntryProver.fsRun (ep : EntryProver Stmt Wit Commit St Chal Resp Proof relB)
    (hashIn : Stmt → Commit → H) (s : Stmt) (w : Wit) :
    ℕ → OracleComp (unifSpec + (H →ₒ Chal)) (Option Proof)
  | 0 => pure none
  | n + 1 => do
      let (a, st) ← liftComp (ep.ids.commit s w) (unifSpec + (H →ₒ Chal))
      let c ← liftM ((unifSpec + (H →ₒ Chal)).query (.inr (hashIn s a)))
      match ← liftComp (ep.ids.respond s w st c) (unifSpec + (H →ₒ Chal)) with
      | some z => pure (some (ep.toProof a c z))
      | none => ep.fsRun hashIn s w n

/-- The Fiat–Shamir prover of an entry: all its attempts. -/
def EntryProver.prove (ep : EntryProver Stmt Wit Commit St Chal Resp Proof relB)
    (hashIn : Stmt → Commit → H) : Prover H Chal Stmt Wit Proof :=
  fun s w => ep.fsRun hashIn s w ep.tries

/-- One attempt at a fixed challenge `c`: the first message and the response or abort. -/
def EntryProver.attemptAt (ep : EntryProver Stmt Wit Commit St Chal Resp Proof relB)
    (s : Stmt) (w : Wit) (c : Chal) : ProbComp (Commit × Option Resp) := do
  let (a, st) ← ep.ids.commit s w
  let z ← ep.ids.respond s w st c
  pure (a, z)

/-- **Witness indistinguishability for each challenge** (the contract's form, as RP-5). -/
def WIPerChallenge (ep : EntryProver Stmt Wit Commit St Chal Resp Proof relB) : Prop :=
  ∀ s w w', relB s w = true → relB s w' = true → ∀ c,
    ep.attemptAt s w c =ᵈ ep.attemptAt s w' c

/-- Its statistical form: within `δ` for each challenge. -/
def WIPerChallengeStat (ep : EntryProver Stmt Wit Commit St Chal Resp Proof relB) (δ : ℝ≥0∞) :
    Prop :=
  ∀ s w w', relB s w = true → relB s w' = true → ∀ c,
    letI : MeasurableSpace (Commit × Option Resp) := ⊤
    measureETVDist (ep.attemptAt s w c) (ep.attemptAt s w' c) ≤ δ

/-- No first message has probability above `β`. -/
def CommitPredictable (ep : EntryProver Stmt Wit Commit St Chal Resp Proof relB) (β : ℝ≥0∞) :
    Prop :=
  ∀ s w a₀, relB s w = true → Pr{let x ← ep.ids.commit s w}[x.1 = a₀] ≤ β

/-- **From the contract's form to the forms for each oracle state** (proved in WP3): exact
witness indistinguishability for each challenge gives `PrivPerfect`; the statistical form with
predictability `β` gives `PrivStat` with `tries·δ + tries²·β` and `tries·β` (an attempt's hash
input is fresh unless one of the `n + tries` cached points matches it). The statistical half
needs an injective encoding of the first message (`hashIn s` injective, as the contract's
`hashIn_inj`): otherwise cached points can fix challenges that depend on the first message. -/
def privOfChallengeStatement (ep : EntryProver Stmt Wit Commit St Chal Resp Proof relB)
    (hashIn : Stmt → Commit → H) : Prop :=
  (WIPerChallenge ep → PrivPerfect (fun s w => relB s w = true) (ep.prove hashIn)) ∧
  ((∀ s, Function.Injective (hashIn s)) → ∀ δ β, WIPerChallengeStat ep δ →
    CommitPredictable ep β →
    PrivStat (fun s w => relB s w = true) (ep.prove hashIn)
      (ep.tries * δ + ep.tries * ep.tries * β) (ep.tries * β))

end Socket
