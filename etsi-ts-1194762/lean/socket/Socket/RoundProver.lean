-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Honest

/-!
# T0.6 The contract's form for multi-round provers (draft, M3 statement round)

`EntryProver` (`Socket/Prover.lean`) is one round: commit, one challenge, respond or abort. A tree
plugin's prover has `μ` rounds, one hash query each. **`RoundProver`** is its contract form:
- `init s w`: the state after the witness;
- `msg r s w st`: round `r`'s prover message, given as **the transcript so far** (`Pre r`: the
  prover messages of rounds `≤ r` and the challenges of rounds `< r`), and the next state;
- `recv r st c`: round `r`'s challenge enters the state;
- `resp s w st`: after the last round, the response or `none` (abort);
- `tries` attempts, and `toProof`: the compact proof of a transcript and a response.

Its Fiat–Shamir prover (`prove hin`): per attempt, round `r`'s challenge is the oracle's answer
at `hin r s x` for the transcript so far `x`; on abort, retry. `honestExecution`: one attempt
with uniform challenges, returning the transcript and the response (VCV-io's
`honestExecution` for `μ` rounds). `attemptAt s w c`: one attempt at fixed challenges `c`.

Contract properties (**new**, the `μ`-round forms of `WIPerChallenge`, `WIPerChallengeStat`,
`CommitPredictable`):
- `WIPerChallengeT`: for each challenge vector, the messages and the response (or abort) have the
  same distribution for any two valid witnesses; `WIPerChallengeStatT δ`: within `δ`;
- `RoundPredictable β`: for each challenge vector and round `r`, no round-`r` transcript has
  probability above `β r`.

`EntryProver.toRound`: a one-round prover is a `RoundProver 1` (its transcript is the first
message and the challenge), so a mixed layout's pair proofs are covered with `μ = 1`.

Definitions only; no proofs.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

/-- **A `μ`-round prover in the contract's form** (see the module docstring). -/
structure RoundProver (μ : ℕ) (Stmt Wit : Type) (Pre : Fin μ → Type) (Chal Resp Proof : Type)
    where
  St : Type
  init : Stmt → Wit → ProbComp St
  msg : (r : Fin μ) → Stmt → Wit → St → ProbComp (Pre r × St)
  recv : (r : Fin μ) → St → Chal → St
  resp : Stmt → Wit → St → ProbComp (Option Resp)
  tries : ℕ
  toProof : ((r : Fin μ) → Pre r × Chal) → Resp → Proof

namespace RoundProver

variable {H Chal : Type} [DecidableEq H] [SampleableType Chal]
variable {μ : ℕ} {Stmt Wit Resp Proof : Type} {Pre : Fin μ → Type}
  (rp : RoundProver μ Stmt Wit Pre Chal Resp Proof)

/-- One attempt's rounds against the random oracle: round `r`'s challenge is the answer at
`hin r s x`. -/
def fsRounds (hin : (r : Fin μ) → Stmt → Pre r → H) (s : Stmt) (w : Wit) :
    StateT rp.St (OracleComp (unifSpec + (H →ₒ Chal))) ((r : Fin μ) → Pre r × Chal) :=
  seqDep (β := fun r => Pre r × Chal) fun r => StateT.mk fun st => do
    let (x, st') ← liftComp (rp.msg r s w st) (unifSpec + (H →ₒ Chal))
    let c ← liftM ((unifSpec + (H →ₒ Chal)).query (.inr (hin r s x)))
    pure ((x, c), rp.recv r st' c)

/-- The Fiat–Shamir run with `n` attempts left. -/
def fsRun (hin : (r : Fin μ) → Stmt → Pre r → H) (s : Stmt) (w : Wit) :
    ℕ → OracleComp (unifSpec + (H →ₒ Chal)) (Option Proof)
  | 0 => pure none
  | j + 1 => do
      let st ← liftComp (rp.init s w) (unifSpec + (H →ₒ Chal))
      let (tr, st) ← (rp.fsRounds hin s w).run st
      match ← liftComp (rp.resp s w st) (unifSpec + (H →ₒ Chal)) with
      | some z => pure (some (rp.toProof tr z))
      | none => fsRun hin s w j

/-- The Fiat–Shamir prover: all its attempts. -/
def prove (hin : (r : Fin μ) → Stmt → Pre r → H) : Prover H Chal Stmt Wit Proof :=
  fun s w => rp.fsRun hin s w rp.tries

/-- One attempt with uniform challenges: the transcript and the response, or `none`. -/
def honestExecution (s : Stmt) (w : Wit) :
    ProbComp (Option (((r : Fin μ) → Pre r × Chal) × Resp)) := do
  let st ← rp.init s w
  let (tr, st) ← (seqDep (M := StateT rp.St ProbComp) (β := fun r => Pre r × Chal) fun r =>
    StateT.mk fun st => do
      let (x, st') ← rp.msg r s w st
      let c ← $ᵗ Chal
      pure ((x, c), rp.recv r st' c)).run st
  let oz ← rp.resp s w st
  pure (oz.map fun z => (tr, z))

/-- One attempt at fixed challenges `c`: the round messages and the response or abort. -/
def attemptAt (s : Stmt) (w : Wit) (c : Fin μ → Chal) :
    ProbComp (((r : Fin μ) → Pre r) × Option Resp) := do
  let st ← rp.init s w
  let (xs, st) ← (seqDep (M := StateT rp.St ProbComp) (β := Pre) fun r =>
    StateT.mk fun st => do
      let (x, st') ← rp.msg r s w st
      pure (x, rp.recv r st' (c r))).run st
  let oz ← rp.resp s w st
  pure (xs, oz)

/-- **(new) Witness indistinguishability for each challenge vector.** -/
def WIPerChallengeT (relB : Stmt → Wit → Bool) : Prop :=
  ∀ s w w', relB s w = true → relB s w' = true → ∀ c,
    rp.attemptAt s w c =ᵈ rp.attemptAt s w' c

/-- **(new)** Its statistical form: within `δ` for each challenge vector. -/
def WIPerChallengeStatT (relB : Stmt → Wit → Bool) (δ : ℝ≥0∞) : Prop :=
  ∀ s w w', relB s w = true → relB s w' = true → ∀ c,
    letI : MeasurableSpace (((r : Fin μ) → Pre r) × Option Resp) := ⊤
    measureETVDist (rp.attemptAt s w c) (rp.attemptAt s w' c) ≤ δ

/-- **(new)** For each challenge vector and round `r`, no round-`r` transcript has probability
above `β r`. -/
def RoundPredictable (relB : Stmt → Wit → Bool) (β : Fin μ → ℝ≥0∞) : Prop :=
  ∀ s w, relB s w = true → ∀ (c : Fin μ → Chal) (r : Fin μ) (x : Pre r),
    Pr{let y ← rp.attemptAt s w c}[y.1 r = x] ≤ β r

end RoundProver

/-- A one-round prover as a `RoundProver 1`: the transcript is the first message and the
challenge. -/
def EntryProver.toRound {Stmt Wit Commit St Chal Resp Proof : Type} {relB : Stmt → Wit → Bool}
    (ep : EntryProver Stmt Wit Commit St Chal Resp Proof relB) :
    RoundProver 1 Stmt Wit (fun _ => Commit) Chal Resp Proof where
  St := Option St × Option Chal
  init _ _ := pure (none, none)
  msg _ s w _ := (fun x => (x.1, (some x.2, none))) <$> ep.ids.commit s w
  recv _ st c := (st.1, some c)
  resp s w st := match st with
    | (some st, some c) => ep.ids.respond s w st c
    | _ => pure none
  tries := ep.tries
  toProof tr z := ep.toProof (tr 0).1 (tr 0).2 z

end Socket
