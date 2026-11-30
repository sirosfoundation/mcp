-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Honest

/-!
# S0.15 S1, completeness: statement

**(S1) `s1Statement`** (top): for every oracle function `f`, an honest presentation of a valid
credential is accepted with probability at least `1 − Σ_i δ_i`, where `δ_i` is proof `i`'s stated
abort probability after its own retries (`ProverComplete`).

Hypotheses:
- every proof's completeness with its abort bound (core and plugins; the core's from CD-9 and the
  four attempts of `bbs_proof`, A.7.1.11);
- `AssembleOK` (EV-C, a matching statement);
- the credential is valid for the request (`Honest.Valid`: every relation holds, for example the
  date in range, an honest device).

The bound holds for every oracle function, so also in the random-oracle model. It is a lower
bound: the exact probability is a product over the proofs.

Definitions and statements only; no proofs.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
  {S : StarSetting m Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [SampleableType Chal]

/-- **(S1) Completeness** (top; see the module docstring). -/
def s1Statement (h : Honest S) (δ : Fin m → ℝ≥0∞) : Prop :=
  (∀ i, ProverComplete (S.fs i) (S.hashIn i) (h.rel i) (h.prover i) (δ i)) → h.AssembleOK →
  ∀ (req : h.Req) (cred : h.Cred), h.Valid req cred → ∀ f : H → Chal,
    1 - ∑ i, δ i ≤ Pr{let r ← simulateQ (fnImpl f) (h.present req cred)}[
      ∃ o, r = some o ∧ S.accepts o (fun i => f (S.hashOf i o)) = true]

end Socket
