-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TaggedFamilyCompleteness
import Socket.Credential.TaggedFamilyPrivacy

/-! # One observation for honest acceptance and public simulation

The same public verifier runs after each wallet. The observer retains
the original output, the cache before verification, the actual decision
and the final cache. No acceptance or readback property is imposed on
arbitrary simulated packets.
-/

namespace Socket.Credential.TaggedFamily
open OracleComp OracleSpec ENNReal Star
open Tagged (Role)

theorem joint {n : ℕ} {H R O : Type} {T A Stmt Proof First : Fin n → Type}
    [DecidableEq H] [SampleableType R] [DecidableEq R]
    (S : StarSetting n Stmt Proof First H R O) (σ : Cache H R)
    (extract : ∀ i, A i → Option (Stmt i × Proof i))
    (pack : (∀ i, A i) → Option O) (roles : ∀ i, Role (T i) (A i) H R)
    (models : ∀ i, ProbComp (A i)) (δ ε : Fin n → ℝ≥0∞)
    (check : LocalChecks S extract roles) (wiring : Faithful S extract pack)
    (combine : Releases extract pack)
    (honest : ∀ i, fee extract roles σ i ≤ δ i)
    (read : ∀ i, (roles i).Readback) (sep : Apart roles)
    (clear : ∀ i, (roles i).Clear σ)
    (privateView : ∀ i, Session.tv (roles i).fresh (models i) ≤ ε i) :
    Pr{let z ← recorded S (play σ pack roles)}[z.2.1 ≠ some true] ≤ ∑ i, δ i ∧
    Session.tv (recorded S (play σ pack roles))
      (recorded S (simulate σ pack (fun i => (roles i).cell) models)) ≤ ∑ i, ε i := by
  refine ⟨completeness extract pack roles σ S check wiring combine δ honest,?_⟩
  exact (Session.postprocess _ _ (fun z => do
    let decision ← replay S z
    pure (z,decision))).trans (local_bound roles σ pack read sep clear models ε privateView)

end Socket.Credential.TaggedFamily
