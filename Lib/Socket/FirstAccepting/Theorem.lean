-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.FirstAccepting.Success
import Socket.FirstAccepting.Lift

/-! # First-accepting extraction with a shared original presentation -/

open OracleComp OracleSpec
namespace Socket.FirstAccepting
open Star

variable {Chal : Type} [DecidableEq Chal] [Fintype Chal] [SampleableType Chal]

/-- Joint success, unconditional run count and original-run evidence on every fixed table. -/
theorem firstAcceptingTable : tableStatement (Chal := Chal) :=
  table_of_success fun _ _ d ℓ _ T acc idx ver compat W =>
    tableSuccess T acc idx ver compat W d ℓ

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Out : Type}
    [DecidableEq H] [Inhabited Chal]
    (S : StarSetting m Stmt Proof Commit H Chal Out) (κ : (i : Fin m) → PairSlot Chal)

/-- The bounds hold for every table realizable by the prover's fixed randomness. -/
theorem firstAcceptingReplay (d ℓ : ℕ) : replayStatement S κ d ℓ :=
  replay_of_table S κ firstAcceptingTable d ℓ

/-- The same black-box extractor satisfies both bounds in the original prover experiment. -/
theorem firstAcceptingPair (d ℓ : ℕ) : pairStatement S κ d ℓ :=
  pair_of_table S κ firstAcceptingTable d ℓ

end Socket.FirstAccepting
