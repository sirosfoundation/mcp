-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DatePmFamily
import DeviceBinding.BbsDatePair

/-! One native scalar-word obligation at either of the two ports.
Quantitative Pair installations require this finer interface even when
the other sibling has not yet been obtained. -/

namespace DeviceBinding.DatePm
open Socket Star AcceptedTranscript Socket.Credential.Blocks
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {N k : ℕ} (d : DateRangePortConfig N) (pm : PolynomialPseudonymPortConfig N k)
    (pg : PedGens BlsG1)

abbrev LocalProof (k : ℕ) : Fin 2 → Type := Fin.cases Date (fun _ => Nym k)
abbrev LocalFirst : Fin 2 → Type :=
  Fin.cases (DateRangePortFirst d.digitCount) (fun _ => Pseudonym.First BlsG1 k)
noncomputable def method :
    (i : Fin 2) → CompactFS (Statements k i) (LocalProof k i) (LocalFirst d (k := k) i) Nat :=
  Fin.cases (d.fs pg) (fun _ => pm.fs pg)
def readOne (i : Fin 2) : Statements k i → LocalProof k i → LocalProof k i →
    (interpretations d pm pg i).Result :=
  Fin.cases (d.extract pg) (fun _ => pm.extract) i

theorem member (i : Fin 2) (s : Statements k i)
    (a b : LocalProof k i × FieldWord)
    (ok : CompatPair (compactScalarWordFS (method d pm pg i))
      (slot1 bbsScalarView BbsDate.ell) s a b) :
    (interpretations d pm pg i).Holds pg s (readOne d pm pg i s a.1 b.1) := by
  have pair := compactScalarWordFS_transcriptPair (method d pm pg i) s a b ok
  fin_cases i
  · exact d.sound pg pair
  · exact pm.sound pg pair

/-- The per-member endpoint and the joint endpoint return the same
objects at the two original local statements. -/
theorem member_readers (q : Input N) (a b : PairProof k) :
    readOne d pm pg 0 (q.date d) a.1 b.1 = recover d pm pg q a b 0 ∧
    readOne d pm pg 1 (q.pm pm) a.2 b.2 = recover d pm pg q a b 1 :=
  ⟨rfl,rfl⟩

end DeviceBinding.DatePm
