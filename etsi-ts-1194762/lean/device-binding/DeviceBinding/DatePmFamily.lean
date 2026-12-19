-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DatePmProjection
import Socket.Credential.FamilyNative

/-! One certificate for two native readers. No credential type, issuer
relation or signing game is an input to this module. -/

namespace DeviceBinding.DatePm
open Socket Star AcceptedTranscript Socket.Credential.Blocks
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {N k : ℕ} (d : DateRangePortConfig N) (pm : PolynomialPseudonymPortConfig N k)
    (pg : PedGens BlsG1)

abbrev Date := Agm.Range.Proof BLSScalar BlsG1
abbrev Nym (k : ℕ) := Pseudonym.Proof BLSScalar k
abbrev PairProof (k : ℕ) := Date × Nym k
abbrev Statements (k : ℕ) : Fin 2 → Type :=
  Fin.cases DateRangePortStatement (fun _ => PolynomialPseudonymPortStatement k)
def interpretations : (i : Fin 2) → Meaning BLSScalar BlsG1 (Statements k i) :=
  Fin.cases (d.meaning pg) (fun _ => pm.meaning)
def view (q : Input N) : (i : Fin 2) → Statements k i :=
  Fin.cases (q.date d) (fun _ => q.pm pm)
def evidence (q : Input N) (a b : PairProof k) : Prop :=
  (d.fs pg).TranscriptPair (q.date d) a.1 b.1 ∧
  (pm.fs pg).TranscriptPair (q.pm pm) a.2 b.2
def recover (q : Input N) (a b : PairProof k) :
    ∀ i, (interpretations d pm pg i).Result :=
  Fin.cases (d.extract pg (q.date d) a.1 b.1)
    (fun _ => pm.extract (q.pm pm) a.2 b.2)

/-- The first proofs are those carried by the original. Only the siblings
belong to the replay output. -/
def certificate : Native pg (Statements k) (interpretations d pm pg)
    (Input N × PairProof k) (PairProof k) where
  view q := view d pm q.1
  read q b := recover d pm pg q.1 q.2 b
  evidence q b := evidence d pm pg q.1 q.2 b
  sound := by
    intro q b h i
    fin_cases i
    · exact d.sound pg h.1
    · exact pm.sound pg h.2

theorem certified (q : Input N) (a b : PairProof k) (h : evidence d pm pg q a b) :
    ∀ i, (interpretations d pm pg i).Holds pg (view d pm q i)
      (recover d pm pg q a b i) :=
  (certificate d pm pg).sound (q,a) b h

/-- A configuration reading the same slot twice preserves the exact
commitment. A disjoint configuration reads different signed coordinates. -/
theorem distinct {L : ℕ} (pos : Fin N → Fin L) (inj : Function.Injective pos)
    (apart : ∀ i, d.position ≠ pm.positions i) (i : Fin k) :
    pos d.position ≠ pos (pm.positions i) :=
  fun eq => apart i (inj eq)

end DeviceBinding.DatePm
