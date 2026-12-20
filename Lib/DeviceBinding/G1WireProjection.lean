-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1RegisteredPreparation
import DeviceBinding.G1FourHybrid

/-! # The registered bytes, abort and complete oracle table observed together -/

namespace DeviceBinding.AcceptedTranscript.G1

open G9 CanonicalFourSlot G2 Socket OracleComp OracleSpec ENNReal MeasureTheory

variable {L N U k limbs : Nat} {base : BbsEphRequest limbs N L}
variable {date : DateRangePortConfig N} {pm : PolynomialPseudonymPortConfig N k}
variable (ctx : RegisteredFrameContext base date pm)

abbrev Transcript (L N k n : Nat) := BbsStageOutput L N × Agm.Range.Proof BLSScalar BlsG1 ×
  Pseudonym.Proof BLSScalar k × SharedBitLocalPrivacy.View BlsG1 TomPoint n

abbrev MixedTable (n : Nat) (cfg : TransferConfig) :=
  Cache Key (FieldWord × DeviceAnswer .sharedBit n cfg.reps cfg.bc)

abbrev WireObservation (limbs : Nat) (cfg : TransferConfig) :=
  Option (Octets × ByteArray) × MixedTable limbs cfg

/-- Count transport only renames the index type of the stored oracle table.
Every queried address and its full raw answer remain observable. -/
def wireProjection (nym : BlsG1) {n : Nat} (count : n = limbs) :
    Option (Transcript L N k n) × MixedTable n base.transfer → WireObservation limbs base.transfer := by
  subst n
  exact fun z => (z.1.bind (framePublic ctx nym),z.2)

theorem project_tv {A B : Type} (f : A → B) (p q : ProbComp A) :
    viewDistance (f <$> p) (f <$> q) ≤ viewDistance p q := by
  let : MeasurableSpace A := ⊤
  let : MeasurableSpace B := ⊤
  exact measureETVDist_map_le _ _ _ Measurable.of_discrete

end DeviceBinding.AcceptedTranscript.G1
