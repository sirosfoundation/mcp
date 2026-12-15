-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePmFamily
import DeviceBinding.PolynomialPseudonymPort

/-! # PS with two installed, potentially overlapping, scalar plugins

DATE has the first plugin tag. The polynomial pseudonym has the
second. Its commitments are projected in coefficient order. Both
statements use the original packet and its common public context. -/

namespace DeviceBinding.PSDatePm

open Star Socket Socket.Credential AcceptedTranscript

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

structure Config (L N D k : ℕ) (Msg : Type) extends PSDate.Config L N D Msg where
  pm : PolynomialPseudonymPortConfig N k
  uniqueSeeds : (List.ofFn pm.positions).Nodup
  seedRule : ∀ M, admits M → ∀ j, encode (M (pos (pm.positions j))) ≠ 0

structure Packet (L N D k : ℕ) (Msg : Type) extends PSDate.Packet L N D Msg where
  nym : BlsG1
  pmProof : Pseudonym.Proof BLSScalar k

abbrev Address (GT : Type) (L N D : ℕ) := Family.Addresses GT L N D 2

namespace Config

variable {L N D k : ℕ} {Msg : Type} (C : Config L N D k Msg)
local notation "Output" => Packet L N D k Msg
local notation "Decor" => Family.Decorated 2 Output

def coreView (o : Output) := C.toConfig.coreView o.toPacket
def dateView (o : Output) := C.toConfig.dateView o.toPacket
def pmView (o : Output) : PolynomialPseudonymPortStatement k :=
  ⟨o.commitments ∘ C.pm.positions,o.nym,o.digest,o.nonce⟩

def datePort := C.date.verifierPort C.pg C.dateView (fun o => o.dateProof)

noncomputable def pmPort := C.pm.verifierPort C.pg C.pmView Packet.pmProof

noncomputable def ports : Fin 2 → ScalarVerifierPort Output :=
  Fin.cases C.datePort (fun _ => C.pmPort)

noncomputable def plugins : (i : Fin 2) → ScalarPluginPort (C.ports i) C.pg := by
  intro i
  cases i using Fin.cases with
  | zero => exact C.date.pluginPort C.pg C.dateView (fun o => o.dateProof)
  | succ _ => exact C.pm.pluginPort C.pg C.pmView Packet.pmProof

noncomputable def family : Family L N D 2 Msg Output where
  pg := C.pg
  base := C.base
  encode := C.encode
  admits := C.admits
  ok _ := true
  statement := C.coreView
  auth o := o.auth
  visible o := o.disclosed
  linked _ _ := rfl
  port := C.ports
  localProof := C.plugins

theorem sameCommitment (o : Output) (j : Fin k)
    (overlap : C.date.position = C.pm.positions j) :
    (C.dateView o).commitment = (C.pmView o).commitments j :=
  congrArg o.commitments overlap

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

noncomputable abbrev setting := C.family.setting e
noncomputable abbrev pair := C.family.pair e

theorem mult : HashMult (C.setting e) 1 := C.family.mult e

end Config

end DeviceBinding.PSDatePm
