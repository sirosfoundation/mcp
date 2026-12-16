-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TaggedAttempt
import DeviceBinding.PSDatePrivacySlot

/-! # The common DATE role

Only the embedding of the native DATE payload varies across address
spaces. The verifier, prover, full challenge word and simulator are fixed.
The component sees one selected commitment and its actual opening. -/
namespace DeviceBinding.TaggedDate
open Star Socket Credential AcceptedTranscript AcceptedTranscript.G2
open OracleComp OracleSpec PSDate.Privacy
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

variable {N : ℕ} {H : Type}
    (cfg : DateRangePortConfig N) (pg : PedGens BlsG1) (s : DateRangePortStatement)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • pg.Y1))
    (op : BLSScalar × BLSScalar) (tag : ByteArray → H)

abbrev View := RawDate × FieldWord

def role : Tagged.Role (Board cfg) View H FieldWord where
  tape := $ᵗ Board cfg
  ask t := some (tag (cfg.payload s (portDateFirst cfg
    (DateRange.first (dateModel cfg pg s cyclic) (dateWitness cfg op) t))))
  answer t b := (dateProof cfg pg s cyclic op t (scalarAnswer b),b)
  cell d := some (tag (cfg.payload s ((cfg.fs pg).firstMsg s d.1)),d.2)

theorem readback : (role cfg pg s cyclic op tag).Readback := by
  intro t b
  exact congrArg (fun x => some (tag (cfg.payload s x),b))
    (dateProof_first cfg pg s cyclic op t (scalarAnswer b))

theorem simulation (rel : DateRange.Related (dateModel cfg pg s cyclic) (dateWitness cfg op)) :
    (role cfg pg s cyclic op tag).fresh =ᵈ dateSimulator cfg pg s cyclic :=
  date_law cfg pg s cyclic op rel

end DeviceBinding.TaggedDate
