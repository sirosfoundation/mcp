-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2DateSlot

/-! The common DATE prover call. Its inputs do not mention any credential type.
The opening and tape are private. Only the statement and proof go on the packet. -/

namespace DeviceBinding.SharpDate
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

abbrev Tape {N : ℕ} (d : DateRangePortConfig N) :=
  DateRange.Tape BLSScalar (Socket.BbsDate.Profile.intervalLast (dateWidth d))

abbrev DateProof := Agm.Range.Proof BLSScalar BlsG1

variable {N : ℕ} (d : DateRangePortConfig N) (pg : PedGens BlsG1)
  (s : DateRangePortStatement) (cyclic : Function.Bijective (fun r : BLSScalar => r • pg.Y1))
  (op : BLSScalar × BLSScalar) (t : Tape d)

def dateKey : ByteArray :=
  d.payload s (portDateFirst d
    (DateRange.first (dateModel d pg s cyclic) (dateWitness d op) t))

def produce (reply : FieldWord) : DateProof :=
  dateProof d pg s cyclic op t (scalarAnswer reply)

def readKey (p : DateProof) : ByteArray :=
  d.payload s ((d.fs pg).firstMsg s p)

def verifyDate (H : ByteArray → FieldWord) (p : DateProof) : Bool :=
  (d.fs pg).accepts s p (bbsScalarView (H (readKey d pg s p)))

def presentDate (H : ByteArray → FieldWord) : DateProof :=
  produce d pg s cyclic op t (H (dateKey d pg s cyclic op t))

theorem date_readback (a : FieldWord) :
    readKey d pg s (produce d pg s cyclic op t a) = dateKey d pg s cyclic op t :=
  congrArg (d.payload s) (dateProof_first d pg s cyclic op t (scalarAnswer a))

theorem date_accepts (H : ByteArray → FieldWord)
    (link : Opens pg s.commitment op) (lo : d.lo ≤ op.1.val) (hi : op.1.val ≤ d.hi) :
    verifyDate d pg s H (presentDate d pg s cyclic op t H) = true := by
  unfold verifyDate presentDate
  rw [date_readback]
  exact dateProof_accepts d pg s cyclic op t
    (dateWitness_related d pg s cyclic op link lo hi) _

end DeviceBinding.SharpDate
