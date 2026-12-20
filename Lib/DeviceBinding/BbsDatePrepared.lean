-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsDatePublic
import DeviceBinding.G2BbsCore
import DeviceBinding.G2DateSlot

/-! # The honest DATE opening comes from the same BBS witness

The fixed part of the arrangement is given before either scalar word.
The two proof fields of the template are overwritten, never read.
This concerns a typed input and a valid response, not the chance of
finding a response within a prescribed number of retries. -/

namespace DeviceBinding.BbsDate.Config
open AcceptedTranscript AcceptedTranscript.G2 Star Socket BbsVectorPrivacy
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {N L U : ℕ} {Msg : Type} (C : Config L N Msg)

structure Prepared (U : ℕ) where
  packet : Packet L N Msg
  checks : C.Checks packet
  stmt : Statement BLSScalar BlsG1 BlsG2 U N
  layout : BbsLayout (C.request packet.statement.nonce.val) packet.statement.fields stmt
  bp : C.setup.bp2 = stmt.bp₂
  pk : C.issuer.point = stmt.pk
  holder : Witness BLSScalar BlsG1 U N
  issued : ∃ x, Related stmt x holder
  r : Nonzero BLSScalar × Nonzero BLSScalar
  mask : Masks BLSScalar U N
  A : packet.statement.fields.Abar = (first stmt holder r mask).Abar
  B : packet.statement.fields.Bbar = (first stmt holder r mask).Bbar
  D : packet.statement.fields.D = (first stmt holder r mask).D
  lower : C.date.lo ≤ (holder.messages (stmt.indices C.date.position)).val
  upper : (holder.messages (stmt.indices C.date.position)).val ≤ C.date.hi
  cyclic : Function.Bijective (fun t : BLSScalar => t • C.pg.Y1)
  tape : DateRange.Tape BLSScalar (Socket.BbsDate.Profile.intervalLast (dateWidth C.date))

namespace Prepared
variable {C} (w : C.Prepared U)

def opening : BLSScalar × BLSScalar :=
  (w.holder.messages (w.stmt.indices C.date.position),w.holder.openings C.date.position)

theorem atIndex :
    C.indexes C.date.position = w.layout.hidden (w.stmt.indices C.date.position) ∧
    Opens C.pg (C.dateView w.packet).commitment w.opening := by
  refine ⟨w.layout.committed C.date.position,?_⟩
  have pg : C.pg = w.stmt.pedersen := w.layout.pedersen
  change Opens C.pg (w.packet.statement.fields.commitments C.date.position)
    (w.holder.messages (w.stmt.indices C.date.position),w.holder.openings C.date.position)
  rw [pg,w.layout.commitments]
  obtain ⟨_,rel⟩ := w.issued
  exact rel.opens C.date.position

theorem dateRelated : DateRange.Related (dateModel C.date C.pg (C.dateView w.packet) w.cyclic)
    (dateWitness C.date w.opening) :=
  dateWitness_related C.date C.pg _ w.cyclic w.opening w.atIndex.2 w.lower w.upper

def reply (a : Fin 2 → FieldWord) : Packet L N Msg :=
  { w.packet with
    bbs := responseProof (scalarAnswer (a 0)) (respond w.holder w.r (scalarAnswer (a 0)) w.mask)
    dateProof := dateProof C.date C.pg (C.dateView w.packet) w.cyclic w.opening w.tape (scalarAnswer (a 1)) }

def Valid (a : Fin 2 → FieldWord) : Prop :=
  ValidResponse w.stmt (first w.stmt w.holder w.r w.mask)
    (scalarAnswer (a 0)) (respond w.holder w.r (scalarAnswer (a 0)) w.mask)

theorem dateAccepts (a : Fin 2 → FieldWord) :
    (C.date.fs C.pg).accepts (C.dateView (w.reply a)) (w.reply a).dateProof (bbsScalarView (a 1)) = true :=
  dateProof_accepts C.date C.pg _ w.cyclic w.opening w.tape w.dateRelated (a 1)

end Prepared
end DeviceBinding.BbsDate.Config
