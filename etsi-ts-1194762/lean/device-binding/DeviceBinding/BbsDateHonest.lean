-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.BbsDatePrepared

/-! # Acceptance on the original two scalar cells

The holder obtains the addresses from announcements before reading either
reply. The verifier obtains its addresses from the final responses.
The DATE condition is inherited from the prepared BBS witness.
BBS rejection remains explicit, even at an initially populated table. -/

namespace DeviceBinding.BbsDate.Config
open AcceptedTranscript AcceptedTranscript.G2 Star Socket BbsVectorPrivacy
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace Prepared
variable {N L U : ℕ} {Msg GT : Type} {C : Config L N Msg} (w : C.Prepared U)
  [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (pair : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
local notation "s" => w.packet.statement
local notation "req" => C.request w.packet.statement.nonce.val
local notation "S" => setting (C.ports pair) C.check

def queries : Fin 2 → Addresses :=
  Fin.cases (0,bbsPortPayload req (s).fields (firstPort (first w.stmt w.holder w.r w.mask)))
    (fun _ => (1,C.date.payload (C.dateView w.packet) (portDateFirst C.date
      (DateRange.first (dateModel C.date C.pg (C.dateView w.packet) w.cyclic)
         (dateWitness C.date w.opening) w.tape))))

theorem coreAccepts (a : Fin 2 → FieldWord) (h : w.Valid a) :
    (bbsPortFs req (C.pairing pair)).accepts (s).fields (w.reply a).bbs (bbsScalarView (a 0)) = true ∧
    bbsPortPayload req (s).fields (bbsPortFirstMsg req (s).fields (w.reply a).bbs) = (w.queries 0).2 := by
  obtain ⟨x,rel⟩ := w.issued
  rw [← scalarAnswer_val]
  exact honestCoreAccepts (C.pairing pair) w.layout w.bp w.pk w.holder x rel w.r
    (scalarAnswer (a 0)) w.mask w.A w.B w.D h

theorem readback (a : Fin 2 → FieldWord) (h : w.Valid a) (i : Fin 2) :
    (S).hashOf i (w.reply a,a) = w.queries i := by
  fin_cases i
  · exact Prod.ext rfl (w.coreAccepts pair a h).2
  · exact congrArg (fun v => ((1 : Fin 2), C.date.payload (C.dateView w.packet) v))
      (dateProof_first C.date C.pg _ w.cyclic w.opening w.tape (scalarAnswer (a 1)))

theorem passes (a : Fin 2 → FieldWord) (h : w.Valid a) :
    (S).accepts (w.reply a,a) a = true := by
  rw [StarSetting.accepts,Bool.and_eq_true]
  refine ⟨(C.check_iff _).mpr w.checks,List.all_eq_true.mpr (fun i _ => ?_)⟩
  fin_cases i
  · exact (compactScalarWordFS_accepts (bbsPortFs req (C.pairing pair)) (s).fields
      (w.reply a).bbs (a 0)).trans (w.coreAccepts pair a h).1
  · exact (compactScalarWordFS_accepts (C.date.fs C.pg) (C.dateView (w.reply a))
      (w.reply a).dateProof (a 1)).trans (w.dateAccepts a)

open Classical in
noncomputable def wallet (oracle : Addresses → FieldWord) : Option (Decorated (Packet L N Msg)) :=
  let a := oracle ∘ w.queries
  if w.Valid a then some (w.reply a,a) else none

theorem complete (oracle : Addresses → FieldWord) (o : Decorated (Packet L N Msg))
    (ok : w.wallet oracle = some o) :
    (S).accepts o (fun i => oracle ((S).hashOf i o)) = true := by
  let a := oracle ∘ w.queries
  simp only [wallet] at ok
  split at ok
  next v =>
    cases Option.some.inj ok
    have e : (fun i => oracle ((S).hashOf i (w.reply a,a))) = a :=
      funext fun i => congrArg oracle (w.readback pair a v i)
    exact (congrArg ((S).accepts (w.reply a,a)) e).trans (w.passes pair a v)
  next => contradiction

end Prepared
end DeviceBinding.BbsDate.Config
