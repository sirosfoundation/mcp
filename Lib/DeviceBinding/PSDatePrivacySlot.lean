-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2DateSlot
import Socket.Credential.PSSimulation

/-! # DATE on a fresh scalar word

Use the existing DATE transcript bijection and verifier readback.
Both sides output the ACTUAL proof type and the full scalar word.
This statement uses uniform field tapes. It does not replace the
separate sampler bounds for wide-byte draws in the registered wallet. -/

namespace DeviceBinding.PSDate.Privacy

open Star Socket Socket.Credential AcceptedTranscript AcceptedTranscript.G2 OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1300000

variable {N : ℕ} (cfg : DateRangePortConfig N) (pg : PedGens BlsG1)
    (s : DateRangePortStatement) (cyclic : Function.Bijective (fun r : BLSScalar => r • pg.Y1))

abbrev Board := DateRange.Tape BLSScalar (Socket.BbsDate.Profile.intervalLast (dateWidth cfg))
abbrev RawDate := Agm.Range.Proof BLSScalar BlsG1

def date (op : BLSScalar × BLSScalar) : ProbComp (RawDate × FieldWord) := do
  let tape ← $ᵗ Board cfg
  let w ← $ᵗ FieldWord
  pure (dateProof cfg pg s cyclic op tape (scalarAnswer w),w)

def fakeDate (c : BLSScalar) (t : Board cfg) : RawDate :=
  let m := dateModel cfg pg s cyclic
  let digits := DateRange.fillLast m.bases m.Cprime (fun i => t.1 i • pg.Y1)
  ⟨c,List.ofFn fun i => (digits i,t.2 i)⟩

def dateSimulator : ProbComp (RawDate × FieldWord) := do
  let w ← $ᵗ FieldWord
  let tape ← $ᵗ Board cfg
  pure (fakeDate cfg pg s cyclic (scalarAnswer w) tape,w)

theorem date_law (op : BLSScalar × BLSScalar)
    (rel : DateRange.Related (dateModel cfg pg s cyclic) (dateWitness cfg op)) :
    date cfg pg s cyclic op =ᵈ dateSimulator cfg pg s cyclic := by
  let m := dateModel cfg pg s cyclic
  let a := dateWitness cfg op
  let toPublic : Board cfg ≃ DateRange.Transcript BLSScalar BlsG1
      (Socket.BbsDate.Profile.intervalLast (dateWidth cfg)) :=
    Equiv.prodCongr (Equiv.piCongrRight fun _ => Equiv.ofBijective _ cyclic) (Equiv.refl _)
  unfold date dateSimulator
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  apply EvalDistEq.bind_right
  intro w
  let c := scalarAnswer w
  let f := (DateRange.transcriptEquiv m a c).trans toPublic.symm
  refine EvalDistEq.trans ?_ (PS.uniform_bind f (fun t => pure (fakeDate cfg pg s cyclic c t,w)))
  apply EvalDistEq.bind_right
  intro t
  have observed := congrArg (DateRange.observe m c)
    (show toPublic (f t) = DateRange.transcriptEquiv m a c t from toPublic.apply_symm_apply _)
  have both := observed.trans (DateRange.observe_transcriptEquiv m a rel c t)
  have points : DateRange.fillLast m.bases m.Cprime (fun j => (f t).1 j • pg.Y1) =
      DateRange.digitCommitments m a t.1 := congrArg (fun z => z.1.D) both
  have replies : (f t).2 = DateRange.respond m a t c := Option.some.inj (congrArg Prod.snd both)
  have E : fakeDate cfg pg s cyclic c (f t) = dateProof cfg pg s cyclic op t c := by
    change Agm.Range.Proof.mk c (List.ofFn fun i =>
      (DateRange.fillLast m.bases m.Cprime (fun j => (f t).1 j • pg.Y1) i,(f t).2 i)) = _
    rw [points,replies]
    rfl
  rw [E]

end DeviceBinding.PSDate.Privacy
