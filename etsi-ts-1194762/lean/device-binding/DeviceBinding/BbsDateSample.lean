-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.BbsDateAttempt
import DeviceBinding.PSDatePrivacySlot
import DeviceBinding.G1IssuerSample
import DeviceBinding.G1BbsMixedPrivacy

/-! # Public view of one BBS and DATE attempt

The commitment vector and disclosures belong to the common statement.
We use two independent raw BBS field draws and one uniform mask tuple.
A zero draw aborts before either lookup. Otherwise both lookups are
made, even if the core's response is rejected. The DATE component is
the very same logical verifier used beside the PS credential core.
No encoding or hash idealization beyond these tagged words is inferred. -/

namespace DeviceBinding.BbsDate.Config
open AcceptedTranscript AcceptedTranscript.G2 Star Socket BbsVectorPrivacy
open OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {N L U : ℕ} {Msg : Type}

structure Single (C : Config L N Msg) (U : ℕ) where
  nonce : { n : ByteArray // n.size ≤ 64 }
  digest : BindingDigest
  disclosed : List (Fin L × Msg)
  visible : Fin L → Option BLSScalar
  stmt : Statement BLSScalar BlsG1 BlsG2 U N
  cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1)

namespace Single
variable {C : Config L N Msg} (p : C.Single U)

abbrev BbsReturn (U N : ℕ) := Option (Announcements BlsG1 N) × Option (Masks BLSScalar U N)
abbrev RangeReturn := Agm.Range.Proof BLSScalar BlsG1 × FieldWord
abbrev Table := Cache Addresses FieldWord
abbrev Output (L N : ℕ) (Msg : Type) := Option (Decorated (Packet L N Msg))

def pub : BbsPublic L N U :=
  ⟨C.request p.nonce.val,p.stmt,p.visible,C.issuer.domain⟩

def ds : DateRangePortStatement :=
  ⟨p.stmt.commitments C.date.position,p.digest,
    ⟨octets p.nonce.val,by
      have eq : ∀ a : ByteArray, (octets a).length = a.size := by
        intro a; cases a; simp [octets, ByteArray.size]
      rw [eq]; exact p.nonce.property⟩⟩

def scalarKey (a : Announcements BlsG1 N) : Addresses :=
  (0,bbsPortPayload p.pub.request (p.pub.fields a) (firstPort a))

def rangeKey (d : Agm.Range.Proof BLSScalar BlsG1) : Addresses :=
  (1,C.date.payload p.ds ((C.date.fs C.pg).firstMsg p.ds d))

def op (w : Witness BLSScalar BlsG1 U N) : BLSScalar × BLSScalar :=
  (w.messages (p.stmt.indices C.date.position),w.openings C.date.position)

structure Admitted (w : Witness BLSScalar BlsG1 U N) (x : BLSScalar) : Prop where
  related : Related p.stmt x w
  pedersen : C.pg = p.stmt.pedersen
  lo : C.date.lo ≤ (p.op w).1.val
  hi : (p.op w).1.val ≤ C.date.hi

def pack (a : Announcements BlsG1 N) (z : Masks BLSScalar U N)
    (b : FieldWord) (d : RangeReturn) : Decorated (Packet L N Msg) :=
  (⟨⟨p.pub.fields a,p.nonce⟩,responseProof (scalarAnswer b) z,d.1,p.digest,p.disclosed⟩,
    Prepared.answers b d.2)

def finish (σ : Table) (b : FieldWord) (s : BbsReturn U N) (d : RangeReturn) :
    Output L N Msg × Table :=
  match s.1 with
  | none => (none, σ)
  | some a =>
    (s.2.map (fun z => p.pack a z b d),Function.update
      (Function.update σ (p.scalarKey a) (some b)) (p.rangeKey d.1) (some d.2))

theorem dateRelated (w : Witness BLSScalar BlsG1 U N) (x : BLSScalar) (ok : p.Admitted w x) :
    DateRange.Related (dateModel C.date C.pg p.ds p.cyclic) (dateWitness C.date (p.op w)) := by
  refine dateWitness_related C.date C.pg p.ds p.cyclic _ ?_ ok.lo ok.hi
  change Opens C.pg (p.stmt.commitments C.date.position) (p.op w)
  rw [ok.pedersen]
  exact ok.related.opens _

include p in
theorem allCyclic (a : Nonzero BlsG1) : Function.Bijective (fun r : BLSScalar => r • a.val) := by
  obtain ⟨r,hr⟩ := p.cyclic.surjective a.val
  change r • C.pg.Y1 = a.val at hr
  have rn : r ≠ 0 := fun h => a.property (by rw [← hr,h,zero_smul])
  rw [← hr]
  simpa only [Function.comp_def,Equiv.mulRight₀_apply,mul_smul] using
    p.cyclic.comp (Equiv.mulRight₀ r rn).bijective

noncomputable def ideal (w : Witness BLSScalar BlsG1 U N) (σ : Table) :
    ProbComp (Output L N Msg × Table) := do
  let b ← $ᵗ FieldWord
  let s ← rawAttemptAt p.stmt w (scalarAnswer b)
  let d ← PSDate.Privacy.date C.date C.pg p.ds p.cyclic (p.op w)
  pure (p.finish σ b s d)

noncomputable def simulator (t : IssuerSample BlsG1) (σ : Table) :
    ProbComp (Output L N Msg × Table) := do
  let b ← $ᵗ FieldWord
  let s ← rawSampleSim p.stmt t (scalarAnswer b)
  let d ← PSDate.Privacy.dateSimulator C.date C.pg p.ds p.cyclic
  pure (p.finish σ b s d)

theorem ideal_simulation (w : Witness BLSScalar BlsG1 U N) (x : BLSScalar)
    (ok : p.Admitted w x) (t : IssuerSample BlsG1) (ht : t.Valid x) (σ : Table) :
    p.ideal w σ =ᵈ p.simulator t σ := by
  unfold ideal simulator
  refine EvalDistEq.rfl.bind fun b => ?_
  have hs := rawAttemptAt_sim p.stmt w t.U x (scalarAnswer b) ok.related p.allCyclic
  rw [← rawSampleSim_same_base p.stmt t x _ ht] at hs
  refine hs.bind fun s => ?_
  exact (PSDate.Privacy.date_law C.date C.pg p.ds p.cyclic _ (p.dateRelated w x ok)).bind_left _

end Single
end DeviceBinding.BbsDate.Config
