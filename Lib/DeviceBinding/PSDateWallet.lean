-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDateSound
import DeviceBinding.G2DateSlot

/-! # An honest PS and DATE presentation

One authenticated vector, one nonzero PS rerandomizer, one shared
opening tape, a PS mask and an ordinary DATE tape. No issuer secret
enters the wallet. Both logical addresses are formed before either
reply is used. Completeness is pointwise in all these tapes and the
whole logical hash function. No external framing is asserted. -/

namespace DeviceBinding.PSDate

open Star Socket Socket.Credential AcceptedTranscript AcceptedTranscript.G2

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {L N D : ℕ} {Msg GT : Type}

structure Holder (L : ℕ) (Msg : Type) where
  key : PS.Public BlsG2 L
  record : Fin L → Msg
  signature : PS.Signature BlsG1

namespace Config

variable (C : Config L N D Msg)

structure Tape where
  opening : Fin N → BLSScalar
  rerand : BLSScalarˣ
  offset : BLSScalar
  mask : PS.Secrets BLSScalar L N
  date : DateRange.Tape BLSScalar (Socket.BbsDate.Profile.intervalLast (dateWidth C.date))

variable (w : Holder L Msg) (nonce : PluginNonce) (digest : BindingDigest)
  (tape : C.Tape)

def fullVector := C.encode ∘ w.record

def coreStatement : Core L N D :=
  ⟨w.key,(C.context,digest,nonce),C.pos,
    PS.commitments C.pg C.pos (C.fullVector w) tape.opening,C.rev,C.fullVector w ∘ C.rev⟩

def dateStatement : DateRangePortStatement :=
  ⟨(C.coreStatement w nonce digest tape).commitments C.date.position,digest,nonce⟩

def openingAtDate :=
  (C.fullVector w (C.pos C.date.position),tape.opening C.date.position)

variable [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))

structure Valid : Prop where
  issued : PS.verify e C.base w.key (C.fullVector w) w.signature
  lower : C.date.lo ≤ (C.fullVector w (C.pos C.date.position)).val
  upper : (C.fullVector w (C.pos C.date.position)).val ≤ C.date.hi

def queries : Fin 2 → Address GT L N D :=
  let c := C.coreStatement w nonce digest tape
  let d := C.dateStatement w nonce digest tape
  Fin.cases (.inl (c,PS.announcement e C.base C.pg c
    (PS.blind w.signature (tape.rerand : BLSScalar) tape.offset) tape.mask))
    (fun _ => .inr (C.date.payload d (portDateFirst C.date
      (DateRange.first (dateModel C.date C.pg d cyclic)
        (dateWitness C.date (C.openingAtDate w tape)) tape.date))))

def answer (ω : Fin 2 → FieldWord) : BbsDate.Decorated (Packet L N D Msg) :=
  let c := C.coreStatement w nonce digest tape
  let d := C.dateStatement w nonce digest tape
  (⟨w.key,c.commitments,w.record ∘ C.rev,digest,nonce,
      PS.respond (PS.blind w.signature (tape.rerand : BLSScalar) tape.offset)
        tape.mask (C.fullVector w,tape.offset,tape.opening) (scalarAnswer (ω 0)),
      dateProof C.date C.pg d cyclic (C.openingAtDate w tape) tape.date (scalarAnswer (ω 1))⟩,ω)

theorem readback (ok : C.Valid w e) (ω : Fin 2 → FieldWord) (i : Fin 2) :
    (C.setting e).hashOf i (C.answer w nonce digest tape cyclic ω) =
      C.queries w nonce digest tape e cyclic i := by
  fin_cases i
  · have access : PS.Admitted e C.base C.pg (C.coreStatement w nonce digest tape)
        w.signature (C.fullVector w) tape.opening := ⟨ok.issued,rfl,rfl⟩
    exact congrArg (fun h => Sum.inl (C.coreStatement w nonce digest tape,h))
      (PS.agreed_first e _ _ _ tape.offset tape.mask access tape.rerand.ne_zero (scalarAnswer (ω 0)))
  · let d := C.dateStatement w nonce digest tape
    exact congrArg (fun h => Sum.inr (C.date.payload d h))
      (dateProof_first C.date C.pg d cyclic (C.openingAtDate w tape) tape.date (scalarAnswer (ω 1)))

theorem passes (ok : C.Valid w e) (ω : Fin 2 → FieldWord) :
    (C.setting e).accepts (C.answer w nonce digest tape cyclic ω) ω = true := by
  rw [StarSetting.accepts,Bool.and_eq_true]
  refine ⟨rfl,List.all_eq_true.mpr (fun i _ => ?_)⟩
  fin_cases i
  · let c := C.coreStatement w nonce digest tape
    let a := (C.answer w nonce digest tape cyclic ω).1.auth
    refine (compactScalarWordFS_accepts (C.coreFs e) c a (ω 0)).trans ?_
    have nz : a.points.1 ≠ 0 :=
      (PS.blind_correct e C.base ok.issued tape.rerand.ne_zero tape.offset).1
    rw [CompactFS.accepts,Bool.and_eq_true]
    exact ⟨decide_eq_true nz,decide_eq_true (scalarAnswer_val (ω 0))⟩
  · let d := C.dateStatement w nonce digest tape
    let op := C.openingAtDate w tape
    have rel := dateWitness_related C.date C.pg d cyclic op rfl ok.lower ok.upper
    refine (compactScalarWordFS_accepts (C.date.fs C.pg) d
      (dateProof C.date C.pg d cyclic op tape.date (scalarAnswer (ω 1))) (ω 1)).trans ?_
    exact dateProof_accepts C.date C.pg d cyclic op tape.date rel (ω 1)

def wallet (oracle : Address GT L N D → FieldWord) :=
  C.answer w nonce digest tape cyclic (oracle ∘ C.queries w nonce digest tape e cyclic)

theorem complete (ok : C.Valid w e) (oracle : Address GT L N D → FieldWord) :
    let o := C.wallet w nonce digest tape e cyclic oracle
    (C.setting e).accepts o (fun i => oracle ((C.setting e).hashOf i o)) = true := by
  let ω := oracle ∘ C.queries w nonce digest tape e cyclic
  change (C.setting e).accepts (C.answer w nonce digest tape cyclic ω) _ = true
  have E : (fun i => oracle ((C.setting e).hashOf i (C.answer w nonce digest tape cyclic ω))) = ω :=
    funext fun i => congrArg oracle (C.readback w nonce digest tape e cyclic ok ω i)
  exact (congrArg ((C.setting e).accepts (C.answer w nonce digest tape cyclic ω)) E).trans
    (C.passes w nonce digest tape e cyclic ok ω)

end Config

namespace Config
variable (C : Config L N D Msg)
    [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))

/-- The nonce in both checks and in the original game is identical.
The raw issuance record is the one used to construct the message vector.
This starts after a successful issuance. -/
theorem issuedAccepted
    (k : PS.Secret BLSScalar L) (M : Fin L → Msg)
    (σ : PS.Signature BlsG1) (sig : PS.verify e C.base (PS.publicKey C.base k) (C.encode ∘ M) σ)
    (lo : C.date.lo ≤ (C.encode (M (C.pos C.date.position))).val)
    (hi : (C.encode (M (C.pos C.date.position))).val ≤ C.date.hi)
    {Nonce : Type} (encode : Nonce → Octets) (n : Nonce) (nonce : PluginNonce)
    (agree : nonce.val = encode n)
    (digest : BindingDigest) (tape : C.Tape) (oracle : Address GT L N D → FieldWord) :
    let w : Holder L Msg := ⟨PS.publicKey C.base k,M,σ⟩
    let o := C.wallet w nonce digest tape e cyclic oracle
    (C.pair e).Accepted (binds encode) (k,[M],n,o,fun i => oracle ((C.setting e).hashOf i o)) := by
  let w : Holder L Msg := ⟨PS.publicKey C.base k,M,σ⟩
  have ok : C.Valid w e := ⟨sig,lo,hi⟩
  exact ⟨C.complete w nonce digest tape e cyclic ok oracle,rfl,(C.nonce e encode _ _).mpr agree⟩

end Config

end DeviceBinding.PSDate
