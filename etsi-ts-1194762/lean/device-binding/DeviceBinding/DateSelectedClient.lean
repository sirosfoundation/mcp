-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DateSelectedPS
import DeviceBinding.DatePreparedPS

/-! # The key-dependent PS client in the actual retained game

One live signing call, a separately sampled nonce, two actual queries and
the two verifier reads. The fixed-tape result includes every fresh signing
draw. The wallet receives only the public key and signature. It computes
the registered context and digest from that key and its commitments. -/

namespace DeviceBinding.DateComparison.ByIssuer
open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {L N D : ℕ} {Msg GT Nonce : Type}
  (C : PSDate.Config L N D Msg) (context : PS.Public BlsG2 L → Octets)
  [AddCommGroup GT] [Module BLSScalar GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (base : {b : BlsG1 // b ≠ 0})
  (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))
  (M : Fin L → Msg) (pack : Nonce → PluginNonce)
  (d : PSDate.Config.Recipe L N) (t : C.Tape)

local notation "Output" => PSDate.Packet L N D Msg
local notation "Decor" => BbsDate.Decorated Output
local notation "Addr" => PSDate.Address GT L N D
local notation "V" => setting C context e
local notation "X" => pair C context e
local notation "J" => C.signer e base

def opened (pk : PS.Public BlsG2 L) : (install C context pk).Tape :=
  ⟨t.opening,t.rerand,t.offset,t.mask,t.date⟩

def digest (w : PSDate.Holder L Msg) (n : Nonce) : BindingDigest :=
  d w.key (context w.key) (pack n) (C.vector w t.opening)

def client : UnfAdv Addr FieldWord BlsG1 BlsG1 Msg Nonce Decor (PS.Public BlsG2 L) L where
  St := PSDate.Holder L Msg
  phase1 := PSDate.Config.askIssuer M
  phase2 w n := do
    let B := install C context w.key
    let h := digest C context pack d t w n
    let u := opened C context t w.key
    let a ← WordReader.collect (B.queries w (pack n) h u e cyclic)
    pure (B.answer w (pack n) h u cyclic a)

local notation "A" => client C context e cyclic M pack d t
local notation "enc" => (fun n => Subtype.val (pack n))

theorem calls :
    (∀ pk, IsQueryBoundP ((A).phase1 pk) (fun q => q.isRight = true) 1) ∧
    (∀ pk, IsQueryBoundP ((A).phase1 pk) (· matches .inl (.inr _)) 0) ∧
    ∀ w n, IsQueryBoundP ((A).phase2 w n) (· matches .inr _) 2 := by
  refine ⟨fun _ => ?_,fun _ => ?_,fun w n => ?_⟩
  · simp [client,PSDate.Config.askIssuer]
  · simp [client,PSDate.Config.askIssuer]
  · exact isQueryBoundP_bind (m := 0)
      (WordReader.calls (R := FieldWord) ((install C context w.key).queries w (pack n)
        (digest C context pack d t w n) (opened C context t w.key) e cyclic))
      (fun a _ => isQueryBoundP_pure _ _ 0)

variable [DecidableEq (PSDate.Address GT L N D)]

theorem second (w : PSDate.Holder L Msg) (n : Nonce)
    (ok : C.Valid w e) (start : Cache Addr FieldWord) :
    let B := install C context w.key
    let h := digest C context pack d t w n
    let u := opened C context t w.key
    game2 V start ((A).phase2 w n) = (do
      let z ← (simulateQ roImpl (WordReader.collect (R := FieldWord)
        (B.queries w (pack n) h u e cyclic))).run start
      pure (B.answer w (pack n) h u cyclic z.1,z.1)) := by
  let B := install C context w.key
  let h := digest C context pack d t w n
  let u := opened C context t w.key
  exact WordReader.respond_law V start _ _ (B.readback w (pack n) h u e cyclic
    ⟨ok.issued,ok.lower,ok.upper⟩)

variable [SampleableType Nonce] (adm : C.admits M)
    (lo : C.date.lo ≤ (C.encode (M (C.pos C.date.position))).val)
    (hi : (C.encode (M (C.pos C.date.position))).val ≤ C.date.hi)
include adm lo hi

theorem actual :
    Pr{let z ← (X).onlineOriginal J A}[(X).Accepted (PSDate.Config.binds enc) z ∧
      z.2.1 = [M] ∧ z.2.2.2.1.1.digest =
        d (PS.publicKey C.base z.1) (context (PS.publicKey C.base z.1))
          (pack z.2.2.1) z.2.2.2.1.1.commitments] = 1 := by
  have signed : (X).onlineStart J A = (do
      let k ← (J).keyGen
      let v ← (J).draw k
      pure (k,C.issuedHolder base M k v,(fun _ => none),[M])) :=
    C.issuedStart e base cyclic M pack 0 t adm
  unfold Pair.onlineOriginal
  rw [signed]
  apply prEvent_eq_one_of_forall_mem_support
  intro z hz
  simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff,support_map] at hz
  obtain ⟨_,⟨k,_,v,_,rfl⟩,n,_,y,hy,rfl⟩ := hz
  have ok := C.issuedValid e base M lo hi k v
  let w := C.issuedHolder base M k v
  rw [second C context e cyclic M pack d t w n ok] at hy
  simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hy
  obtain ⟨a,_,rfl⟩ := hy
  let B := install C context w.key
  let h := digest C context pack d t w n
  let u := opened C context t w.key
  refine ⟨⟨B.passes w (pack n) h u e cyclic ⟨ok.issued,ok.lower,ok.upper⟩ a.1,
      rfl,?_⟩,rfl,rfl⟩
  exact (B.nonce e enc _ n).mpr rfl

variable [Fintype Nonce] [Inhabited Msg] [DecidableEq Msg]

theorem retained (inj : Function.Injective (fun n => (pack n).val)) :
    Pr{let z ← (X).onlineRetained J A 2}[
      ¬ (slot C context e).IssuedDate z.1 ∨ z.1.1.2.1 ≠ [M] ∨
      z.1.1.2.2.2.1.1.digest ≠
        d (PS.publicKey C.base z.1.1.1) (context (PS.publicKey C.base z.1.1.1))
          (pack z.1.1.2.2.1) z.1.1.2.2.2.1.1.commitments] ≤
      (4 * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord + (X).onlineScans J A 2 ∧
    expRuns ((X).onlineRetained J A 2) ≤ 5 := by
  obtain ⟨s,h₁,h₂⟩ := calls C context e cyclic M pack d t
  obtain ⟨law,fail,cost⟩ := recovery C context e enc base A 0 2 1 inj s
    (fun pk => (isQueryBoundP_congr_pred fun q => by rcases q with (_ | _) | _ <;> rfl).mp (h₁ pk))
    (fun w n => (isQueryBoundP_congr_pred fun q => by cases q <;> rfl).mp (h₂ w n))
  have one := actual C context e base cyclic M pack d t adm lo hi
  rw [← law.prEvent_eq,prEvent_map] at one
  refine ⟨(prEvent_mono_of_support _ _ _ ?_).trans (fail.trans (le_of_eq ?_)),?_⟩
  · intro z hz h
    obtain ⟨accepted,log,eq⟩ := (prEvent_eq_one_iff _ _).mp one z hz
    exact ⟨accepted,h.resolve_right (fun g => g.elim (· log) (· eq))⟩
  · norm_num
  · norm_num at cost
    exact cost

end DeviceBinding.DateComparison.ByIssuer
