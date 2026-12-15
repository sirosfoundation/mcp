-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourSetting

/-! # All local checks for the PS presentation

The scalar components use exactly the previous PS, DATE and polynomial
extractors after projecting out the padding. The device reads its whole
mixed challenge. The only new checks on the issuer and packet refer to
the selected device limbs and the original decoded message. -/

namespace DeviceBinding.PSFour.Setup

open Star Socket Socket.Credential AcceptedTranscript CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

variable {L N D k limbs : ℕ} {Msg Tom : Type} {cfg : TransferConfig}
    (S : Setup L N D k limbs Msg Tom cfg) {profile : Profile}
variable [AddCommGroup Tom] [Module TomScalar Tom]
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc
local notation "Decor" => S.Output (profile := profile)

noncomputable def frame : Frame (PS.scheme e S.C.base L) BlsG1 Msg Decor 3 where
  pg := S.C.pg
  enc := S.C.encode
  admits := S.C.admits
  pkOf o := o.1.scalar.issuer
  context _ := ()
  commitments o := List.ofFn o.1.scalar.commitments
  indices _ := List.ofFn S.C.pos
  disclosed o := S.C.family.disclosed o.1.scalar
  Statement := Fin.lastCases S.codec.Stmt (S.C.family.frame e).Statement
  statement := by
    intro i
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun v => nomatch v))) i
    · exact fun o => S.C.dateView o.1.scalar
    · exact fun o => S.C.pmView o.1.scalar
    · exact fun o => o.1.message
  meaning := by
    intro i
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun v => nomatch v))) i
    · exact (S.C.plugins 0).meaning
    · exact (S.C.plugins 1).meaning
    · exact S.codec.compactMeaning S.order S.messageHash S.G S.H
  wire := Fin.lastCases (fun _ => deviceWire S.codec)
    (fun j o => (S.C.plugins j).wire o.1.scalar)

noncomputable def pair : Pair (PS.scheme e S.C.base L) BlsG1 Msg
    (S.setting (profile := profile) e) where
  frame := S.frame e
  slots := fourSlot profile limbs cfg.reps cfg.bc
  core o b := (S.C.pair e).core (S.scalar o) b.1
  plugin := by
    intro i
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun v => nomatch v))) i
    · exact fun o b => (S.C.pair e).plugin 0 (S.scalar o) b.1
    · exact fun o b => (S.C.pair e).plugin 1 (S.scalar o) b.1
    · exact fun o b => S.codec.compactExt S.order S.messageHash S.C.pg S.G S.H o.1.message
        (CredentialDevice.body S.codec S.device o.1 (o.2 3)) b

local notation "X" => S.pair (profile := profile) e
local notation "V" => S.setting (profile := profile) e
local notation "F" => S.frame (profile := profile) e

theorem wiring (o : Decor) (ok : (V).ok o = true) : (F).Wired o := by
  intro i
  fin_cases i
  · exact (S.C.sound e).wired (S.scalar o) rfl 0
  · exact (S.C.sound e).wired (S.scalar o) rfl 1
  · exact CredentialDevice.wired (cfg := cfg) S.codec S.device S.order S.messageHash S.G S.H
      o.1 _ (congrArg List.ofFn ((S.coherent o.1).mp ok).1)

theorem issuance (m : Fin L → Msg) (adm : S.C.admits m) (o : Decor) : (F).Linked m o := by
  intro i
  fin_cases i
  · exact (S.C.sound e).issuance m adm (S.scalar o) rfl 0
  · exact (S.C.sound e).issuance m adm (S.scalar o) rfl 1
  · exact (CredentialDevice.issued (cfg := cfg) S.codec S.C.pos S.order S.messageHash
      S.G S.H o.1.message (S.C.encode ∘ m)).mpr (S.admitted m adm)

theorem sound : (X).Sound := by
  refine ⟨fun _ _ => rfl,S.wiring e,?_,?_,fun m adm o _ => S.issuance e m adm o⟩
  · intro key o b _ pk h
    exact (S.C.sound e).core key (S.scalar o) b.1 rfl pk
      (compactFSWithPadding_compatPair (Equiv.refl Answer) _ _ BbsDate.slot_bound _ _ _ h)
  · intro i o b _ h
    fin_cases i
    · exact (S.C.sound e).plugins 0 (S.scalar o) b.1 rfl
        (compactFSWithPadding_compatPair (Equiv.refl Answer) _ _ BbsDate.slot_bound _ _ _ h)
    · exact (S.C.sound e).plugins 1 (S.scalar o) b.1 rfl
        (compactFSWithPadding_compatPair (Equiv.refl Answer) _ _ BbsDate.slot_bound _ _ _ h)
    · exact S.codec.compactFS_pairSound S.order S.messageHash S.C.pg S.G S.H
        o.1.message (CredentialDevice.body S.codec S.device o.1 (o.2 3)) b h

theorem shape (o : Decor) (_ : (V).ok o = true) : (F).SetLayout o := by
  have E := S.C.shape e (S.scalar o) rfl
  refine ⟨E.1,E.2.1,E.2.2.1,?_⟩
  intro i
  fin_cases i
  · exact E.2.2.2 0
  · exact E.2.2.2 1
  · change ((deviceWire S.codec).filterMap fun j => (List.ofFn S.C.pos)[j]?).Nodup
    rw [CredentialDevice.projected]
    exact List.nodup_ofFn.mpr ((List.nodup_ofFn.mp S.C.unique).comp
      (List.nodup_ofFn.mp S.distinct))

noncomputable def relation : (F).PublicRelation where
  verify pk _ := PS.verify e S.C.base pk
  predicate := by
    intro i
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun v => nomatch v))) i
    · exact (S.C.relation e).predicate 0
    · exact (S.C.relation e).predicate 1
    · exact CredentialDevice.predicate (cfg := cfg) S.codec S.order S.messageHash

theorem implements (key : PS.Secret BLSScalar L) :
    (F).Implements (S.relation e) key := by
  refine ⟨fun _ _ h => h,?_⟩
  intro p stmt ops w iss rel
  fin_cases p
  · exact (S.C.implements e key).2 0 stmt ops w iss rel
  · exact (S.C.implements e key).2 1 stmt ops w iss rel
  · exact CredentialDevice.implements (cfg := cfg) S.codec S.order S.messageHash
      S.G S.H stmt ops w iss rel


variable {Nonce : Type} (encode : Nonce → Octets)

/-- Nonce uniqueness for a device statement uses the original message
reader. A failed parse binds no nonce. -/
def nonceTag : (i : Fin 4) → S.Statements i → Option Octets := by
  intro i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun v => nomatch v)))) i
  · exact fun s => some s.context.2.2.val
  · exact fun s => some s.nonce.val
  · exact fun s => some s.nonce.val
  · exact S.readNonce

def binds (i : Fin 4) (s : S.Statements i) (n : Nonce) : Prop :=
  S.nonceTag i s = some (encode n)

omit [AddCommGroup GT] [Module BLSScalar GT] [AddCommGroup Tom] [Module TomScalar Tom] in
theorem oneNonce [Fintype Nonce] (inj : Function.Injective encode) :
    NonceBound (S.binds encode) (fun _ => 1) := by
  classical
  intro i s
  apply Finset.card_le_one.mpr
  intro a ha b hb
  exact inj (Option.some.inj (((Finset.mem_filter.mp ha).2).symm.trans (Finset.mem_filter.mp hb).2))

theorem nonce (o : Decor) (n : Nonce) :
    (∀ i, S.binds encode i ((V).stmt i o) n) ↔
      o.1.scalar.nonce.val = encode n ∧ S.readNonce o.1.message = some (encode n) := by
  constructor
  · intro h
    exact ⟨Option.some.inj (h 0),h 3⟩
  · rintro ⟨a,b⟩ i
    fin_cases i
    · exact congrArg some a
    · exact congrArg some a
    · exact congrArg some a
    · exact b

end DeviceBinding.PSFour.Setup
