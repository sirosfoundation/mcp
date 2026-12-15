-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DatePreparation

/-! # Public preparation with PS and DATE

Fix a registration and the prior table before drawing the mask.
The request digest may depend on the complete public key and all
commitments. The cover spans every resulting digest. -/

namespace DeviceBinding.PSDate.Config
open Star Socket Socket.Credential AcceptedTranscript AcceptedTranscript.G2
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {L N D : ℕ} {Msg GT : Type} (C : Config L N D Msg)
abbrev Recipe (L N : ℕ) :=
  PS.Public BlsG2 L → Octets → PluginNonce → (Fin N → BlsG1) → BindingDigest

local notation "Addr" => Address GT L N D
local notation "Trial" => Result GT L N D Msg
local notation "Coins" => Fin N → BLSScalar
local notation "Points" => Fin N → BlsG1

def named (n : PluginNonce) (x : Addr) (v : Points) : Prop :=
  match x with
  | .inl a => (∃ h, a.1.context = (C.context,h,n)) ∧
      a.1.commitments C.date.position = v C.date.position
  | .inr text => ∃ h f, C.date.payload ⟨v C.date.position,h,n⟩ f = text

theorem identifies (n : PluginNonce) (x : Addr) (v u : Points)
    (hv : C.named n x v) (hu : C.named n x u) : v C.date.position = u C.date.position := by
  cases x with
  | inl a => exact hv.2.symm.trans hu.2
  | inr b =>
    obtain ⟨_,_,a⟩ := hv
    obtain ⟨_,_,c⟩ := hu
    exact congrArg DateRangePortStatement.commitment (C.date.payload_inj (a.trans c.symm)).1

variable [DecidableEq (Address GT L N D)] [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))
    (w : Holder L Msg) (nonce : PluginNonce) (d : Recipe L N)
    (base : BlsG1) (start : Table GT L N D)

local notation "V" => C.vector w
local notation "dg" => d w.key C.context nonce

noncomputable def rebuilt : ProbComp Trial :=
  release <$> (C.tapes >>= fun t =>
    C.readPacket e cyclic w nonce (dg (V t.opening)) start t)

theorem rebuilt_constant (h : BindingDigest) :
    C.rebuilt e cyclic w nonce (fun _ _ _ _ => h) start =
      C.after e cyclic w nonce h start := rfl

noncomputable local instance : SampleableType BLSScalarˣ := SampleableType.ofFintype _

noncomputable def suffix (r : Coins) : ProbComp C.Tape := do
  let a ← $ᵗ BLSScalarˣ
  let t ← $ᵗ BLSScalar
  let mask ← $ᵗ (PS.Secrets BLSScalar L N)
  let b ← $ᵗ Privacy.Board C.date
  pure ⟨r,a,t,mask,b⟩

noncomputable def startAt (h : BindingDigest) (r : Coins) : ProbComp Trial :=
  release <$> (C.suffix r >>= C.readPacket e cyclic w nonce h start)

theorem decomposition :
    C.rebuilt e cyclic w nonce d start =
      (($ᵗ (Coins)) >>= fun r => C.startAt e cyclic w nonce start (dg (V r)) r) := by
  simp only [rebuilt,tapes,startAt,suffix,bind_assoc,pure_bind,map_bind]

noncomputable def fakeAt (p : Public L D Msg) (v : Points) : ProbComp Trial :=
  insertFresh start <$> (C.display e <$> C.simulateAt p v e cyclic base)

noncomputable def rebuildSim (key : PS.Public BlsG2 L) (shown : Fin D → Msg) :
    ProbComp Trial :=
  ((fun r : Coins => fun i => r i • C.pg.Y1) <$> ($ᵗ (Coins))) >>= fun v =>
    C.fakeAt e cyclic base start ⟨key,shown,nonce,d key C.context nonce v⟩ v

theorem clear_opening (gen : Function.Surjective fun a : BLSScalar => a • base)
    (ok : C.Valid w e) (h : BindingDigest) (r : Coins)
    (clear : ∀ a : Addr, C.named nonce a (V r) → start a = none) :
    C.startAt e cyclic w nonce start h r =ᵈ
      C.fakeAt e cyclic base start (C.visible w nonce h) (V r) := by
  unfold fakeAt
  refine EvalDistEq.trans ?_ (((C.at_opening e cyclic base w nonce h r gen ok).map
    (C.display e)).map (insertFresh start))
  unfold components PS.real Privacy.date
  simp only [startAt,suffix,bind_assoc,pure_bind,map_bind,map_pure]
  refine EvalDistEq.bind_right _ fun a => ?_
  refine EvalDistEq.bind_right _ fun b => ?_
  refine EvalDistEq.bind_right _ fun m => ?_
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_bind_swap _ _ _).symm
  refine EvalDistEq.bind_right _ fun t => ?_
  let u : C.Tape := ⟨r,a,b,m,t⟩
  let q := C.queries w nonce h u e cyclic
  have fresh (i : Fin 2) : start (q i) = none := by
    apply clear
    fin_cases i
    · exact ⟨⟨h,rfl⟩,rfl⟩
    · exact ⟨h,_,rfl⟩
  rw [C.readPacket_fresh e cyclic w nonce h start u (fresh 0) (fresh 1)]
  simp only [map_bind,map_pure]
  refine EvalDistEq.bind_right _ fun x => ?_
  refine EvalDistEq.bind_right _ fun y => ?_
  have shown : C.display e (C.answer w nonce h u cyclic (words x y)) =
      (C.answer w nonce h u cyclic (words x y), q) :=
    Prod.ext rfl (funext fun i => C.readback w nonce h u e cyclic ok (words x y) i)
  have miss : ¬ Touched start q := by
    rintro ⟨i,hi⟩
    simp [fresh i] at hi
  change pure _ =ᵈ pure (insertFresh start
    (C.display e (C.answer w nonce h u cyclic (words x y))))
  rw [shown]
  unfold insertFresh redact
  split
  · rename_i hit
    exact (miss hit).elim
  · exact EvalDistEq.rfl

theorem rebuilt_privacy (gen : Function.Surjective fun a : BLSScalar => a • base)
    (ok : C.Valid w e) (prior : Finset Addr)
    (cover : ∀ a v, C.named nonce a v → (start a).isSome → a ∈ prior) :
    Session.tv (C.rebuilt e cyclic w nonce d start)
      (C.rebuildSim e cyclic nonce d base start w.key (w.record ∘ C.rev)) ≤
      (prior.card : ℝ≥0∞) / blsOrder := by
  rw [C.decomposition,div_eq_mul_inv]
  refine DatePreparation.prepared ($ᵗ (Coins)) (V) _
    (fun r => C.startAt e cyclic w nonce start (dg (V r)) r)
    (fun v => C.fakeAt e cyclic base start (C.visible w nonce (dg v)) v)
    prior (C.named nonce) _ (C.commitment_law cyclic w) ?_ ?_
  · refine DatePreparation.onePoint _ _ (fun v => v C.date.position) _ _ ?_
      (C.identifies nonce)
    intro y
    by_cases h : ∃ t, V t C.date.position = y
    · obtain ⟨t,rfl⟩ := h
      exact (prEvent_mono ($ᵗ (Coins)) (fun r => V r C.date.position = V t C.date.position) (fun r => r C.date.position = t C.date.position)
        (fun _ eq => cyclic.injective (add_left_cancel eq))).trans
        (BbsDate.Config.Single.one_coordinate C.date.position _)
    exact (prEvent_eq_zero_of_forall_not _ _ (fun r hr => h ⟨r,hr⟩)).trans_le zero_le
  · intro r hr
    apply C.clear_opening e cyclic w nonce base start gen ok
    intro a ha
    by_cases h : start a = none
    · exact h
    · exact (hr a (cover a _ ha (Option.isSome_iff_ne_none.mpr h)) ha).elim

end DeviceBinding.PSDate.Config
