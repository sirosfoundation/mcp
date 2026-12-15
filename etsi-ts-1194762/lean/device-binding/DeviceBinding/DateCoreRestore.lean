-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DatePreparedPS

/-! # Rebuild just the PS core around an unchanged DATE response -/

namespace DeviceBinding.PSDate.Config
open Star Socket Socket.Credential AcceptedTranscript AcceptedTranscript.G2
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {L N D : ℕ} {Msg GT : Type} (C : Config L N D Msg)
local notation "Addr" => Address GT L N D
local notation "Trial" => Result GT L N D Msg
local notation "Coins" => Fin N → BLSScalar
local notation "Points" => Fin N → BlsG1

variable [DecidableEq (Address GT L N D)] [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))
    (w : Holder L Msg) (nonce : PluginNonce) (d : Recipe L N)
    (base : BlsG1) (start : Table GT L N D)

local notation "V" => C.vector w
local notation "dg" => d w.key C.context nonce


noncomputable local instance : SampleableType BLSScalarˣ := SampleableType.ofFintype _

noncomputable def rebuildCore (p : Public L D Msg) (v : Points)
    (b : Privacy.RawDate × FieldWord) : ProbComp Trial :=
  PS.simulator e C.base C.pg (C.statement p v) ($ᵗ FieldWord) scalarAnswer base >>=
    fun a => pure (insertFresh start (C.display e (assemble p v a b)))

noncomputable def leaveDate (h : BindingDigest) (r : Coins) : ProbComp Trial :=
  Privacy.date C.date C.pg (C.dateInput (C.visible w nonce h) (V r)) cyclic
    (C.dateOpening w r) >>= C.rebuildCore e base start (C.visible w nonce h) (V r)

theorem fakeRestore (p : Public L D Msg) (v : Points) :
    C.fakeAt e cyclic base start p v =ᵈ
      (Privacy.dateSimulator C.date C.pg (C.dateInput p v) cyclic >>=
        C.rebuildCore e base start p v) := by
  unfold rebuildCore
  simp only [fakeAt,simulateAt,map_bind,map_pure]
  refine EvalDistEq.trans (EvalDistEq.bind_bind_swap _ _ _) ?_
  exact EvalDistEq.rfl

theorem clearCore (gen : Function.Surjective fun a : BLSScalar => a • base)
    (ok : C.Valid w e) (h : BindingDigest) (r : Coins)
    (clear : ∀ a : Addr, C.named nonce a (V r) → start a = none) :
    C.startAt e cyclic w nonce start h r =ᵈ
      C.leaveDate e cyclic w nonce base start h r := by
  let P := C.visible w nonce h
  have auth : PS.Admitted e C.base C.pg (C.statement P (V r)) w.signature (C.fullVector w) r :=
    ⟨ok.issued,rfl,rfl⟩
  have first := PS.fresh_query e C.base C.pg (C.statement P (V r)) ($ᵗ FieldWord) scalarAnswer
    base gen auth
  suffices hh : C.startAt e cyclic w nonce start h r =ᵈ (insertFresh start <$> (C.display e <$>
    C.components e cyclic w nonce h r)) by
    refine hh.trans ?_
    simp only [components,map_bind,map_pure]
    refine EvalDistEq.trans (first.bind_left _) ?_
    unfold leaveDate rebuildCore
    exact EvalDistEq.bind_bind_swap _ _ _
  · unfold components PS.real Privacy.date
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

theorem current (gen : Function.Surjective fun a : BLSScalar => a • base)
    (ok : C.Valid w e) (prior : Finset Addr)
    (cover : ∀ a v, C.named nonce a v → (start a).isSome → a ∈ prior) :
    Session.tv (C.rebuilt e cyclic w nonce d start)
      (($ᵗ (Coins)) >>= fun r => C.leaveDate e cyclic w nonce base start (dg (V r)) r) ≤
      (prior.card : ℝ≥0∞) / blsOrder := by
  rw [C.decomposition,div_eq_mul_inv]
  refine DatePreparation.prepared ($ᵗ (Coins)) id ($ᵗ (Coins))
    (fun r => C.startAt e cyclic w nonce start (dg (V r)) r)
    (fun r => C.leaveDate e cyclic w nonce base start (dg (V r)) r)
    prior (fun a r => C.named nonce a (V r)) _ (by rw [id_map]) ?_ ?_
  · refine DatePreparation.onePoint _ V (fun v => v C.date.position) (C.named nonce) _ ?_
      (C.identifies nonce)
    intro y
    by_cases h : ∃ t, V t C.date.position = y
    · obtain ⟨t,rfl⟩ := h
      exact (prEvent_mono ($ᵗ (Coins)) (fun r => V r C.date.position = V t C.date.position) (fun r => r C.date.position = t C.date.position)
        (fun _ eq => cyclic.injective (add_left_cancel eq))).trans
        (BbsDate.Config.Single.one_coordinate C.date.position _)
    exact (prEvent_eq_zero_of_forall_not _ _ (fun r hr => h ⟨r,hr⟩)).trans_le zero_le
  · intro r hr
    apply C.clearCore e cyclic w nonce base start gen ok
    intro a ha
    by_cases h : start a = none
    · exact h
    · exact (hr a (cover a _ ha (Option.isSome_iff_ne_none.mpr h)) ha).elim

end DeviceBinding.PSDate.Config
