-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TaggedCoverage
import DeviceBinding.TaggedDateBbs
import DeviceBinding.TaggedDatePS

/-! # The common covered-table rule instantiated twice

Each recipe sees the newly prepared public vector. The same DATE proof
uses the actual selected opening, even when the new context or digest
changes. Both installations compare their own complete wallet observations
to their own public simulations. The only loss is a single prior cover. -/
namespace DeviceBinding
open AcceptedTranscript AcceptedTranscript.G2 Star Socket Credential BbsVectorPrivacy
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

namespace BbsDate.Config.Single
variable {N L U : ℕ} {Msg : Type} {C : Config L N Msg} (p : C.Single U)
    (w : Witness BLSScalar BlsG1 U N)
    (x : BLSScalar) (t : IssuerSample BlsG1) (σ : Table)

theorem installation (ok : p.Admitted w x) (ht : t.Valid x)
    (clear : p.Clear σ (p.stmt.commitments C.date.position)) :
    Tagged.Installation σ 0 0 (p.run w σ) (p.withPrior t σ) := by
  let tag := fun b : ByteArray => ((1 : Fin 2),b)
  refine .pair (p.taggedCore w) (p.taggedDate w) p.taggedJoin (p.taggedSim t)
    (PSDate.Privacy.dateSimulator C.date C.pg p.ds p.cyclic)
    (p.tagged_run w σ) (p.tagged_prior w t σ) (p.tagged_readback w)
    (TaggedDate.readback C.date C.pg p.ds p.cyclic (p.op w) tag)
    (p.tagged_apart w) ?_ ?_ (Tagged.exact_local (p.tagged_local w x ok.related t ht))
    (Tagged.exact_local (TaggedDate.simulation C.date C.pg p.ds p.cyclic
      (p.op w) tag (p.dateRelated w x ok)))
  · intro u h hh
    simp only [taggedCore] at hh
    split at hh
    · rw [← Option.some.inj hh]
      exact clear _ (p.scalarNames _)
    · contradiction
  · intro u h hh
    rw [← Option.some.inj hh]
    exact clear _ (p.dateNames w u)

theorem tagged_privacy (ok : p.Eligible w x) (ht : t.Valid x) (d : Recipe N)
    (prior : Finset Addresses)
    (cover : ∀ a v, p.named d a v → (σ a).isSome → a ∈ prior) :
    Session.tv (p.rebuilt w d σ) (p.rebuildSim d t σ) ≤ (prior.card : ℝ≥0∞) / blsOrder := by
  classical
  rw [div_eq_mul_inv]
  refine (Tagged.covered σ ($ᵗ (Coins N)) (p.actual w) _
    (fun r => (p.route d (p.actual w r)).launch w σ r)
    (fun v => (p.route d v).launchSim t σ v) prior (p.named d) (blsOrder : ℝ≥0∞)⁻¹ 0 0
    (p.commitment_hiding w) ?_ ?_).trans (by simp)
  · intro a _
    refine DatePreparation.onePoint ($ᵗ (Coins N)) (p.actual w)
      (fun v => v C.date.position) (p.named d) (blsOrder : ℝ≥0∞)⁻¹
      (p.point_le w C.date.position) ?_ a
    intro b v u hv hu
    exact ((p.route d v).identifies (q := p.route d u) hv hu).2.1
  · intro r hr
    let q := p.route d (p.actual w r)
    have ready : q.Eligible w x := ⟨ok.issued,ok.pedersen,ok.lo,ok.hi⟩
    by_cases nz : ∀ i, p.actual w r i ≠ 0
    · change Tagged.Installation _ _ _ (q.launch w σ r) (q.launchSim t σ (q.actual w r))
      have keep : ∀ i, q.actual w r i ≠ 0 := nz
      rw [launch,launchSim,ite_eq_left keep,ite_eq_left keep]
      refine (q.install (q.actual w r)).installation _ x t σ (q.reblind w x ready r) ht ?_
      intro a ha
      by_contra hit
      exact hr a (cover a _ ha (Option.isSome_iff_ne_none.mpr hit)) ha
    · refine .stop ?_ ?_
      · exact ite_eq_right (show ¬ ∀ i, q.actual w r i ≠ 0 from nz)
      · exact ite_eq_right nz
end BbsDate.Config.Single

namespace PSDate.Config
variable {L N D : ℕ} {Msg GT : Type} (C : Config L N D Msg)
    [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq (Address GT L N D)]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))
    (w : Holder L Msg) (n : PluginNonce) (base : BlsG1) (σ : Table GT L N D)
local notation "V" => C.vector w
local notation "Key" => Address GT L N D

theorem installation (ok : C.Valid w e) (gen : Function.Surjective fun a : BLSScalar => a • base)
    (h : BindingDigest) (r : Fin N → BLSScalar)
    (clear : ∀ a : Key, C.named n a (V r) → σ a = none) :
    Tagged.Installation σ 0 0 (C.startAt e cyclic w n σ h r)
      (C.fakeAt e cyclic base σ (C.visible w n h) (V r)) := by
  let s := C.dateInput (C.visible w n h) (V r)
  have valid := dateWitness_related C.date C.pg s cyclic
    (C.dateOpening w r) rfl ok.lower ok.upper
  refine .pair (C.taggedCore e w n h r) (C.taggedDate cyclic w n h r)
    (C.taggedJoin e w n h r) _ _ (C.tagged_run e cyclic w n h r σ ok)
    (C.tagged_prior e cyclic w n h r σ base) (C.tagged_readback e w n h r ok)
    (TaggedDate.readback C.date C.pg s cyclic (C.dateOpening w r) Sum.inr)
    (C.tagged_apart e cyclic w n h r) ?_ ?_
    (Tagged.exact_local (C.tagged_local e w n h r ok base gen))
    (Tagged.exact_local (TaggedDate.simulation C.date C.pg s cyclic (C.dateOpening w r)
      Sum.inr valid))
  · intro u i hi
    rw [← Option.some.inj hi]
    exact clear _ ⟨⟨h,rfl⟩,rfl⟩
  · intro t j hj
    rw [← Option.some.inj hj]
    exact clear _ ⟨h,_,rfl⟩

theorem tagged_privacy (ok : C.Valid w e) (gen : Function.Surjective fun a : BLSScalar => a • base)
    (d : Recipe L N) (prior : Finset Key)
    (cover : ∀ a v, C.named n a v → (σ a).isSome → a ∈ prior) :
    Session.tv (C.rebuilt e cyclic w n d σ)
      (C.rebuildSim e cyclic n d base σ w.key (w.record ∘ C.rev)) ≤
      (prior.card : ℝ≥0∞) / blsOrder := by
  rw [C.decomposition,div_eq_mul_inv]
  let dg := d w.key C.context n
  refine (Tagged.covered σ ($ᵗ (Fin N → BLSScalar)) V _
    (fun r => C.startAt e cyclic w n σ (dg (V r)) r)
    (fun v => C.fakeAt e cyclic base σ (C.visible w n (dg v)) v)
    prior (C.named n) (blsOrder : ℝ≥0∞)⁻¹ 0 0 (C.commitment_law cyclic w) ?_ ?_).trans (by simp)
  · intro a _
    refine DatePreparation.onePoint ($ᵗ (Fin N → BLSScalar)) V (fun v => v C.date.position) _ _ ?_ (C.identifies n) a
    intro y
    by_cases h : ∃ t, V t C.date.position = y
    · obtain ⟨t,rfl⟩ := h
      exact (prEvent_mono ($ᵗ (Fin N → BLSScalar)) _ (fun r => r C.date.position = t C.date.position)
        (fun r eq => cyclic.injective (add_left_cancel eq))).trans
          (BbsDate.Config.Single.one_coordinate C.date.position _)
    exact (prEvent_eq_zero_of_forall_not _ _ (fun r hr => h ⟨r,hr⟩)).trans_le zero_le
  · intro r hr
    refine C.installation e cyclic w n base σ ok gen _ r ?_
    intro a ha
    by_contra hit
    exact hr a (cover a _ ha (Option.isSome_iff_ne_none.mpr hit)) ha
end PSDate.Config
end DeviceBinding
