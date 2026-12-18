-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestSign
import DeviceBinding.SharpHonestSupport

/-! Exact single exceptional masses and a bound on the unconditioned
honest wallet trial. Only two independently drawn scalars need to be
charged in the presentation. Signing has its own separate charge. -/

namespace DeviceBinding.SharpDate.Honest
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open OracleComp OracleSpec ENNReal

noncomputable def fee : ℝ≥0∞ := (blsOrder : ℝ≥0∞)⁻¹

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (w : Credential) (x : BLSScalar)

theorem cancellation (a : BLSScalar) :
    Pr{let b ← $ᵗ BLSScalar}[a + b = 0] = fee := by
  have eq : (fun b => a + b = 0) = (fun b => b = -a) := by
    funext b
    simp [add_comm a,eq_neg_iff_add_eq_zero]
  rw [eq,SampleableType.prEvent_uniformSample_eq_singleton,ZMod.card,fee]

theorem signing_loss (u : Input) (nz : signedPoint p u ≠ 0) :
    Pr{let e ← $ᵗ BLSScalar}[sign p x u e = none] = fee := by
  refine (prEvent_congr _ _ _ (fun e => ?_)).trans (cancellation x)
  simp only [refused,nz,or_false]

include cyclic in
theorem commitment_loss :
    Pr{let rho ← $ᵗ BLSScalar}[w.value • p.pg.Y0 + rho • p.pg.Y1 = 0] = fee := by
  obtain ⟨a,ha⟩ := cyclic.surjective (w.value • p.pg.Y0)
  refine (prEvent_congr _ _ _ (fun b => ?_)).trans (cancellation a)
  change a • p.pg.Y1 = _ at ha
  rw [← ha,← add_smul]
  exact ⟨fun h => cyclic.injective (h.trans (zero_smul _ _).symm),
    fun h => by rw [h,zero_smul]⟩

theorem holder_loss (base : p.holderBase ≠ 0) :
    Pr{let b ← $ᵗ BLSScalar}[(w.holder + b) • p.holderBase = 0] = fee := by
  refine (prEvent_congr _ _ _ (fun b => ?_)).trans (cancellation w.holder)
  exact ⟨fun h => by_contra (fun he => smul_ne_zero he base h),
    fun h => by rw [h,zero_smul]⟩

include cyclic in
theorem guard_loss (base : p.holderBase ≠ 0) :
    Pr{let r ← draws d}[keep p w r.t r.rho ≠ true] ≤ fee + fee := by
  unfold draws
  refine (prEvent_bind_le_prEvent_add_of_support _ _
    (fun rho => w.value • p.pg.Y0 + rho • p.pg.Y1 = 0) _ (ε := fee) ?_).trans
      (add_le_add (commitment_loss p cyclic w).le le_rfl)
  intro rho _ hc
  refine (prEvent_bind_le_prEvent_of_support _ _
    (fun b => (w.holder + b) • p.holderBase = 0) _ ?_).trans (holder_loss p w base).le
  intro b _ hb
  rw [prEvent_eq_zero_iff]
  intro r hr h
  simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hr
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := hr
  exact h (decide_eq_true ⟨hb,hc⟩)

variable [DecidableEq Address] (start : Table)

theorem reliability (ok : Ready p d w x) :
    Pr{let z ← threeRead p d n hash cyclic w start}[¬ Accepted p d n hash x z] ≤
      fee + fee := by
  unfold threeRead
  refine (prEvent_bind_le_prEvent_of_support (draws d) (readPacket p d n hash cyclic w start)
    (fun r => keep p w r.t r.rho ≠ true) (fun z => ¬ Accepted p d n hash x z) ?_).trans (guard_loss p d cyclic w ok.issued.holderBase)
  intro r _ hr
  rw [prEvent_eq_zero_iff]
  intro z hz h
  exact hr (mt (succeeds_iff p d n hash cyclic w x r start ok hz).mpr h)

end DeviceBinding.SharpDate.Honest
