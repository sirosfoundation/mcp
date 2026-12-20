-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyHits

/-! A common measure-preserving change of three field coordinates.
For each fixed offset every affected independent input is just translated.
The same second and third offsets can be used in several components
because the claim is invariance for *each fixed* translation. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential)

abbrev Offset := BLSScalar × BLSScalar × BLSScalar

def validityOffset (z : Offset) : Mask := ![0,0,0,0,0,z.2.2]

def dateOffset (z : Offset) : Tape d := (0,fun _ => (0,z.2.1,z.2.2))

def move (z : Offset) (r : Honest.Draw d) : Honest.Draw d :=
  ⟨⟨r.t.r₁,r.t.r₂,r.t.shift + z.2.1,r.t.mask + validityOffset z,r.t.holderMask + z.2.2⟩,
    r.rho + z.1,r.tape + dateOffset d z⟩

private theorem translate {A B : Type} [AddGroup A] [SampleableType A]
    (x : A) (f g : A → ProbComp B) (eq : ∀ i, f i =ᵈ g (i + x)) :
    (($ᵗ A) >>= f) =ᵈ (($ᵗ A) >>= g) :=
  (EvalDistEq.bind_right _ eq).trans (PS.uniform_bind (Equiv.addRight x) g)

theorem move_law (z : Offset) :
    move d z <$> Honest.draws d =ᵈ Honest.draws d := by
  simp only [Honest.draws,map_bind,map_pure]
  refine translate z.1 _ _ fun rho => ?_
  refine translate z.2.1 _ _ fun shift => ?_
  refine EvalDistEq.bind_right _ fun r₁ => ?_
  refine EvalDistEq.bind_right _ fun r₂ => ?_
  refine translate (validityOffset z) _ _ fun mask => ?_
  refine translate z.2.2 _ _ fun holder => ?_
  refine translate (dateOffset d z) _ _ fun t => ?_
  exact EvalDistEq.rfl

theorem mix_law :
    (do let r ← Honest.draws d; let z ← $ᵗ Offset; pure (move d z r)) =ᵈ
      Honest.draws d := by
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const ($ᵗ Offset) (Honest.draws d))
  refine EvalDistEq.bind_right _ fun z => ?_
  rw [← map_eq_pure_bind]
  exact move_law d z

/-- At most one offset per fixed tape can hit the given event. -/
theorem one_offset (event : Honest.Draw d → Prop)
    (unique : ∀ r u v, event (move d u r) → event (move d v r) → u = v) :
    Pr{let t ← Honest.draws d}[event t] ≤ ((blsOrder : ℝ≥0∞) ^ 3)⁻¹ := by
  rw [← (mix_law d).prEvent_eq event]
  apply prEvent_bind_le_of_forall_le
  intro r
  rw [← map_eq_pure_bind,prEvent_map]
  by_cases h : ∃ z, event (move d z r)
  · obtain ⟨z,hz⟩ := h
    refine (prEvent_mono ($ᵗ Offset) _ (fun u => u = z)
      (fun u hu => unique r u z hu hz)).trans_eq ?_
    rw [SampleableType.prEvent_uniformSample_eq_singleton]
    simp only [Offset,Fintype.card_prod,ZMod.card,Nat.cast_mul,pow_succ,pow_zero,one_mul,mul_assoc]
  · exact (prEvent_eq_zero_of_forall_not _ _ (fun z hz => h ⟨z,hz⟩)).trans_le zero_le

end DeviceBinding.SharpDate.Privacy
