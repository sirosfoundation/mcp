-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ChallengeProjection
import Socket.Proofs.Derived.Bridge

/-! # The finite device tuple in the ideal derived-oracle experiment

The root key is the full framed binding input. The experiment assumes a
uniform 256-bit root oracle and independent uniform raw derivations indexed
by `(binding digest, address)`. Each oracle is sampled lazily, so repeated
queries at the same key reuse the earlier reply. The loss of the bridge
accounts for fresh root replies that coincide with an earlier root or with a
root used for a prior derivation query.

For A.7.2 this idealization treats the binding hash, transfer SHA-256 replies,
the SHAKE256 SM block and the 48-byte XMD expansions as oracle interfaces.
The concrete tags identify inputs, but by themselves establish no uniformity
or independence for SHA-256, SHAKE256 or XMD. In particular, proving the
idealization starting from a shared primitive SHA-256 oracle requires treating
its message-digest and expansion-internal queries. Equal framed root keys
are intentional repetitions in this experiment, including when a collision
of the inner message digest would make two concrete root keys equal.

The theorem fixes the profile and transfer configuration. A mixed-profile
experiment needs a common address space with the same flat transfer index
and the same SHA-256 prefix source across configurations.
-/

open OracleComp OracleSpec ENNReal

namespace DeviceBinding

set_option exponentiation.threshold 1024

/-- The challenge delivered to the derived socket slot, with the binding digest retained. -/
def projectDeviceTuple (p : Profile) (limbs reps bits : Nat) (h : bits ≤ 384)
    (x : BindingDigest × RawDeviceDerivations limbs reps) :
    BindingDigest × ChallengeWords p limbs reps bits :=
  (x.1, (deviceDerivationEquiv p limbs reps bits h x.2).1)

instance (p : Profile) (limbs reps bits : Nat) : Nonempty (ChallengeWords p limbs reps bits) := by
  cases p
  · exact ⟨⟨fun _ _ => 0, 0, 0, fun _ => false, ()⟩⟩
  · exact ⟨⟨fun _ _ => 0, 0, 0, fun _ => false, fun _ => 0⟩⟩

noncomputable instance (p : Profile) (limbs reps bits : Nat) :
    SampleableType (ChallengeWords p limbs reps bits) := SampleableType.ofFintype _

/-- Projecting the retained component of a uniformly sampled finite product. -/
theorem uniform_projection_of_equiv {A B C : Type} [SampleableType A] [SampleableType B]
    [SampleableType C] (e : A ≃ B × C) :
    (fun x => (e x).1) <$> ($ᵗ A) =ᵈ ($ᵗ B) := by
  have he := (SampleableType.map_uniformSample_evalDistEq_of_bijective e.bijective).map Prod.fst
  rw [Functor.map_map] at he
  refine he.trans ?_
  let : MeasurableSpace B := ⊤
  apply EvalDistEq.of_evalDist_eq
  rw [← bind_pure_comp]
  simpa only [bind_pure] using
    (SampleableType.evalDist_uniformSample_prod_bind_fst (β := C) (f := (pure : B → ProbComp B)))

/-- One uniform ideal root and raw table project to a uniform device slot answer. -/
theorem projectDeviceTuple_uniform (p : Profile) (limbs reps bits : Nat) (h : bits ≤ 384) :
    projectDeviceTuple p limbs reps bits h <$>
        ($ᵗ (BindingDigest × RawDeviceDerivations limbs reps)) =ᵈ
      ($ᵗ (BindingDigest × ChallengeWords p limbs reps bits)) := by
  let e := deviceDerivationEquiv p limbs reps bits h
  let e' := (Equiv.prodCongr (Equiv.refl BindingDigest) e).trans
    (Equiv.prodAssoc BindingDigest (ChallengeWords p limbs reps bits)
      (DiscardedDeviceBits p limbs reps bits)).symm
  let : Nonempty (DiscardedDeviceBits p limbs reps bits) := ⟨(e (fun _ => 0)).2⟩
  let : SampleableType (DiscardedDeviceBits p limbs reps bits) := SampleableType.ofFintype _
  exact uniform_projection_of_equiv e'

/-- The projected two-oracle and tuple-oracle transcripts satisfy the socket bridge bound.
The query counts refer to the ideal root and derivation interfaces. -/
theorem deviceDerivedBridge {H Out : Type} [DecidableEq H]
    (p : Profile) (limbs reps bits : Nat) (h : bits ≤ 256)
    (hs : Out → List H)
    (P : OracleComp (Socket.TwoSpec H BindingDigest (DeviceDerivationAddress limbs reps) FieldWord) Out)
    (qH qG n : Nat) (hr : IsQueryBoundP P (· matches .inl (.inr _)) qH)
    (hd : IsQueryBoundP P (· matches .inr _) qG) (hn : ∀ o, (hs o).length ≤ n) :
    letI : MeasurableSpace (Out × List (BindingDigest × ChallengeWords p limbs reps bits)) := ⊤
    let project := fun x : Out × List (BindingDigest × RawDeviceDerivations limbs reps) =>
      (x.1, x.2.map (projectDeviceTuple p limbs reps bits (by omega)))
    measureETVDist (project <$> Socket.twoExp hs P) (project <$> Socket.tupleExp hs P) ≤
      ((qH + n) * (qH + n + qG) : ℝ≥0∞) / Fintype.card BindingDigest := by
  dsimp only
  let : MeasurableSpace (Out × List (BindingDigest × RawDeviceDerivations limbs reps)) := ⊤
  let : MeasurableSpace (Out × List (BindingDigest × ChallengeWords p limbs reps bits)) := ⊤
  refine (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans ?_
  refine Socket.derivedBridge (H := H) (Root := BindingDigest)
    (I := DeviceDerivationAddress limbs reps) (SubI := FieldWord) hs P qH qG n ?_ ?_ hn
  · convert hr using 1
    funext x
    rcases x with (a | b) | c <;> rfl
  · convert hd using 1
    funext x
    rcases x with (a | b) | c <;> rfl

end DeviceBinding
