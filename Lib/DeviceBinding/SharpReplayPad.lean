-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayPositions
import DeviceBinding.ChallengeBridge

/-! A fixed three-slot positional program. The wallet sees every
old word verbatim. The verifier's additional positional reads at those
slots are independent of all visible words. No wallet coins are redrawn. -/

namespace DeviceBinding.SharpDate.Replay.HonestRun.Pad
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (old : Fin 3 → Option FieldWord)

def visible (a : Words) : Words := fun i => (old i).getD (a i)

abbrev accept (a : Words) : Prop := ∀ i, (old i).getD (a i) = a i

def occupied : Finset (Fin 3) := Finset.univ.filter fun i => (old i).isSome

noncomputable def price : ℝ≥0∞ :=
  ((Fintype.card FieldWord : ℝ≥0∞) ^ (occupied old).card)⁻¹

private theorem restrict {D I : Type} [Fintype D]
    [SampleableType (D → FieldWord)] [SampleableType (I → FieldWord)]
    (loc : I → D) (inj : Function.Injective loc) :
    (fun c : D → FieldWord => c ∘ loc) <$> ($ᵗ (D → FieldWord)) =ᵈ ($ᵗ (I → FieldWord)) := by
  classical
  let e := (Equiv.piEquivPiSubtypeProd (fun x => x ∈ Set.range loc) (fun _ => FieldWord)).trans
    (Equiv.prodCongr ((Equiv.ofInjective loc inj).symm.arrowCongr (Equiv.refl FieldWord))
      (Equiv.refl _))
  exact uniform_projection_of_equiv e

private def mix (ab : Words × Words) : Words × Words :=
  (fun i => if (old i).isSome then ab.2 i else ab.1 i,
   fun i => if (old i).isSome then ab.1 i else ab.2 i)

private theorem involution : Function.Involutive (mix old) := by
  intro ab
  apply Prod.ext <;> funext i <;> cases h : old i <;> simp [mix,h]

private theorem mixed (ab : Words × Words) :
    (visible old (mix old ab).1,decide (accept old (mix old ab).1)) =
      (visible old ab.1,decide (accept old ab.2)) := by
  apply Prod.ext
  · funext i
    cases h : old i <;> simp [visible,mix,h]
  · apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff,decide_eq_true_iff]
    refine forall_congr' fun i => ?_
    cases h : old i <;> simp [mix,h]

theorem price_words : Pr{let c ← $ᵗ Words}[accept old c] = price old := by
  let S := occupied old
  let f : ↥S → FieldWord := fun i => (old i.val).getD default
  have eq (a : Words) : accept old a ↔ (a ∘ (Subtype.val : ↥S → Fin 3)) = f := by
    constructor
    · intro yes
      funext i
      have h : (old i.val).isSome := (Finset.mem_filter.mp i.property).2
      have keep := yes i.val
      cases hi : old i.val with
      | none => simp [hi] at h
      | some b => simpa [f,hi] using (show (old i.val).getD (a i.val) = a i.val from keep).symm
    · intro he i
      cases hi : old i with
      | none => rfl
      | some b =>
        let j : ↥S := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [hi]⟩⟩
        simpa [j,f,hi] using (congrFun he j).symm
  have law := (restrict (Subtype.val : ↥S → Fin 3) Subtype.val_injective).prEvent_eq
    (fun z => z = f)
  rw [prEvent_map,SampleableType.prEvent_uniformSample_eq_singleton] at law
  rw [prEvent_congr _ _ _ eq,law]
  simp only [Fintype.card_fun,Fintype.card_coe,Nat.cast_pow,S,price]

variable (loc : Fin 3 → Fin 9) (inj : Function.Injective loc)
include inj

theorem split :
    (fun c : Row => (visible old (c ∘ loc),decide (accept old (c ∘ loc)))) <$> ($ᵗ Row) =ᵈ
      (do let a ← $ᵗ Words
          let extra ← $ᵗ Words
          pure (visible old a,decide (accept old extra))) := by
  let e : (Words × Words) ≃ (Words × Words) :=
    ⟨mix old,mix old,involution old,involution old⟩
  have law := ((restrict loc inj).trans (uniform_projection_of_equiv e).symm).map
    (fun a => (visible old a,decide (accept old a)))
  rw [Functor.map_map,Functor.map_map] at law
  have E : (fun ab => (visible old (e ab).1,decide (accept old (e ab).1))) =
      fun ab : Words × Words => (visible old ab.1,decide (accept old ab.2)) :=
    funext (mixed old)
  rw [E, SampleableType.uniformSample_prod_eq_bind Words Words] at law
  simp only [map_bind,map_pure] at law
  exact law

theorem accepted :
    Pr{let c ← $ᵗ Row}[∀ i, (old i).getD (c (loc i)) = c (loc i)] = price old := by
  have law := (restrict loc inj).prEvent_eq (accept old)
  rw [prEvent_map] at law
  exact law.trans (price_words old)

end DeviceBinding.SharpDate.Replay.HonestRun.Pad
