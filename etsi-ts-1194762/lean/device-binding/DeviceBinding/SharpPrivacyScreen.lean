-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestWallet

/-! An analytical screening identity on three tagged field words. An
occupied cell retains the guessed word only on exact agreement with
the old reply. A free cell instead tests a fresh uniform word against
zero. This gives one common positive price for each of the three cells.
These are probability identities, with no efficiency claim. -/

namespace DeviceBinding.SharpDate.Privacy.Screen
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {A : Type}

def draw (o : Option FieldWord) : ProbComp FieldWord :=
  match o with
  | none => $ᵗ FieldWord
  | some x => pure x

private def pay (k : ProbComp (Option A)) : ProbComp (Option A) := do
  let u ← $ᵗ FieldWord
  if u = 0 then k else pure none

private def gate (o : Option FieldWord) (x : FieldWord)
    (k : ProbComp (Option A)) : ProbComp (Option A) :=
  match o with
  | none => pay k
  | some a => if x = a then k else pure none

def screen (p q r : Option FieldWord) (x y z : FieldWord) (out : A) :
    ProbComp (Option A) :=
  gate p x (gate q y (gate r z (pure (some out))))

def priced (out : A) : ProbComp (Option A) :=
  screen none none none 0 0 0 out

private theorem commute {B : Type} (p : Option FieldWord) (x : FieldWord)
    (M : ProbComp B) (k : B → ProbComp (Option A)) (L : ProbComp (Option A))
    (h : (M >>= k) =ᵈ L) :
    (M >>= fun y => gate p x (k y)) =ᵈ gate p x L := by
  cases p with
  | some t =>
    by_cases hit : x = t
    · simpa only [gate,ite_eq_left hit] using h
    · simp only [gate,ite_eq_right hit]
      exact EvalDistEq.bind_const _ _
  | none =>
    simp only [gate,pay]
    refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
    apply EvalDistEq.bind_right
    intro w
    by_cases zero : w = 0
    · simpa only [ite_eq_left zero] using h
    · simp only [ite_eq_right zero]
      exact EvalDistEq.bind_const _ _

private theorem replace (p : Option FieldWord)
    (f g : FieldWord → ProbComp (Option A)) (h : ∀ a, f a =ᵈ g a) :
    (do let x ← $ᵗ FieldWord; gate p x (f x)) =ᵈ (do let x ← draw p; pay (g x)) := by
  cases p with
  | none =>
    refine EvalDistEq.bind_right _ fun x => ?_
    refine EvalDistEq.bind_right _ fun w => ?_
    by_cases e : w = 0
    · simpa only [ite_eq_left e] using h x
    · simp only [ite_eq_right e]
      exact EvalDistEq.refl _
  | some a =>
    let e := Equiv.swap (0 : FieldWord) a
    have swap := (SampleableType.map_uniformSample_evalDistEq_of_bijective e.bijective).bind_left
      (fun x => gate (some a) x (f x))
    refine swap.symm.trans ?_
    rw [bind_map_left,draw,pure_bind]
    unfold pay
    refine EvalDistEq.bind_right _ fun w => ?_
    by_cases zero : w = 0
    · subst w
      simpa only [gate,e,Equiv.swap_apply_left,ite_true] using h a
    · have diff : e w ≠ a := fun e' =>
        zero (e.injective (e'.trans (Equiv.swap_apply_left _ _).symm))
      simp only [gate,ite_eq_right diff,ite_eq_right zero]
      exact EvalDistEq.refl _

private theorem nest (p q r : Option FieldWord) (X Y Z : ProbComp FieldWord)
    (f : FieldWord → FieldWord → FieldWord → A) :
    (do let x ← X; let y ← Y; let z ← Z; screen p q r x y z (f x y z)) =ᵈ
      (do let x ← X
          gate p x (do let y ← Y
                       gate q y (do let z ← Z
                                    gate r z (pure (some (f x y z)))))) := by
  apply EvalDistEq.bind_right
  intro x
  let g y z := gate r z (pure (some (f x y z)))
  let k y := gate q y (Z >>= g y)
  refine EvalDistEq.trans (my := Y >>= fun y => gate p x (k y)) ?_
    (commute p x Y k _ (EvalDistEq.refl _))
  apply EvalDistEq.bind_right
  intro y
  exact commute p x Z (fun z => gate q y (g y z)) (k y)
    (commute q y Z (g y) _ (EvalDistEq.refl _))

theorem triple (p q r : Option FieldWord) (f : FieldWord → FieldWord → FieldWord → A) :
    (do let x ← $ᵗ FieldWord; let y ← $ᵗ FieldWord; let z ← $ᵗ FieldWord
        screen p q r x y z (f x y z)) =ᵈ
    (do let x ← draw p; let y ← draw q; let z ← draw r; priced (f x y z)) := by
  refine (nest p q r _ _ _ f).trans ?_
  refine EvalDistEq.trans ?_ (nest none none none (draw p) (draw q) (draw r) f).symm
  apply replace p
  intro x
  apply replace q
  intro y
  apply replace r
  exact fun _ => EvalDistEq.refl _

private theorem charged (k : ProbComp (Option A)) (a : A) :
    Pr{let y ← pay k}[y = some a] =
      (Fintype.card FieldWord : ℝ≥0∞)⁻¹ * Pr{let y ← k}[y = some a] := by
  rw [pay,prEvent_bind_eq_sum_fintype, Finset.sum_eq_single 0]
  · simp only [ite_true,SampleableType.prEvent_uniformSample_eq_singleton]
  · intro b _ ne
    rw [ite_eq_right ne]
    apply mul_eq_zero_of_right
    exact (prEvent_eq_zero_iff _ _).mpr (by simp)
  · intro hn
    exact (hn (Finset.mem_univ _)).elim

private theorem charged_three (L : ProbComp A) (a : A) :
    Pr{let y ← L >>= priced}[y = some a] =
      (Fintype.card FieldWord : ℝ≥0∞)⁻¹ *
        ((Fintype.card FieldWord : ℝ≥0∞)⁻¹ *
          ((Fintype.card FieldWord : ℝ≥0∞)⁻¹ * Pr{let y ← L}[y = a])) := by
  have base : (L >>= fun b => pure (some b)) =ᵈ (some <$> L) := by
    rw [map_eq_bind_pure_comp]
    exact EvalDistEq.refl _
  have move : (L >>= priced) =ᵈ pay (pay (pay (some <$> L))) :=
    commute none 0 L _ _ (commute none 0 L _ _ (commute none 0 L _
      _ base))
  rw [move.prEvent_eq,charged,charged,charged,prEvent_map]
  simp only [Option.some.injEq]

private theorem uncharge {x y : ℝ≥0∞}
    (h : (Fintype.card FieldWord : ℝ≥0∞)⁻¹ * x =
      (Fintype.card FieldWord : ℝ≥0∞)⁻¹ * y) : x = y := by
  have h' := congrArg (fun z : ℝ≥0∞ => (Fintype.card FieldWord : ℝ≥0∞) * z) h
  have nz : (Fintype.card FieldWord : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  simpa only [← mul_assoc, ENNReal.mul_inv_cancel nz (ENNReal.natCast_ne_top _),
    one_mul] using h'

theorem cancel (L R : ProbComp A) (eq : (L >>= priced) =ᵈ (R >>= priced)) :
    L =ᵈ R := by
  apply evalDistEq_of_forall_prEvent_eq_output
  intro a
  have h := eq.prEvent_eq (fun y => y = some a)
  rw [charged_three,charged_three] at h
  exact uncharge (uncharge (uncharge h))

end DeviceBinding.SharpDate.Privacy.Screen
