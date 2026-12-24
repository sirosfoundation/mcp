import CredProofs.Security.Concrete.NativePair

/-! App. C. The first fifteen digit points fix the last one by the weighted sum equation. -/
namespace CredProofs.Security.Concrete.DateRepair
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G : Type} [AddCommGroup G] [Module Fr G]

open Schemes.Date
abbrev Initial := Fin 15 → Fr
abbrev Masks := Responses Fr 15

def β (i : Fin 16) : Fr := (weights 15 40176 i : Fr)

def fill (P : G) (v : Fin 15 → G) : Fin 16 → G :=
  Fin.snoc v ((β (Fin.last 15))⁻¹ • (P - ∑ i, β i.castSucc • v i))

theorem unique (P : G) (v : Fin 15 → G) (z : Fin 16 → G)
    (shape : ∑ i, β i • z i = P) (front : ∀ i, v i = z i.castSucc) :
    fill P v = z := by
  have nz : β (Fin.last 15) ≠ 0 := by decide
  funext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · rw [fill,Fin.snoc_last,← shape,Fin.sum_univ_castSucc]
    simp only [front,add_sub_cancel_left, inv_smul_smul₀ nz]
  · rw [fill,Fin.snoc_castSucc,front]

def bit (m : Fr) (i : Fin 16) : Fr :=
  if digits 15 (40176-0) (m.val-0) i then 1 else 0

def offset (m d : Fr) : Initial := fun i => bit m i.castSucc * d

def responses (m ρ : Fr) (s : Initial) (c : Fr) : Masks :=
  let v := openings (weights 15 (40176-0)) ρ s
  fun i => (c * bit m i,c * v i,c * ((1-bit m i) * v i))

def build (h P : G) (t : Initial) (a : Masks) (c : Fr) : Transcript Fr G 15 :=
  (c,fill P (fun i => t i • h),a)

theorem repair (g h : G) (m ρ d : Fr) (a : Initial) (u : Masks) (c : Fr)
    (rel : d • h = g) (ok : m.val ≤ 40176) :
    build h (m • g + ρ • h) (a + offset m d) (u + responses m ρ a c) c =
      make g h 0 40176 m.val ρ a u c := by
  have eq := (Security.Predicates.Interval.verify (fun _ : Unit => c) () 0 40176
    m.val g h ρ a u (by decide) (by decide) (Nat.zero_le _) ok (by decide) (by decide)).1.1.2.2.2
  rw [ZMod.natCast_zmod_val,Nat.cast_zero,zero_smul,sub_zero] at eq
  refine Prod.ext rfl (Prod.ext (unique _ _ _ eq ?_) rfl)
  intro i
  change (a i + bit m i.castSucc * d) • h =
    bit m i.castSucc • g + openings (weights 15 40176) ρ a i.castSucc • h
  rw [add_smul,mul_smul,rel,openings,Fin.snoc_castSucc,add_comm]
end

end CredProofs.Security.Concrete.DateRepair
