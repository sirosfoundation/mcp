import CredProofs.Security.Concrete.RangeWallet

/-! App. E.C. Reconstruct the last digit point from the shifted public commitment, for each registered nonempty interval. -/
namespace CredProofs.Security.Concrete.RangeMask
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G] {d : Nat}
open Concrete.RangeFrame
variable (s : Config G N D d)
open Schemes.Date
def β (i : Fin (d+1)) : Fr := (weights d (s.hi-s.lo) i : Fr)
def fill (P : G) (v : Fin d → G) : Fin (d+1) → G :=
  Fin.snoc v ((β s (Fin.last d))⁻¹ • (P - ∑ i, β s i.castSucc • v i))

theorem unique (P : G) (v : Fin d → G) (z : Fin (d+1) → G)
    (shape : ∑ i, β s i • z i = P) (front : ∀ i, v i = z i.castSucc) (ok : Valid s) :
    fill s P v = z := by
  have nz : β s (Fin.last d) ≠ 0 := ok.2.2.2
  funext k
  refine Fin.lastCases ?_ (fun i => ?_) k
  · rw [fill,Fin.snoc_last,← shape,Fin.sum_univ_castSucc]
    simp only [front,add_sub_cancel_left, inv_smul_smul₀ nz]
  · rw [fill,Fin.snoc_castSucc,front]

def bit (m : Fr) (i : Fin (d+1)) : Fr :=
  if digits d (s.hi-s.lo) (m.val-s.lo) i then 1 else 0

def offset (m z : Fr) : Fin d → Fr := fun i => bit s m i.castSucc * z

def responses (m ρ : Fr) (l : Fin d → Fr) (c : Fr) : Responses Fr d :=
  let v := openings (weights d (s.hi-s.lo)) ρ l
  fun i => (c * bit s m i,c * v i,c * ((1-bit s m i) * v i))

def build (P : G) (t : Fin d → Fr) (a : Responses Fr d) (c : Fr) : Transcript Fr G d :=
  (c,fill s (P - (s.lo : Fr) • s.g) (fun i => t i • s.h),a)

theorem repair (m : Values) (ρ z : Fr) (a : Fin d → Fr) (u : Responses Fr d) (c : Fr)
    (rel : z • s.h = s.g) (ok : allowed s m) (valid : Valid s) :
    build s (m 3 • s.g + ρ • s.h) (a + offset s (m 3) z)
      (u + responses s (m 3) ρ a c) c =
      make s.g s.h s.lo s.hi (m 3).val ρ a u c := by
  have eq := (Security.Predicates.Interval.verify (fun _ : Unit => c) () s.lo s.hi
    (m 3).val s.g s.h ρ a u valid.1 valid.2.1 ok.1 ok.2 valid.2.2.1 valid.2.2.2).1.1.2.2.2
  rw [ZMod.natCast_zmod_val] at eq
  refine Prod.ext rfl (Prod.ext (unique s _ _ _ eq ?_ valid) rfl)
  intro i
  change (a i + bit s (m 3) i.castSucc * z) • s.h =
    bit s (m 3) i.castSucc • s.g + openings (weights d (s.hi-s.lo)) ρ a i.castSucc • s.h
  rw [add_smul,mul_smul,rel,openings,Fin.snoc_castSucc,add_comm]
end

end CredProofs.Security.Concrete.RangeMask
