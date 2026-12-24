import CredProofs.Security.Concrete.BbsPort
import CredProofs.Schemes.Visible

/-! §VII.A. Choose an auxiliary typed BBS registration internally, for privacy only. Its generators have public relations and provide no security premise for issuance. -/
namespace CredProofs.Security.Concrete.AuxiliaryIssuer
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair
noncomputable section
variable {G N : Type} [AddCommGroup G] [Module Fr G]
  (s : Setup G)

/-- This pairing is only used to compare two empty-source laws. -/
def action : G →ₗ[Fr] Fr →ₗ[Fr] G where
  toFun x := LinearMap.toSpanSingleton Fr G x
  map_add' x y := by apply LinearMap.ext; intro a; exact smul_add a x y
  map_smul' a x := by apply LinearMap.ext; intro b; exact smul_comm b a x

def aux (N : Type) (a : Fr) : BbsPort.Config G Fr G N (Fr × N × Fr × (Fin 2 → G)) where
  toSetup := s
  e := action
  bp := 1
  P := a • s.h
  Q := s.h
  Y := fun _ => s.h
  domain := id
  hash pk n d C := (pk,n,d,C)

/-- One issuer choice works for the two records together. At most two
    of the three candidate offsets are excluded. -/
theorem existsBoth (N : Type) (hh : s.h ≠ 0) (m u : Vector6) :
    ∃ (b : BbsPort.Config G Fr G N (Fr × N × Fr × (Fin 2 → G))) (k : Frˣ) (z : G × G),
      b.toSetup = s ∧ Visible.linked k.val z ∧ b.bp ≠ 0 ∧ b.P ≠ 0 ∧ b.Y 0 ≠ 0 ∧
        BbsPort.num b (k.val • b.bp) m ≠ 0 ∧ BbsPort.num b (k.val • b.bp) u ≠ 0 := by
  let value := fun a => BbsPort.num (aux s N a) ((1 : Fr) • (1 : Fr))
  have unique (v : Vector6) (i j : Fr) (hi : value i v = 0) (hj : value j v = 0) : i = j :=
    smul_left_injective Fr hh (add_right_cancel (add_right_cancel
      (show i • s.h + ((1 : Fr) • (1 : Fr)) • s.h + (∑ l, v l • s.h) =
        j • s.h + ((1 : Fr) • (1 : Fr)) • s.h + (∑ l, v l • s.h) from hi.trans hj.symm)))
  have choose : ∃ a : Fr, a ≠ 0 ∧ value a m ≠ 0 ∧ value a u ≠ 0 := by
    by_contra! h
    have bad (a : Fr) (ok : a ≠ 0) : value a m = 0 ∨ value a u = 0 :=
      or_iff_not_imp_left.mpr (h a ok)
    rcases bad 1 one_ne_zero with h1|h1 <;>
      rcases bad 2 (by decide) with h2|h2 <;>
      rcases bad 3 (by decide) with h3|h3 <;>
      first | exact (by decide : (1 : Fr) ≠ 2) (unique _ _ _ h1 h2) |
        exact (by decide : (2 : Fr) ≠ 3) (unique _ _ _ h2 h3) |
        exact (by decide : (1 : Fr) ≠ 3) (unique _ _ _ h1 h3)
  obtain ⟨a,pos,h1,h2⟩ := choose
  exact ⟨aux s N a,1,(s.h,(1 : Fr) • s.h),rfl,⟨hh,rfl⟩,one_ne_zero,
    smul_ne_zero pos hh,hh,h1,h2⟩
end

end CredProofs.Security.Concrete.AuxiliaryIssuer
