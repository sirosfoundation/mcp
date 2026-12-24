import CredProofs.Security.Concrete.BbsRead
import CredProofs.Security.Concrete.PublicService

/-! §VII.B. The reader output is scored with the same registration as the signing service. The issuer tests do not require a fabricated authentication. -/
namespace CredProofs.Security.Concrete.BbsScoring
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G H T N D : Type} [AddCommGroup G] [Module Fr G]
  [AddCommGroup H] [Module Fr H] [AddCommGroup T] [Module Fr T]
open Concrete.BbsPort
variable (s : Config G H T N D)
open Concrete.PublicScore
variable [DecidableEq G]

def registration := bbs s.bp (pairing s) s.P s.Q s.Y s.domain

theorem score (nd : ∀ a, s.e a s.bp = 0 → a = 0)
    (k : Frˣ) (rows : List Vector6) (r : Report (G × Fr) BbsPort.Exception)
    (w : won (BbsPort.inputs s) (k.val • s.bp) rows r) :
    (registration s).win k rows r := by
  refine ⟨0,?_⟩
  rcases r with ⟨m,sig⟩|y|m
  · have h : Relations.bbsCheck (pairing s) s.bp (k.val • s.bp)
        (num s (k.val • s.bp)) m sig ∧ m ∉ rows := w
    change _ ∧ id m ∉ rows.map id
    rw [List.map_id]
    exact h
  · change BbsPort.exceptional s (k.val • s.bp) (.inl y) at w
    obtain ⟨a,ne,zero⟩ := w
    change (k.val + y) = 0
    rw [← add_smul,map_smul] at zero
    exact (smul_eq_zero.mp zero).resolve_right (fun h => ne (nd a h))
  · exact w

theorem signed (k : Frˣ) (m : Vector6) (a : G × Fr)
    (out : possible ((registration s).sign k m) (some a)) :
    Relations.bbsCheck (pairing s) s.bp ((registration s).publish k)
      (num s ((registration s).publish k)) m a := by
  let k₀ := Relations.bbsKey s.bp k
  let B := num s k₀
  change possible (BBS.draw (draw Fr) B k.val m) (some a) at out
  have eq := Security.Honest.BBSPoints.issued _ _ _ _ _ out
  have nz : B m ≠ 0 := by
    rw [possible,BBS.draw,support_map] at out
    obtain ⟨z,_,e⟩ := out
    intro h
    simp [BBS.response,h] at e
  have ok := Security.Honest.BBSPoints.verify (pairing s) s.bp k B m a 1 1
    (bilinear_pair s) nz eq
  exact ok.2.2.2.1

theorem issued (k : Frˣ) (m : Vector6) (a : G × Fr)
    (out : possible ((registration s).sign k m) (some a)) :
    (PublicSlots.protocol (BbsPort.inputs s)).issued ((registration s).publish k) m :=
  ⟨a,signed s k m a out⟩

end

end CredProofs.Security.Concrete.BbsScoring
