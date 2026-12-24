import CredProofs.Security.Concrete.BbsPort
import CredProofs.Security.Concrete.Wiring
import CredProofs.Security.Concrete.Representation

/-! App. C.A. Both BBS reconstruction equations and the two Pedersen openings share the verifier challenge. -/
namespace CredProofs.Security.Concrete.BbsLinear
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G H T N D : Type} [AddCommGroup G] [Module Fr G]
  [AddCommGroup H] [Module Fr H] [AddCommGroup T] [Module Fr T]
open Concrete.BbsPort
variable (s : Config G H T N D)

def relation (a d : G) : Response →ₗ[Fr] Image G where
  toFun z := (z.1 • a + z.2.1 • d,
    z.2.2.1 • d + ∑ j : Fin 5, z.2.2.2.1 j • s.Y j.succ,
    Relations.commitments s.g s.h pos z.2.2.2.1 z.2.2.2.2)
  map_add' v w := by
    refine Prod.ext ?_ (Prod.ext ?_ (funext fun i => ?_)) <;>
      simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Relations.commitments,
        add_smul,Finset.sum_add_distrib] <;> abel
  map_smul' t v := by
    refine Prod.ext ?_ (Prod.ext ?_ (funext fun i => ?_)) <;>
      simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Relations.commitments,
        smul_eq_mul,smul_add,mul_smul,Finset.smul_sum,RingHom.id_apply]

def target (f : Header H N D G) (b : G) : Image G :=
  (-b,-known s f,f.commitments)

theorem representation (f : Header H N D G) (v : Body G) :
    first s f v =
      (v.a,v.b,v.d,relation s v.a v.d v.z - v.c • target s f v.b) := by
  simp only [first,BBS.reconstruct,relation,target,LinearMap.coe_mk,AddHom.coe_mk,
    Prod.mk_sub_mk,Prod.smul_mk,smul_neg,sub_neg_eq_add,add_assoc]
  refine congrArg (fun y : Image G => (v.a,v.b,v.d,y)) ?_
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> abel

theorem decoded (f : Header H N D G) (p q : Body G) (h : first s f p = first s f q)
    (ne : p.c ≠ q.c) :
    relation s p.a p.d (Readers.diff (p.c,p.z) (q.c,q.z)) = target s f p.b := by
  rw [representation,representation] at h
  obtain ⟨a,h⟩ := Prod.mk.inj h
  obtain ⟨b,h⟩ := Prod.mk.inj h
  obtain ⟨d,h⟩ := Prod.mk.inj h
  rw [← a,← b,← d] at h
  exact Representation.linear _ _ _ _ h ne

end

end CredProofs.Security.Concrete.BbsLinear
