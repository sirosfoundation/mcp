import CredProofs.Security.Concrete.PsPort
import CredProofs.Security.Concrete.Wiring
import CredProofs.Security.Concrete.Representation

/-! App. C. Extract all six messages, both openings and an actual PS authentication from the original pair of points. -/
namespace CredProofs.Security.Concrete.PsRead
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G H T N D : Type} [AddCommGroup G] [Module Fr G]
  [AddCommGroup H] [Module Fr H] [AddCommGroup T] [Module Fr T]
open Concrete.PsPort
variable (s : Config G H T N D)

open Concrete.PublicScore
def relation (pk : Key H) (a : G) : Response →ₗ[Fr] Image T G where
  toFun := PS.image (pairing s) s.bp pk s.g s.h a overlap.positions
  map_add' v w := by
    simpa only [one_smul] using (Security.Honest.Pairing.represent (pairing s) s.bp a pk
      s.g s.h overlap.positions w v 1 (bilinear_pair s))
  map_smul' t v := by
    have hz : PS.image (pairing s) s.bp pk s.g s.h a overlap.positions
        (0 : Response) = 0 := by
      refine Prod.ext ?_ (Prod.ext rfl (funext fun i => ?_))
      · change s.e a (∑ j, (0 : Fr) • pk.2 j) + (0 : Fr) • s.e a s.bp = 0
        simp
      · change (0 : Fr) • s.g + (0 : Fr) • s.h = 0
        simp
    simpa only [zero_add,hz,RingHom.id_apply] using
      (Security.Honest.Pairing.represent (pairing s) s.bp a pk s.g s.h
        overlap.positions v 0 t (bilinear_pair s))

def target (f : Frame H N D G) (v : G × G) : Image T G :=
  (pairing s v.2 s.bp - pairing s v.1 f.context.1,f.disclosed,f.commitments)

theorem represents (f : Frame H N D G) (v : G × G) (r : Response)
    (nz : v.1 ≠ 0) (eq : relation s f.context v.1 r = target s f v) :
    linked (PsPort.inputs s) f (unpack v r) := by
  obtain ⟨eq₁,eq₂,eq₃⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj
  refine ⟨⟨nz,?_⟩,eq₂,eq₃⟩
  change s.e v.1 (∑ j, r.1 j • f.context.2 j) + r.2.1 • s.e v.1 s.bp =
    s.e v.2 s.bp - s.e v.1 f.context.1 at eq₁
  change s.e v.1 (f.context.1 + ∑ j, r.1 j • f.context.2 j) = s.e (v.2 - r.2.1 • v.1) s.bp
  rw [map_add,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply]
  rw [eq_sub_iff_add_eq,add_comm (s.e v.1 f.context.1),add_right_comm,eq₁,sub_add_cancel]

theorem credential : PublicSlots.credential (PsPort.inputs s) := by
  intro f p q u v h j eq ne
  have a : PS.accepts decode p.points.1 p.c u := h
  have b : PS.accepts decode q.points.1 q.c v := j
  have same : first s f p = first s f q := eq
  obtain ⟨pts,body⟩ := Prod.mk.inj same
  apply represents s _ _ _ a.1
  unfold PS.reconstruct at body
  rw [← pts] at body
  exact Representation.linear _ _ _ _ body (by rw [a.2,b.2]; exact ne)

end

end CredProofs.Security.Concrete.PsRead
