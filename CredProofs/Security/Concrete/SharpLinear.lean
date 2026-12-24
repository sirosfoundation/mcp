import CredProofs.Security.Concrete.Wiring
import CredProofs.Security.Concrete.SharpFrame

/-! App. D. Distinct challenges with identical first messages represent the public target under the linear response map. -/
namespace CredProofs.Security.Concrete.SharpLinear
open OracleComp ENNReal Schemes Primitives

noncomputable section

theorem linear {F V T : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup T]
    [Module F T] (L : V →ₗ[F] T) (target : T) (p q : F × V)
    (first : L p.2 - p.1 • target = L q.2 - q.1 • target) (ne : p.1 ≠ q.1) :
    L (Readers.diff p q) = target := by
  have eq : L p.2 - L q.2 = (p.1-q.1) • target := by
    rw [sub_smul,sub_eq_sub_iff_add_eq_add]
    simpa only [add_comm] using sub_eq_sub_iff_add_eq_add.mp first
  rw [Readers.diff,map_smul,map_sub,eq,inv_smul_smul₀ (sub_ne_zero.mpr ne)]

end
open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.SharpFrame
variable (s : Config G N D)
open Concrete.NativeRead Concrete.Wiring Schemes.Readers

abbrev Image (G : Type) := G × G × Fr × (Fin 2 → G)
abbrev Response := Keyed.Response Fr 2
abbrev Transcript := Fr × Response

def representation (v : Body G) : Response →ₗ[Fr] Image G where
  toFun w :=
    let m := w.2.2.2.2.1
    (-w.1 • v.a + w.2.1 • v.d,
      w.2.2.1 • v.d - (∑ j, m j • s.Y j) + w.2.2.2.1 • s.H,
      m 0,commits s.toSetup m w.2.2.2.2.2)
  map_add' u w := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp only [Prod.fst_add,Prod.snd_add,neg_add,add_smul]
      abel
    · simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_smul,Finset.sum_add_distrib]
      abel
    · rfl
    · funext i
      simp only [Prod.fst_add,Prod.snd_add,commits,Relations.commitments,Pi.add_apply,add_smul]
      abel
  map_smul' t w := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,← mul_neg,mul_smul,smul_add,
        RingHom.id_apply]
    · simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,mul_smul,
        smul_add,smul_sub,Finset.smul_sum,RingHom.id_apply]
    · rfl
    · funext i
      simp only [Prod.smul_fst,Prod.smul_snd,commits,Relations.commitments,Pi.smul_apply,
        smul_eq_mul,mul_smul,smul_add,RingHom.id_apply]

def target (f : Header G N D G) (v : Body G) : Image G :=
  (v.b,s.B + v.blinded,f.disclosed,f.commitments)

def first (p : Packet G N D) :=
  representation s p.body p.validity.2 - p.validity.1 • target s p.header p.body

theorem holder (p q : Packet G N D)
    (same : address s p 0 = address s q 0) (ne : p.holder.1 ≠ q.holder.1) :
    (diff p.holder q.holder) • s.H = p.body.blinded := by
  change Query.holder p.header p.body (Keyed.holderFirst s.H p.body.blinded p.holder.1 p.holder.2) =
    Query.holder q.header q.body (Keyed.holderFirst s.H q.body.blinded q.holder.1 q.holder.2) at same
  obtain ⟨_,body,ha⟩ := Query.holder.inj same
  rw [← body] at ha
  exact linear (LinearMap.toSpanSingleton Fr G s.H) p.body.blinded p.holder q.holder ha ne

theorem validity (p q : Packet G N D)
    (same : address s p 1 = address s q 1) (ne : p.validity.1 ≠ q.validity.1) :
    representation s p.body (diff p.validity q.validity) = target s p.header p.body := by
  change Query.validity p.header p.body (first s p) =
    Query.validity q.header q.body (first s q) at same
  obtain ⟨hdr,body,ha⟩ := Query.validity.inj same
  unfold first at ha
  rw [← body,← hdr] at ha
  exact linear _ _ _ _ ha ne

end

end CredProofs.Security.Concrete.SharpLinear
