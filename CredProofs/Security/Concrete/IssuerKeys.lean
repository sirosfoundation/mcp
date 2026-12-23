import CredProofs.Security.Concrete.Registration

/-! §VII.B. The seven independent nonzero issuer draws and the actual PS reply on the same encoded record. -/
namespace CredProofs.Security.Concrete.IssuerKeys
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration
noncomputable section

def psKeys : Law PSKeys := do
  let x ← draw Frˣ
  let y ← independent 6 (X := fun _ => Frˣ) (fun _ => draw Frˣ)
  return (x,y)

def plain (k : PSKeys) : Fr × (Fin 6 → Fr) := (k.1.val,fun i => (k.2 i).val)

theorem keyLaw : plain <$> psKeys = PS.key (draw Frˣ) := by
  simp only [psKeys,PS.key,map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def,plain]

theorem vector (n : Nat) (k : Fin n → Frˣ) :
    possible (independent n (X := fun _ => Frˣ) (fun _ => draw Frˣ)) k := by
  induction n with
  | zero =>
    simp only [possible,independent,mem_support_pure_iff]
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [possible,independent,mem_support_bind_iff]
    refine ⟨k 0,full _,?_⟩
    rw [mem_support_bind_iff]
    refine ⟨fun i => k i.succ,ih _,?_⟩
    rw [mem_support_pure_iff]
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j <;> rfl

theorem positive (k : PSKeys) : 0 < probability psKeys (· = k) := by
  refine (prEvent_pos_iff _ _).mpr ⟨k,?_,rfl⟩
  simp only [psKeys,mem_support_bind_iff,mem_support_pure_iff]
  exact ⟨k.1,full _,k.2,vector _ _,rfl⟩

theorem psRegistration {G H D : Type} [AddCommGroup G] [Module Fr G]
    [AddCommGroup H] [Module Fr H] (g : G) (h : H) (pair : G → H → D)
    (k : PSKeys) (m : Vector6) (hg : g ≠ 0) (hh : h ≠ 0) :
    let reg := ps g h pair
    reg.fits .ps ∧ reg.order = scalarOrder ∧
    0 < probability psKeys (· = k) ∧ reg.publish k = Relations.psKey h (plain k) ∧
    probability (reg.sign k m) (· = none) = 0 ∧
    ∀ a, possible (reg.sign k m) a → ∃ sig, a = some sig ∧ sig.1 ≠ (0 : G) := by
  have fit := ps_fits g h pair hg hh
  refine ⟨fit.1,fit.2,positive k,rfl,?_,?_⟩
  · change probability (some <$> PS.issue (draw Frˣ) g (plain k) m) (· = none) = 0
    simp [probability]
  · intro a ha
    change a ∈ support (some <$> PS.issue (draw Frˣ) g (plain k) m) at ha
    rw [support_map] at ha
    obtain ⟨sig,hs,rfl⟩ := ha
    simp only [PS.issue,mem_support_bind_iff,mem_support_pure_iff] at hs
    obtain ⟨u,_,rfl⟩ := hs
    exact ⟨_,rfl,smul_ne_zero u.ne_zero hg⟩

end

end CredProofs.Security.Concrete.IssuerKeys
