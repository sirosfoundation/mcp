import CredProofs.Security.Concrete.Scalars
import CredProofs.Schemes.Relations

/-! §VII. Six-coordinate registrations. Public score outputs retain the whole encoded row. The keyed score also needs the enrolled point. -/
namespace CredProofs.Security.Concrete.Registration
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars
noncomputable section

abbrev Vector6 := Fin 6 → Fr
abbrev PSKeys := Frˣ × (Fin 6 → Frˣ)

def prepend (x : Fr) (m : Fin 5 → Fr) : Vector6 := Fin.cons x m

noncomputable def fieldDraw : Law Fr := draw Fr

def seeds (m : Vector6) : Prop := m 1 ≠ 0 ∧ m 2 ≠ 0

def admits (m : Vector6) : Bool := decide (m 1 ≠ 0 ∧ m 2 ≠ 0)

theorem admission (m : Vector6) : admits m = true ↔ seeds m := by
  simp [admits,seeds]

theorem supported_key (k : Frˣ) : 0 < probability (draw Frˣ) (· = k) :=
  (prEvent_pos_iff _ _).mpr ⟨k,full k,rfl⟩

variable {G H D : Type} [AddCommGroup G] [DecidableEq G] [Module Fr G]
  [AddCommGroup H] [Module Fr H]

def ps (g : G) (h : H) (pair : G → H → D) :
    Provider PSKeys (H × (Fin 6 → H)) Vector6 (Vector6 × (G × G)) (G × G) Unit :=
  .ps id (draw Frˣ) g h pair id id id

def bbs (h : H) (pair : G → H → D) (P Q : G) (Y : Fin 6 → G) (domain : H → Fr) :
    Provider Frˣ H Vector6 ((Vector6 × (G × Fr)) ⊕ Fr ⊕ Vector6) (G × Fr) (G × G) :=
  .bbs id fieldDraw h pair P Q Y domain id id id id

def sharp (U H B : G) (Y : Fin 6 → G) (g b : G) :
    Provider Frˣ G (G × Vector6) (Residuals.Returned Fr G) (G × Fr) Unit :=
  .sharp id fieldDraw U H B Y g b id id id

omit [DecidableEq G] in
theorem ps_fits (g : G) (h : H) (pair : G → H → D) (hg : g ≠ 0) (hh : h ≠ 0) :
    (ps g h pair).fits .ps ∧ (ps g h pair).order = scalarOrder := by
  dsimp only [ps, Provider.ps]
  exact ⟨⟨rfl,Function.bijective_id,atoms Frˣ,hg,hh⟩,order⟩

theorem bbs_fits (h : H) (pair : G → H → D) (P Q : G) (Y : Fin 6 → G)
    (domain : H → Fr) (hh : h ≠ 0) (hy : Y 0 ≠ 0) :
    (bbs h pair P Q Y domain).fits .bbs ∧ (bbs h pair P Q Y domain).order = scalarOrder := by
  dsimp only [bbs, Provider.bbs]
  exact ⟨⟨rfl,Function.bijective_id,atoms Fr,hh,hy⟩,order⟩

theorem sharp_fits (U H B : G) (Y : Fin 6 → G) (g b : G)
    (hu : U ≠ 0) (hh : H ≠ 0) (hb : b ≠ 0) (different : U ≠ H) :
    (sharp U H B Y g b).fits .keyed ∧ (sharp U H B Y g b).fits .multiple ∧
    (sharp U H B Y g b).order = scalarOrder := by
  dsimp only [sharp, Provider.sharp]
  exact ⟨⟨Or.inl rfl,Function.bijective_id,atoms Fr,different,hu,hh,hb,Function.injective_id⟩,
   ⟨Or.inr rfl,Function.bijective_id,atoms Fr,different,hu,hh,hb,Function.injective_id⟩,order⟩

end

end CredProofs.Security.Concrete.Registration
