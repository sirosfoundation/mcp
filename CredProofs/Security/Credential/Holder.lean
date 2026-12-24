import CredProofs.Schemes.Residuals
import CredProofs.Schemes.Readers
import CredProofs.Schemes.Layouts

/-! §VII.C. Separate the two challenge differences and keep the holder and vector in one successful row. -/
namespace CredProofs.Security.Credential.Holder
open OracleComp ENNReal Schemes Primitives

open Schemes.Readers

theorem honest {F V : Type} [Field F] [AddCommGroup V] [Module F V] (mask secret : V)
    (u v : F) (ne : u ≠ v) : diff (ScalarMask.response mask secret u)
      (ScalarMask.response mask secret v) = secret := by
  simp only [diff,ScalarMask.response,add_sub_add_left_eq_sub,← sub_smul,inv_smul_smul₀ (sub_ne_zero.mpr ne)]

theorem recover :
  ∀ {F G W : Type} [Field F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (B H g b : G) (Y : Fin 6 → G) (tag : G) (e h : F) (m : Fin 6 → F)
    (i j : Fˣ) (shift : F) (ρ : Fin 2 → F) (s : F) (mask : Readers.Secrets F 6 2)
    (decode : W → F) (a a' c c' : W),
    Readers.compatible decode a a' → Readers.compatible decode c c' →
    let A := (Keyed.points B H g b Y tag e h m i j shift ρ).1
    let play := Keyed.transcripts m e h i j shift ρ s mask
    let u := play (decode a) (decode c)
    let v := play (decode a') (decode c')
    Readers.readCore A u.1 v.1 u.2 v.2 = .inl (tag,e,h,m,ρ) := by
  intro F G W _ _ _ _ B H g b Y tag e h m i j shift ρ s mask decode a a' c c' ha hc
  dsimp only [Keyed.transcripts,Keyed.points,readCore]
  simp only [honest _ _ _ _ ha,honest _ _ _ _ hc,i.ne_zero,inv_ne_zero j.ne_zero,ite_false,add_sub_cancel_right]
  rw [← mul_smul,div_eq_mul_inv, mul_assoc, ← mul_assoc (i.val)⁻¹, inv_mul_cancel₀ i.ne_zero, one_mul, inv_mul_cancel₀ j.ne_zero, one_smul]

theorem explain :
  ∀ {F G R : Type} [Field F] [AddCommGroup G] [Module F G]
    (U H B g b : G) (Y : Fin 6 → G) (x : F) (z : Residuals.Returned F G)
    (v : Residuals.Candidate F G) (enc : R → F) (ok : R → Prop)
    (log : List (G × (Fin 6 → R))) (m : Fin 6 → R),
    z.core = some (.inl v) → v.tag ≠ 0 → x + v.exponent ≠ 0 →
    (x + v.exponent) • v.tag = Keyed.numerator B Y (v.holder • H) v.values →
    v.values = Relations.ordered enc id m →
    (∀ i, ok (m i)) → (∀ r ∈ log, ∀ i, ok (r.2 i)) →
    ¬ Residuals.tests U H (x • U) B Y g b x
      (log.map (fun r => (r.1, Relations.ordered enc id r.2))) z 0 →
    let rows := log.map (fun r => (r.1, Relations.ordered enc id r.2))
    Keyed.sameSubject H rows v.holder v.values ∧
    ((faithful ok enc → sameRow log (v.holder • H) m) ∧
      (sameRow log (v.holder • H) m ∨
        ∃ r ∈ log, r.1 = v.holder • H ∧ ∃ i, Readers.collision enc (m i) (r.2 i))) := by
  intro F G R _ _ _ U H B g b Y x z v enc ok log m core tag den eq values valid previous no
  have pair : Keyed.sameSubject H (log.map (fun r => (r.1,Relations.ordered enc id r.2)))
      v.holder v.values := by
    by_contra absent
    exact no ⟨v,core,tag,den,eq,absent⟩
  refine ⟨pair,?_⟩
  obtain ⟨r,hr,he⟩ := List.mem_map.mp pair
  have hp := congrArg Prod.fst he
  have hv := congrArg Prod.snd he
  change r.1 = v.holder • H at hp
  change Relations.ordered enc id r.2 = v.values at hv
  rw [values] at hv
  have same (i) : enc (m i) = enc (r.2 i) := (congrFun hv i).symm
  have matched (eqm : m = r.2) : sameRow log (v.holder • H) m := by
    unfold sameRow
    rw [← hp,eqm]
    exact hr
  constructor
  · intro inj
    exact matched (funext fun i => inj _ _ (valid i) (previous r hr i) (same i))
  · by_cases eqm : m = r.2
    · exact .inl (matched eqm)
    · obtain ⟨i,ne⟩ := Function.ne_iff.mp eqm
      exact .inr ⟨r,hr,hp,i,ne,same i⟩

end CredProofs.Security.Credential.Holder
