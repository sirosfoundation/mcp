import CredProofs.Security.Privacy.Source
import CredProofs.Schemes.OnePass
import CredProofs.Schemes.Supply
import CredProofs.Lemmas.Probability.Independent

/-! §VII.D. A prior address fixes one coordinate before the draw. Keep both tables even when the last stage refuses. -/
namespace CredProofs.Security.Privacy.Once
open OracleComp ENNReal Schemes Primitives

open Schemes.OnePass Lemmas.Probability.Expectation Lemmas.Probability.Bind
open Lemmas.Probability.Events Lemmas.Probability.Independent

theorem by_pin {X Y : Type} (p : Law X) (k : X → Law Y) (event : Y → Prop)
    (fixed : X → Prop) (h : ∀ x y, possible (k x) y → event y → fixed x) :
    probability (p >>= k) event ≤ probability p fixed := by
  rw [bind_probability,← charge]
  apply monotone
  intro x _
  by_cases ok : fixed x
  · rw [fee_true ok]
    exact prEvent_le_one _
  · rw [fee_false ok]
    refine (prob_mono (k x) (F := fun _ => False) (fun y hy ey => ok (h x y hy ey))).trans ?_
    simp [probability]

theorem one_pass :
  ∀ {A B W F T P : Type} [DecidableEq A] [DecidableEq B] [Fintype F]
    (field : Law F) (table : Table (B ⊕ A) W) (old : List (B ⊕ A))
    (pin : B ⊕ A → Fin 2 × F) (enabled : (Fin 2 → F) → Bool)
    (first : (Fin 2 → F) → Law (T × (Fin 3 → A × W)))
    (last : (Fin 2 → F) → T → Law (Option ((B × W) × P)))
    (real : OnePass.Attempt (B ⊕ A) W P →
      Law ((Option P × Option Bool) × Table (B ⊕ A) W × Table (B ⊕ A) W)),
    uniform field → 0 < Fintype.card F → Oracle.consistent table →
    (∀ a, (table a).isSome → a ∈ old) →
    (∀ a ∈ old, ∀ ρ z, possible (OnePass.emptyDraw (pure ρ) enabled first last) z →
      OnePass.asks z a → ρ (pin a).1 = (pin a).2) →
    (∀ z, ¬ OnePass.contact table z → sameLaw (real z) (OnePass.simulate (pure z) table)) →
    let draws := independent 2 (X := fun _ => F) (fun _ => field)
    let law := OnePass.emptyDraw draws enabled first last
    probability law (OnePass.contact table) ≤ (old.length : Cost) / Fintype.card F ∧
    distance (law >>= real) (OnePass.simulate law table) ≤ (old.length : Cost)/Fintype.card F := by
  intro A B W F T P _ _ _ field table old pin enabled first last real uniform _ _ cover link off
  let draws := independent 2 (X := fun _ => F) (fun _ => field)
  let law := emptyDraw draws enabled first last
  let α : Cost := (Fintype.card F : Cost)⁻¹
  have item (a) (ha : a ∈ old) : probability law (fun z => asks z a) ≤ α := by
    let atA := fun ρ : Fin 2 → F => ρ (pin a).1
    have pe : atA <$> draws =ᵈ field :=
      coordinate_law (Y:=fun _ : Fin 2 => F) (fun _ => field) (pin a).1
    have fixed : probability draws (fun ρ => atA ρ = (pin a).2) = α := by
      have h := pe.prEvent_eq (· = (pin a).2)
      rw [prEvent_map] at h
      exact h.trans (uniform _)
    rw [← fixed]
    apply by_pin
    intro ρ z h hz
    exact link a ha ρ z (by simpa only [emptyDraw,pure_bind] using h) hz
  have price : probability law (contact table) ≤ (old.length : Cost) / Fintype.card F := by
    rw [div_eq_mul_inv]
    refine le_trans ?_ (over_list law old (fun a z => asks z a) α item)
    apply prob_mono
    rintro z _ ⟨a,prior,asked⟩
    exact ⟨a,cover a prior,asked⟩
  refine ⟨price,?_⟩
  let kernel := fun z : Attempt (B ⊕ A) W P => simulate (pure z) table
  have eq : simulate law table = law >>= kernel := by
    simp only [kernel,simulate,pure_bind]
  rw [eq]
  exact (Source.clip law _ real kernel (fun z _ => off z)).trans price

end CredProofs.Security.Privacy.Once
