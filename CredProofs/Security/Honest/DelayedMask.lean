import CredProofs.Security.Honest.Mask
import CredProofs.Lemmas.Probability.Rate

/-! App. E.C. Preparation, delayed mask sampling and the rate factor
    for an observable gate on any number of commitments. -/
namespace CredProofs.Security.Honest.DelayedMask
open OracleComp ENNReal Schemes Primitives
open Schemes.Honest Lemmas.Probability.Rate Lemmas.Probability.Events
noncomputable section

variable {F G : Type} [Field F] [Fintype F] [AddCommGroup G] [Module F G]
    {n : Nat} (field : Law F) (H g h : G) (v : Fˣ) (m : Fin n → F)
    {T R : Type} (p : Law T) (gate : T → Prop)
local notation "a₀" => (1 - (Fintype.card F : Cost)⁻¹)

/-- Only the preparation flag is projected. The continuation receives
    the original sample, including the actual commitment openings. -/
theorem factor (next : T → Law R) (accept : R → Prop) (q : Cost)
    (big : 1 < Fintype.card F) (uf : uniform field) (hn : H ≠ 0) (nz : h ≠ 0)
    (cyc : ∀ y : G, ∃ d : F, d • h = y)
    (prep : gate <$> p =ᵈ prepared field H g h v m)
    (each : ∀ a, possible p a → probability (next a) accept = fee (gate a) * q) :
    probability (p >>= next) accept = a₀^(n+1) * q := by
  have law := prep.prEvent_eq id
  rw [prEvent_map] at law
  rw [contingent _ _ _ _ _ each]
  exact congrArg (· * q) (law.trans
    (Security.Honest.Prepared.prepared_rate field H g h v m big uf hn nz cyc))

open scoped Classical in
/-- The mask is sampled only after a successful preparation. -/
def run (stop : T → Law R) (send : T → Pseudonym.Open F → Law R) : Law R :=
  p >>= fun a => if gate a then masks field >>= send a else stop a

omit [Fintype F] in
/-- A sufficient way to establish the preparation law. The local sample
    can include private coins. The proof never asks a public observer to
    recover these coins from the visible packet. -/
theorem projection (coins : T → F × (Fin n → F))
    (fresh : coins <$> p =ᵈ (do return (← field,← vector field n)))
    (test : ∀ a, possible p a → (gate a ↔ (v.val+(coins a).1) • H ≠ 0 ∧
      ∀ i, m i • g + (coins a).2 i • h ≠ 0)) :
    gate <$> p =ᵈ prepared field H g h v m := by
  let f (z : F × (Fin n → F)) := (v.val+z.1) • H ≠ 0 ∧ ∀ i, m i • g + z.2 i • h ≠ 0
  have law := fresh.map f
  rw [← comp_map] at law
  have eq : gate <$> p = (f ∘ coins) <$> p := by
    rw [map_eq_bind_pure_comp,map_eq_bind_pure_comp]
    apply OracleComp.bind_congr_of_forall_mem_support
    exact fun a ha => congrArg pure (propext (test a ha))
  rw [eq]
  simp only [map_bind,map_pure] at law
  exact law

end
end CredProofs.Security.Honest.DelayedMask
