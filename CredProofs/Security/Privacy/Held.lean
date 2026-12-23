import CredProofs.Security.Privacy.Source

/-! §VII.A. Price the persistent prior cells before the fresh draw, retaining the actual completed report. -/
namespace CredProofs.Security.Privacy.Held
open OracleComp ENNReal Schemes Primitives

open Model Lemmas.Probability.Distance Lemmas.Probability.Events Lemmas.Probability.Bind

theorem per_request :
  ∀ {A W G D R Digest B : Type} {o : Oracle A W} (h : History o)
    (b : Schemes.Transfer h G D R Digest) (r : Nat) (g : h.Public) (w : h.Credential)
    (q : h.Request) (t : Table A W) (s : Source B (Option (Visible.Atom G D R W))),
    0 < r → b.scope → Held.cover t (fun a => ∃ d, b.canAsk g q d a) (b.prior g q t) →
    s.supports (b.model g q) → s.error + s.missing ≤ ((2 : Cost)^250)⁻¹ →
    b.consistentDraw r g w q t s.retained →
    distance (h.showReal g w q t) (b.simulation g q t) ≤ heldFee r (b.prior g q t).card := by
  intro A W G D R Digest B o h b r g w q t s _ _ cover source lim ok
  obtain ⟨z,left,right,diff,hit⟩ := ok
  have move := (distance_bind_le_of_common_kernel _ _ (b.kernel g q t)).trans
    ((Source.projection s _ source).trans lim)
  refine (triangle _ (s.retained >>= b.kernel g q t) _).trans (add_le_add ?_ move)
  rw [← distance_congr left right]
  let xs := (b.prior g q t).toList
  have change := through_event z Prod.fst (fun x => x.2.1)
    (fun y => ∃ a ∈ xs, a ∈ y.2.2) (by
      intro y hy miss
      by_contra hne
      obtain ⟨a,ha,old,relevant⟩ := diff y hy hne
      exact miss ⟨a,Finset.mem_toList.mpr (cover a old relevant),ha⟩)
  refine change.trans ?_
  simpa only [xs,Finset.length_toList,div_eq_mul_inv] using over_list z xs
    (fun a y => a ∈ y.2.2) (r : Cost)⁻¹ (fun a ha => hit a (Finset.mem_toList.mp ha))

end CredProofs.Security.Privacy.Held
