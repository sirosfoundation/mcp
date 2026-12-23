import CredProofs.Paper.Generic.AppendixC
import CredProofs.Theory.Reuse.Coins
import CredProofs.Lemmas.Probability.Events

/-! §V.A. The cover is chosen before the fresh draw. An earlier answer stays in the retry table. -/
namespace CredProofs.Theory.Oracle.Contact
open OracleComp ENNReal Model Model.Installation Primitives

open Lemmas.Probability.Distance Lemmas.Probability.Events

theorem decisions : Paper.Lem.decisions := by
  intro X p l r bad h
  exact same_decision p l r bad h

theorem contact : Paper.Lem.contact := by
  intro A X Y d m β δ ok privacy
  obtain ⟨left,right,size,hit,same⟩ := ok
  let bad := fun x => ∃ a ∈ d.occupied, a ∈ d.reads x
  have h := through_event d.coupling Prod.fst (d.merge ∘ Prod.snd) (bad ∘ Prod.snd)
    (fun z hz safe => same z hz (fun a ha h => safe ⟨a,ha,h⟩))
  have law : (d.merge ∘ Prod.snd) <$> d.coupling =ᵈ d.merge <$> d.fresh := by
    have H := (show _ =ᵈ _ from right).map d.merge
    simp only [map_eq_bind_pure_comp,bind_assoc,pure_bind,Function.comp_def] at H ⊢
    exact H
  have change := (show _ =ᵈ _ from right).prEvent_eq bad
  rw [prEvent_map] at change
  rw [distance_congr left law] at h
  refine (triangle _ (d.merge <$> d.fresh) _).trans ?_
  rw [add_comm δ]
  refine add_le_add (h.trans ?_) ((distance_map _ _ _).trans privacy)
  exact change.trans_le ((over_list d.fresh d.occupied (fun a x => a ∈ d.reads x)
    β hit).trans (mul_le_mul' (by exact_mod_cast size) le_rfl))

theorem retry : Paper.Ex.retry := by
  classical
  unfold Paper.Ex.retry
  dsimp only
  constructor
  · change probability (Examples.fair >>= fun _ => Examples.fair >>= fun b => pure b)
      (· = false) = _
    rw [Reuse.Coins.average]
    change (probability Examples.fair (· = false) + probability Examples.fair (· = false))/2 = _
    rw [Reuse.Coins.fair_at,ENNReal.add_div,ENNReal.add_halves]
  · simp only [Examples.retry,Primitives.Oracle.step,Primitives.Oracle.lookup,pure_bind,bind_assoc]
    rw [Reuse.Coins.average]
    simp [Function.update,pure_bind]
    have eq : probability ((fun a => (a,a)) <$> Examples.fair)
        (fun x => x.1 = false ∧ x.2 = false) = (2 : Cost)⁻¹ := by
      unfold probability
      rw [prEvent_map]
      simp only [and_self]
      exact Reuse.Coins.fair_at false
    rw [eq,ENNReal.inv_two_add_inv_two,one_div]

end CredProofs.Theory.Oracle.Contact
