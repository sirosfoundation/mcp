import CredProofs.Paper.Generic.Edits
import CredProofs.Theory.Composition.Knowledge
import CredProofs.Theory.Composition.Issuance
import CredProofs.Lemmas.Probability.Distance
import CredProofs.Lemmas.Probability.Bind

/-! §VI.A. Keep the family game. Recheck admissions for the chosen core and its own issuer. -/
namespace CredProofs.Theory.Reuse.Edits
open OracleComp ENNReal Model Model.Installation Primitives

open Lemmas.Probability.Distance Lemmas.Probability.Bind CredProofs.Theory.Composition

theorem same_game_at_shared_members : Paper.EditRule.sameFamily := by
  intro c L N f ms old new
  rfl

theorem knowledge_of_common_family : Paper.EditRule.changeKnowledge := by
  intro c L N f ms q F fam new key b rules C B hb hc bind cl
  subst q
  exact Knowledge.ordinary_at _ _ b rules C F B ⟨hc,fam,bind⟩ cl

theorem issue_of_common_family : Paper.EditRule.changeIssuance := by
  intro c L N f ms q F fam new g T cap w b reader client C B pub hb hc bind cl
  subst q
  exact Issuance.issue_at g w b reader client C F B pub ⟨hc,fam,bind⟩ cl

theorem failure_le_of_covered_restriction : Paper.EditRule.removeFailure := by
  intro A B old new drop ok kept F same guard bound
  unfold probability
  rw [← same (fun y => ¬kept y),prEvent_map]
  exact (prEvent_mono_of_support old _ _ (fun x hx => mt (guard x hx))).trans bound

theorem privacy_of_covered_restriction : Paper.EditRule.removePrivacy := by
  intro A B Q W valid real sim ε covered q w yes
  obtain ⟨x,y,drop,hx,hy,bound⟩ := covered q w yes
  rw [← distance_congr hx hy]
  exact (distance_map drop x y).trans bound

theorem prices_of_injective_selection : Paper.EditRule.prices := by
  intro n m fee pick inj
  constructor
  · rw [← Finset.sum_image (f := fee)
      (show Set.InjOn pick (↑(Finset.univ : Finset (Fin m))) from inj.injOn)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  · intro sur
    exact Equiv.sum_comp (Equiv.ofBijective pick ⟨inj,sur⟩) fee

end CredProofs.Theory.Reuse.Edits
