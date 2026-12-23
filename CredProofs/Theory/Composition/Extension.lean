import CredProofs.Paper.Generic.Edits
import CredProofs.Theory.Composition.Members
import CredProofs.Theory.Composition.Knowledge
import CredProofs.Theory.Composition.Issuance

/-! §IV.E. Pay for both selected blocks before one comparison and the actual signing client. -/
namespace CredProofs.Theory.Composition.Extension
open OracleComp ENNReal Model Model.Installation Primitives

theorem two_blocks (g : Challenge) (parts : Selection.Blocks g 2)
    (q : g.Rules) (u v : Cost) (ok : parts.qualifies q ![u,v]) :
    g.Knowledge q (u + v) := by
  have law := Members.knowledge_le_sum_of_qualified_blocks g parts q ![u,v] ok
  simpa [Fin.sum_univ_two] using law

theorem knowledge_of_extended_family_at_final_budget : Paper.EditRule.extendKnowledge := by
  intro c I L N f a s key n bs qs parts C F e B hp hc hb cl
  rw [add_assoc (C n) (F n) (e n)]
  exact Knowledge.ordinary_at s key (bs.get n) (qs.get n) _ _ _
    ⟨hc,two_blocks _ parts _ _ _ hp,hb⟩ cl

theorem issued_recovery_of_extended_family_at_final_budget : Paper.EditRule.extendIssuance := by
  intro c I L N f a s g T cap w n bs reader client parts C F e B pub hp hc hb cl
  rw [add_assoc (C n) (F n) (e n)]
  exact Issuance.issue_at g w (bs.get n) (reader.get n) (client.get n) _ _ _ pub
    ⟨hc,two_blocks _ parts _ _ _ hp,hb⟩ cl

end CredProofs.Theory.Composition.Extension
