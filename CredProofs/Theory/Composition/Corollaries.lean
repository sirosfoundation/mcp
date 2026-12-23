import CredProofs.Paper.Generic.Members
import CredProofs.Theory.Composition.Members
import CredProofs.Theory.Composition.Knowledge
import CredProofs.Theory.Composition.Issuance
import CredProofs.Theory.Composition.Privacy

/-! App. B.B. Independent-setup consequences for an installation qualified by members. App. B (composition), annexes/composition.tex. -/
namespace CredProofs.Theory.Composition.Corollaries
open OracleComp ENNReal Model Model.Installation Primitives

theorem knowledge_of_core_and_members : Paper.Lem.memberKnowledge := by
  intro c I L N f a s key b rules qs C B δ core binding close each adm
  exact Knowledge.ordinary_at s key b rules C _ B
    ⟨core,Members.family_knowledge_of_member_knowledge f s.members b.family qs δ close each,
      binding⟩ adm

theorem issued_recovery_of_core_and_members : Paper.Lem.memberIssue := by
  intro c I L N f a s g T cap w b reader client qs C B δ pub core binding close each adm
  exact Issuance.issue_at g w b reader client C _ B pub
    ⟨core,Members.family_knowledge_of_member_knowledge f s.members b.family qs δ close each,
      binding⟩ adm

theorem privacy_of_core_and_members : Paper.Lem.memberDirect := by
  intro c I L N f a s d head sim eligible C δ hide core others admitSim
  exact Privacy.exists_honest_simulator_of_local_privacy s d head _ eligible C _
    (Privacy.independent_view_factorization s) hide core
    (Privacy.family_distance_le_sum_of_member_bounds f s.members sim δ others) admitSim

theorem perfect_and_private_of_core_and_members : Paper.Lem.memberPerfect := by
  intro c I L N f a s d head sim eligible C δ hc hf hide core others admitSim
  constructor
  · exact Completeness.reliable_zero_of_perfect_components s
      (fun k u x w hu hk valid => le_antisymm (hc k u x w hu hk valid) zero_le)
      (fun i u x w hu valid => le_antisymm (hf i u x w hu valid) zero_le)
  · exact privacy_of_core_and_members s d head sim eligible C δ hide core others admitSim

end CredProofs.Theory.Composition.Corollaries
