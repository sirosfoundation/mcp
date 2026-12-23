import CredProofs.Paper.Generic.Reuse
import CredProofs.Theory.Reuse.Edits
import CredProofs.Theory.Reuse.Failure
import CredProofs.Theory.Reuse.Transfer
import CredProofs.Theory.Reuse.Selected
import CredProofs.Theory.Composition.Extension
import CredProofs.Theory.Composition.Members

/-! §VI. One indexed statement covers the twenty operations and properties. -/
namespace CredProofs.Theory.Reuse.Matrix
open OracleComp ENNReal Model Model.Installation Primitives

theorem reuse : Paper.Th.reuse :=
  ⟨Failure.reliability_of_covered_projections,Transfer.privacy_from_covered_projections⟩

open Paper.Reuse
/-- Each case is the indicated conjunction. The removal rows call composition with new premises. -/
theorem reuse_case : ∀ (o : Operation) (p : Property), cell o p
  | .compose, .completeness =>
      ⟨Composition.Completeness.failure_le_prep_add_core_add_family,
       Composition.Completeness.staged_failure_eq_and_le_of_requirements⟩
  | .compose, .knowledge =>
      ⟨Composition.Knowledge.knowledge_le_core_add_family_add_bind,
       Composition.Knowledge.opening_error_le_core_add_family_add_bind,
       Composition.Openings.opens_or_conflict_of_local_relations⟩
  | .compose, .issuance =>
      Composition.Issuance.exists_reader_with_miss_le_local_add_forgery
  | .compose, .privacy =>
      Composition.Privacy.exists_honest_simulator_of_local_privacy
  | .addPredicate, .completeness =>
      Composition.Attachment.failure_le_old_add_survival_mul_extra
  | .addPredicate, .knowledge =>
      Composition.Extension.knowledge_of_extended_family_at_final_budget
  | .addPredicate, .issuance =>
      ⟨Composition.Extension.issued_recovery_of_extended_family_at_final_budget,
       Composition.Openings.extends_same_record_or_conflict⟩
  | .addPredicate, .privacy =>
      Composition.Attachment.exists_admissible_simulator_for_extension
  | .replaceCore, .completeness =>
      ⟨Failure.reliability_of_covered_projections,
       Failure.conditional_failure_of_covered_success⟩
  | .replaceCore, .knowledge =>
      ⟨Edits.same_game_at_shared_members,
       Edits.knowledge_of_common_family⟩
  | .replaceCore, .issuance =>
      ⟨Edits.same_game_at_shared_members,
       Edits.issue_of_common_family⟩
  | .replaceCore, .privacy =>
      ⟨Transfer.privacy_from_covered_projections,
       Transfer.projection_and_restoration,
       Selected.only_selected⟩
  | .replacePredicate, .completeness =>
      ⟨Edits.failure_le_of_covered_restriction,
       Composition.Attachment.failure_le_old_add_survival_mul_extra⟩
  | .replacePredicate, .knowledge =>
      Composition.Extension.knowledge_of_extended_family_at_final_budget
  | .replacePredicate, .issuance =>
      ⟨Composition.Extension.issued_recovery_of_extended_family_at_final_budget,
       Composition.Openings.extends_same_record_or_conflict⟩
  | .replacePredicate, .privacy =>
      ⟨Edits.privacy_of_covered_restriction,
       Composition.Attachment.exists_admissible_simulator_for_extension⟩
  | .removePredicate, .completeness =>
      Edits.failure_le_of_covered_restriction
  | .removePredicate, .knowledge =>
      ⟨Composition.Knowledge.knowledge_le_core_add_family_add_bind,
       Composition.Members.family_knowledge_of_member_knowledge⟩
  | .removePredicate, .issuance =>
      ⟨Composition.Issuance.exists_reader_with_miss_le_local_add_forgery,
       Composition.Members.family_knowledge_of_member_knowledge⟩
  | .removePredicate, .privacy =>
      Edits.privacy_of_covered_restriction

end CredProofs.Theory.Reuse.Matrix
