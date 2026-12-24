import CredProofs.Theory.Composition.Disclosure
import CredProofs.Theory.Growing.Final
import CredProofs.Theory.Growing.Support
import CredProofs.Theory.Composition.Attachment
import CredProofs.Theory.Composition.Bridge
import CredProofs.Theory.Composition.Corollaries
import CredProofs.Theory.Composition.Extension

/-! Section IV and App. B. Each name below proves the frozen proposition as stated. App. B (composition), annexes/composition.tex. -/
namespace CredProofs.Proved

theorem Th.complete : Paper.Th.complete :=
  Theory.Composition.Completeness.failure_le_prep_add_core_add_family

theorem Th.knowledge : Paper.Th.knowledge :=
  Theory.Composition.Knowledge.knowledge_le_core_add_family_add_bind

theorem Th.issue : Paper.Th.issue :=
  Theory.Composition.Issuance.exists_reader_with_miss_le_local_add_forgery

theorem Th.directPrivacy : Paper.Th.directPrivacy :=
  Theory.Composition.Privacy.exists_honest_simulator_of_local_privacy

theorem Lem.rebuild : Paper.Lem.rebuild :=
  Theory.Composition.Reconstruction.distance_le_retained_add_reconstruction_errors

end CredProofs.Proved
