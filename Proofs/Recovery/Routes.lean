import Spec.Presentation.Installation
import Proofs.Recovery.Join
import Proofs.Recovery.Issuance

namespace Proofs
open Spec ENNReal
variable {L R : Game} {B : Binding} (d : Routes L R B)

theorem issued (cmp : d.issued.cmp.Sound) (law : d.issued.Aligned)
    (faithful : d.prefixClient.Faithful) (acc : d.issuer.Accounting)
    (α η β : ℝ≥0∞) (s : ℕ) : d.Issued α η β s := by
  intro closed a b ok cap
  exact fromPrefix acc faithful
    (recoverAt _ cmp law _ α η β closed a b ok) cap

theorem joint (ok : d.Sound) (α η β : ℝ≥0∞) (s : ℕ) : d.Joint α η β s := by
  obtain ⟨cmp,law,forget,cmp',law',faithful,acc⟩ := ok
  rintro ⟨present,pref,a,b,bind,cap⟩
  refine ⟨?_,issued d cmp' law' faithful acc _ _ _ _ pref a b bind cap⟩
  intro T q hq
  obtain ⟨r,hr,bound⟩ := recoverAt _ cmp law _ α η β (present T q hq) a b bind
  obtain ⟨ok,le⟩ := forget _ _ _ hr
  exact ⟨_,ok,le.trans bound⟩

end Proofs
