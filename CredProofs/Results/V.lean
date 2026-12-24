import CredProofs.Results.VI
import CredProofs.Theory.Oracle.Origins
import CredProofs.Theory.Oracle.Ordered
import CredProofs.Theory.Oracle.Contact
import CredProofs.Theory.Oracle.Partners
import CredProofs.Theory.Oracle.Rounds
import CredProofs.Theory.Oracle.History
import CredProofs.Theory.Oracle.Multiuser
import CredProofs.Theory.Oracle.Supplement

/-! Section V and App. D. Retain the actual observer, cache, stopping rule and journal of each experiment. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Proved

theorem Th.history : Paper.Th.history :=
  Theory.Oracle.History.history

theorem Th.multiuser : Paper.Th.multiuser :=
  Theory.Oracle.Multiuser.multiuser

theorem Th.ordered : Paper.Th.ordered :=
  Theory.Oracle.Ordered.ordered

theorem Th.replay : Paper.Th.replay :=
  Theory.Oracle.Partners.replay

end CredProofs.Proved
