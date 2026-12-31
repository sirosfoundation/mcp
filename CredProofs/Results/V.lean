import CredProofs.Results.VI
import CredProofs.Theory.Oracle.Ordered
import CredProofs.Theory.Oracle.Contact
import CredProofs.Theory.Oracle.Partners
import CredProofs.Theory.Oracle.Rounds
import CredProofs.Theory.Oracle.History

namespace CredProofs.Proved

theorem Th.history : Paper.Th.history :=
  Theory.Oracle.History.history

theorem Th.ordered : Paper.Th.ordered :=
  Theory.Oracle.Ordered.ordered

theorem Th.replay : Paper.Th.replay :=
  Theory.Oracle.Partners.replay

end CredProofs.Proved
