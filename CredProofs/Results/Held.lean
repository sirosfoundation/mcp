import CredProofs.Security.Privacy.Held
import CredProofs.Paper.Concrete.Privacy
import CredProofs.Theory.Oracle.History

/-! §VII.B. Use the generic history theorem at a fixed credential before taking the joint average. -/
namespace CredProofs.Results.Held
open OracleComp ENNReal Schemes Primitives

open Model Security.Privacy

theorem call : Paper.Privacy.call := Security.Privacy.Held.per_request
theorem direct : Paper.Privacy.direct := Source.common
theorem twoReal : Paper.Privacy.twoReal := Source.unmark
theorem fuller : Paper.Privacy.fuller := Source.reports

theorem held : Paper.Privacy.held := by
  intro A W G D R Digest B o h b r joint src hr hp
  refine Theory.Oracle.History.history.2 h _ b.simulation
    (fun g q t => heldFee r (b.prior g q t).card) joint EvalDistEq.rfl ?_
  intro g w hw q t reached
  obtain ⟨source,lim,ok⟩ := hp.2.2 g w hw q t reached
  exact call h b r g w q t (src g w q) hr hp.1 (hp.2.1 g w hw q t reached) source lim ok

end CredProofs.Results.Held
