import CredProofs.Security.Issuer.Change
import CredProofs.Paper.Concrete.Issuers

/-! §VII.C. The alternate key-law comparison applies before the subsequent experiment. -/
namespace CredProofs.Results.Change
open OracleComp ENNReal Schemes Primitives

theorem changeLaw : Paper.Issuers.changeLaw := Security.Issuer.Change.comparison

end CredProofs.Results.Change
