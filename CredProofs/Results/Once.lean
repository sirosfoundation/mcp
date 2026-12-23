import CredProofs.Security.Privacy.Once
import CredProofs.Paper.Concrete.Privacy

/-! §VII.C. Charge prior contact once for the combined attempt. -/
namespace CredProofs.Results.Once
open OracleComp ENNReal Schemes Primitives

theorem onePass : Paper.Privacy.onePass := Security.Privacy.Once.one_pass

end CredProofs.Results.Once
