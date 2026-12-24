import CredProofs.Security.Credential.Collection
import CredProofs.Security.Credential.Holder
import CredProofs.Paper.Concrete.Native

/-! §VII.C. The two credential challenges and the ordered oracle calls have separate obligations. -/
namespace CredProofs.Applied.Credential
open OracleComp ENNReal Schemes Primitives

theorem keyedReturn : Paper.Native.keyedReturn := Security.Credential.Holder.recover
theorem loggedHolder : Paper.Native.loggedHolder := Security.Credential.Holder.explain
theorem collection : Paper.Native.collection := by
  intro A W o t pm h v d ht z possible
  exact Security.Credential.Collection.twice o ht (Readers.allKeys pm h v d) z possible

end CredProofs.Applied.Credential
