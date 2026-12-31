import CredProofs.Schemes.Registration.Ps
import CredProofs.Security.Issuer.Extra
import CredProofs.Lemmas.Probability.Separated

/-! §VII.B–C, App. D.E. The concrete Ps registration satisfies the common
    decomposition at every permitted key, with the original sampling law. -/
namespace CredProofs.Security.Issuer.PsRegistration
open OracleComp ENNReal Schemes Primitives
open Lemmas.Probability.Bind Lemmas.Probability.Expectation Lemmas.Probability.Events

theorem realized : Provider.psDecomposes := by
  intro K I Row Out F G H D _ _ _ _ _ _ _ sk units g h pair publicKey vec read p k r adm fit sup
  exact Or.inl ⟨(),rfl⟩

end CredProofs.Security.Issuer.PsRegistration
