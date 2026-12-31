import CredProofs.Schemes.Registration.Keyed
import CredProofs.Security.Issuer.Extra
import CredProofs.Lemmas.Probability.Separated

/-! §VII.B–C, App. D.E. The concrete Keyed registration satisfies the common
    decomposition at every permitted key, with the original sampling law. -/
namespace CredProofs.Security.Issuer.KeyedRegistration
open OracleComp ENNReal Schemes Primitives
open Lemmas.Probability.Bind Lemmas.Probability.Expectation Lemmas.Probability.Events

theorem realized : Provider.sharpDecomposes := by
  intro K I Row Out F G _ _ _ _ _ _ sk field issuerBase holderBase B Y g b publicKey row read p k r adm fit sup
  exact Or.inl ⟨(),rfl⟩

end CredProofs.Security.Issuer.KeyedRegistration
