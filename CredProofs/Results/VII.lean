import CredProofs.Results.V
import CredProofs.Applied.AfterShows
import CredProofs.Applied.Change
import CredProofs.Applied.Credential
import CredProofs.Applied.Guards
import CredProofs.Applied.Held
import CredProofs.Applied.Issuers
import CredProofs.Applied.Layouts
import CredProofs.Applied.Once
import CredProofs.Applied.Predicates
import CredProofs.Applied.Rates
import CredProofs.Applied.Recovery

/-! Section VII with App. C. This registry states the conditional after-shows theorem. App. C (cores), annexes/cores.tex. -/
namespace CredProofs.Proved

theorem Prop.afterShows : Paper.Prop.afterShows :=
  Applied.AfterShows.afterShows

end CredProofs.Proved
