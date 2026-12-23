import CredProofs.Results.V
import CredProofs.Results.AfterShows
import CredProofs.Results.Change
import CredProofs.Results.Credential
import CredProofs.Results.Guards
import CredProofs.Results.Held
import CredProofs.Results.Issuers
import CredProofs.Results.Layouts
import CredProofs.Results.Once
import CredProofs.Results.Predicates
import CredProofs.Results.Rates
import CredProofs.Results.Recovery

/-! Section VII with App. C. This registry states the conditional after-shows theorem. App. C (cores), annexes/cores.tex. -/
namespace CredProofs.Proved

theorem Prop.afterShows : Paper.Prop.afterShows :=
  Results.AfterShows.afterShows

end CredProofs.Proved
