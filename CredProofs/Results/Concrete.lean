import CredProofs.Results.VII
import CredProofs.Security.Concrete.SharpTwo
import CredProofs.Security.Concrete.Three
import CredProofs.Security.Concrete.SharpLive
import CredProofs.Security.Concrete.MultipleLive
import CredProofs.Security.Concrete.Repeat
import CredProofs.Security.Concrete.PublicService
import CredProofs.Security.Concrete.ReadyService
import CredProofs.Security.Concrete.IssuerKeys
import CredProofs.Security.Concrete.BbsLive

/-! §VII and App. C–D. The registered conditional theorems remain in Results.VII.
These are the first concrete discharges. Each name points to a theorem at the
actual scalar order or to a service transition on the full table. -/
namespace CredProofs.Proved.Concrete

export Security.Concrete.Three (common)
export Security.Concrete.HonestRates (preparation publicPS publicBBS privateKey)
export Security.Concrete.IssuerKeys (psRegistration keyLaw)
export Security.Concrete.Supplier (supplied auxiliary)
export Security.Concrete.PublicService (psLaw bbsLaw)
export Security.Concrete.ReadyService (keyed point)
export Security.Concrete.Repeat (exercise)

namespace Keyed
export Security.Concrete.SharpTwo (sampled exercise)
export Security.Concrete.SharpDisplay (release)
export Security.Concrete.SharpFrame (again)
end Keyed

end CredProofs.Proved.Concrete
