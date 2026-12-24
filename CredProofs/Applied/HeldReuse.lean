import CredProofs.Applied.TaggedReuse

/-! §VII.A. The two PS histories with the actual product law of seven nonzero secret coordinates. A single signature draw precedes every request. -/
namespace CredProofs.Applied.HeldReuse
open OracleComp ENNReal Schemes Primitives

open Security Security.Concrete Security.Concrete.Scalars Security.Concrete.Registration
open Schemes.Honest Model Concrete.PsBoard Concrete.PsSession
noncomputable section
variable {G H T N D : Type} [AddCommGroup G] [Module Fr G]
  [AddCommGroup H] [Module Fr H] [AddCommGroup T] [Module Fr T]
  (s : PsPort.Config G H T N D)
  (schedule : Schedule G H T N D)

variable (m : Vector6)
def exposed (flag : Bool) :=
  let game := session s flag schedule
  let issued := joint s flag IssuerKeys.psKeys m
  let sim := (transfer s flag schedule).simulation
  distance (game.real issued) (game.simulated sim (Prod.fst <$> issued)) ≤
    Schemes.Held.exposure game issued scalarOrder (PsCharge.prior s flag)

theorem date
    (hh : s.h ≠ 0) (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y)
    (base : s.signBase ≠ 0) (ok : Owners.usable s.scope s.base s.z m) :
    exposed s schedule m false :=
  TaggedReuse.adaptive s false schedule IssuerKeys.psKeys m hh cyc base ok

theorem polynomial
    (hh : s.h ≠ 0) (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y)
    (base : s.signBase ≠ 0) (ok : Owners.usable s.scope s.base s.z m) :
    exposed s schedule m true :=
  TaggedReuse.adaptive s true schedule IssuerKeys.psKeys m hh cyc base ok

end

end CredProofs.Applied.HeldReuse
