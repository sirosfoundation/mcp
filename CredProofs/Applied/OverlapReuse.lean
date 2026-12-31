import CredProofs.Applied.SignedDate
import CredProofs.Applied.RouteBound

/-! Paper A. Both clients are fixed before sampling the issuer. The only invocation of a
signed recovery bound is on the projected two-role client under the common policy. -/
namespace CredProofs.Applied.OverlapReuse
open Schemes Security.Concrete Security.Concrete.Scalars Security.Concrete.Registration
open IssuePrefix RouteB
noncomputable section
variable {G N D S T : Type} [AddCommGroup G] [Module Fr G]
  [enum : Fintype N] [Nonempty N] {q : Nat}
variable {H V : Type} [AddCommGroup H] [Module Fr H] [AddCommGroup V] [Module Fr V]

theorem ps (cfg : PsPort.Config G H V N D) (base : cfg.signBase ≠ 0)
    (ok : PsPort.Key H → Vector6 → Bool) (u cap : Nat)
    (b : Plan (Triad.Query (PsPort.Key H) N D G (PsPort.First V G)) (PsPort.Key H) Vector6 (G × G) S)
    (d : Slots.Client (Triad.Query (PsPort.Key H) N D G (PsPort.First V G)) (PsPort.Key H) S T N
      (Triad.Submitted (PsPort.Key H) N D G (PsPort.Body G)) q) :
    issuedConclusion (PsPort.inputs cfg) d u (PsRead.credential cfg)
      (SignedPrefix.psIssuer cfg) ok cap b :=
  fromDate _ d u _ _ ok cap b (SignedPrefix.psValid cfg base)
    (SignedDate.ps cfg base (policy ok) u cap b (Route.project dropPM d))

theorem bbs [DecidableEq G] (cfg : BbsPort.Config G H V N D)
    (ok : H → Vector6 → Bool) (u cap : Nat)
    (b : Plan (Triad.Query H N D G (BbsPort.First G)) H Vector6 (G × Fr) S)
    (d : Slots.Client (Triad.Query H N D G (BbsPort.First G)) H S T N
      (Triad.Submitted H N D G (BbsPort.Body G)) q) :
    issuedConclusion (BbsPort.inputs cfg) d u (BbsRead.credential cfg)
      (SignedPrefix.bbsIssuer cfg) ok cap b :=
  fromDate _ d u _ _ ok cap b (SignedPrefix.bbsValid cfg)
    (SignedDate.bbs cfg (policy ok) u cap b (Route.project dropPM d))

end
end CredProofs.Applied.OverlapReuse
