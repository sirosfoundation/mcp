import CredProofs.Results.VII
import CredProofs.Applied.AppliedReplay

/-! §VII.B–C. Derive the finite prior and faithful tape premises from the live service on both controller types. -/
namespace CredProofs.Applied.AppliedService
open OracleComp ENNReal Schemes Primitives

open Model Security.Concrete Security.Concrete.Scalars Security.Concrete.WideWords
open Schemes.Honest
noncomputable section

open Security.Issuer
variable {A : Type} {o : Oracle A Word} (r : Replay A Word o)
  [Fintype r.Nonce] (x : Installation r) (p : Profile) (b : Counts)

theorem faithful (policy : x.policy p b) (shows : x.shows p b scalarOrder)
    (wire : x.wiring p b ell) : r.faithful := by
  apply AppliedReplay.faithful r _ (wire ?_)
  apply Stage.priority x p b scalarOrder policy
  intro k hk
  by_cases multi : p = Profile.multiple
  · subst p
    exact AfterShows.many x b scalarOrder k policy hk shows
  · exact Singles.one x p b scalarOrder k multi policy shows hk
end

end CredProofs.Applied.AppliedService
