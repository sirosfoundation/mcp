import CredProofs.Applied.BudgetedDate
import CredProofs.Applied.RangeJoint
import CredProofs.Applied.PsClear
import CredProofs.Security.Concrete.RangeExample
import CredProofs.Security.Concrete.RangeExperiment
import CredProofs.Results.VII
import CredProofs.Applied.IssuedRecovery
import CredProofs.Applied.RegisteredRows
import CredProofs.Applied.FullKeyed
import CredProofs.Security.Concrete.SharpSnapshots
import CredProofs.Security.Concrete.DisjointPs
import CredProofs.Security.Concrete.DisjointBbs
import CredProofs.Security.Concrete.DisjointSharp
import CredProofs.Applied.HeldReuse
import CredProofs.Applied.PsExamples
import CredProofs.Applied.TwoWallets
import CredProofs.Applied.BbsApplication
import CredProofs.Applied.PsApplication
import CredProofs.Applied.KeyedLaw
import CredProofs.Security.Concrete.PublicSend
import CredProofs.Security.Concrete.SharpSend
import CredProofs.Applied.PublicAttribution
import CredProofs.Applied.PublicRuns
import CredProofs.Security.Concrete.Triad
import CredProofs.Security.Concrete.SharpBridge
import CredProofs.Applied.AppliedReplay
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
Start with Rows for the four interleaved experiments, Transfer for held PS,
and Keyed.Full for the two-table report. The carrier operations and keys
are typed. The scalar order and the law of the wide replies are fixed. -/
namespace CredProofs.Proved.Concrete

export Security.Concrete.Three (common)
export Security.Concrete.HonestRates (preparation publicPS publicBBS privateKey)
export Security.Concrete.IssuerKeys (psRegistration keyLaw)
export Security.Concrete.Supplier (supplied auxiliary)
export Security.Concrete.PublicService (psLaw bbsLaw)
export Security.Concrete.ReadyService (keyed point)
export Security.Concrete.Repeat (exercise)

namespace Rows
export Applied.RegisteredRows (ps bbs keyed multiple)
end Rows

namespace Recovery
export Security.Concrete.IssuePrefix (funded prior)
export Security.Concrete.PublicTrial (hides)
export Applied.IssuedRecovery (range limited suite)
namespace Date
export Applied.SignedDate (ps bbs keyed)
export Applied.DateEntries (capped)
end Date
namespace Disjoint
export Applied.SignedSeparate (ps bbs keyed)
end Disjoint
end Recovery

namespace Separate
export Security.Concrete.DisjointFamily (qualified)
export Security.Concrete.DisjointJoin (attach)
namespace Bbs
export Security.Concrete.DisjointBbs (recover)
end Bbs
namespace Ps
export Security.Concrete.DisjointPs (recover)
end Ps
namespace Keyed
export Security.Concrete.DisjointSharp (recover)
end Keyed
end Separate

namespace Transfer
export Applied.TaggedReuse (tagged adaptive)
export Applied.HeldReuse (date polynomial)
export Security.Concrete.SourceLaw (privacy)
export Security.Concrete.BbsMissing (delivery missing)
export Security.Concrete.PsSession (consistent reached)
export Security.Concrete.PartialSource (supports)
export Security.Concrete.AuxiliaryIssuer (existsBoth)
end Transfer

namespace Direct
export Applied.DirectPs (fixed averaged)
export Applied.PsExamples (exact_at same)
end Direct

namespace Compared
export Applied.TwoWallets (fixed averaged)
export Applied.TwoWallets (example_pair)
end Compared

namespace Public
export Applied.RegisteredReplay (bound)
export Security.Concrete.PublicGame (identity prior)
export Security.Concrete.PublicSlots (decision complete)
export Security.Concrete.PublicBridge (policy layout supply survives)
export Security.Concrete.ThreeNotice (verified growth)

namespace Bbs
export Applied.BbsApplication (display afterDraw)
export Security.Concrete.BbsScoring (score issued)
export Security.Concrete.BbsRead (credential)
export Security.Concrete.BbsDisplay (prior)
export Security.Concrete.BbsLive (sampled fixed)
end Bbs

namespace Ps
export Applied.PsApplication (display afterDraw sampled)
export Security.Concrete.PsPort (issued)
export Security.Concrete.PsRead (credential)
export Security.Concrete.PsDisplay (prior)
end Ps
end Public

namespace Keyed
export Security.Concrete.SharpTwo (sampled exercise)
export Security.Concrete.SharpDisplay (release)
export Security.Concrete.SharpFrame (again)
export Applied.AppliedReplay (keyed)
export Applied.KeyedApplication (attribution)
export Applied.KeyedLaw (keyLaw)
export Applied.PublicAttribution (reporter unfiltered)
export Applied.PublicRuns (publicRuns)
export Security.Concrete.SharpCheck (passes)
export Security.Concrete.SharpMounted (shows same_input)
export Security.Concrete.SharpSlots (decision complete)
export Security.Concrete.SharpBridge (policy layout supply survives)
export Security.Concrete.SharpTrace (projection)
export Security.Concrete.SharpSnapshots (snapshots service fresh)
namespace Full
export Applied.FullKeyed (two public_exact acceptance)
end Full
end Keyed

namespace Appendix
export Applied.PsClear (equal direct)
export Applied.BudgetedDate (price)
export Applied.RangeJoint (joint)
export Security.Concrete.BudgetedSearch (cap prefix_law)
export Security.Concrete.RangeExample (available fresh excluded table coordinates)
export Security.Concrete.RangeExperiment (same_choice simulate_empty markers_exact)
end Appendix

end CredProofs.Proved.Concrete
