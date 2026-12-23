import CredProofs.Security.Issuer.Extra
import CredProofs.Paper.Concrete.Issuers

/-! §VII.B–C. The issuer conditions are checked for the stated laws. -/
namespace CredProofs.Results.Issuers
open OracleComp ENNReal Schemes Primitives

open Security.Issuer
theorem auxiliary : Paper.Issuers.auxiliary := Extra.extra
theorem bbsRefusal : Paper.Issuers.bbsRefusal := Refusal.bbs
theorem keyedRefusal : Paper.Issuers.keyedRefusal := Refusal.keyed
theorem roster : Paper.Issuers.roster := Refusal.cache
theorem sampler : Paper.Issuers.sampler := Supply.eligible
theorem linkedSample : Paper.Issuers.linkedSample := Supply.supplier
theorem registeredCoin : Paper.Issuers.registeredCoin := Refusal.registered

end CredProofs.Results.Issuers
