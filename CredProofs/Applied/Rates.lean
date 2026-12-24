import CredProofs.Security.Honest.PSRate
import CredProofs.Security.Honest.KeyedRate
import CredProofs.Security.Honest.BBSRate
import CredProofs.Paper.Concrete.Native

/-! App. C. Acceptance rates of the specified algorithms. App. C (cores), annexes/cores.tex. -/
namespace CredProofs.Applied.Rates
open OracleComp ENNReal Schemes Primitives

theorem psRate : Paper.Native.psRate := Security.Honest.PSRate.ps_rate
theorem preparedRate : Paper.Native.preparedRate := Security.Honest.Prepared.prepared_rate

theorem sharpRate : Paper.Native.sharpRate := Security.Honest.KeyedRate.sharp_rate
theorem bbsRate : Paper.Native.bbsRate := Security.Honest.BBSRate.bbs_rate

end CredProofs.Applied.Rates
