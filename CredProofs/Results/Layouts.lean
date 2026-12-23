import CredProofs.Security.Layouts
import CredProofs.Paper.Concrete.AppendixB

/-! Appendix B. Each layout result is a specialisation of the corresponding position calculation. -/
namespace CredProofs.Results.Layouts
open OracleComp ENNReal Schemes Primitives

theorem date : Paper.Layout.date := Security.Layouts.range
theorem separate : Paper.Layout.separate := Security.Layouts.separate
theorem shared : Paper.Layout.shared := Security.Layouts.shared
theorem intervals : Paper.Layout.intervals := Security.Layouts.intervals

end CredProofs.Results.Layouts
