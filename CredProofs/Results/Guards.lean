import CredProofs.Security.Honest.Guards
import CredProofs.Paper.Concrete.Native

/-! App. C. Conditional mask results for the three showing interfaces. App. C (cores), annexes/cores.tex. -/
namespace CredProofs.Results.Guards
open OracleComp ENNReal Schemes Primitives

open Security.Honest

theorem psGuardRate : Paper.Native.psGuardRate := by
  intro F _ d s m nonce pm bad play big unif guards
  exact Guards.all s m nonce d bad play big unif guards

theorem sharpGuardRate : Paper.Native.sharpGuardRate := by
  intro F _ d s m nonce pm n bad play big unif guards
  have h := Guards.all s m nonce d bad play big unif guards
  cases pm <;> exact h

theorem bbsGuardRate : Paper.Native.bbsGuardRate := Guards.bbs

end CredProofs.Results.Guards
