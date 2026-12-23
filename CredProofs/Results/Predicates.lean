import CredProofs.Security.Predicates.Interval
import CredProofs.Security.Predicates.Family
import CredProofs.Paper.Concrete.Native

/-! §VII.B. The predicate readers are independent of credential authentication. Installation tags still separate queries. -/
namespace CredProofs.Results.Predicates
open OracleComp ENNReal Schemes Primitives

open Security.Predicates

theorem date : Paper.Native.date := by
  intro F G f d g m n
  exact @Digits.read F G f g m n d
theorem pm : Paper.Native.pm := @Polynomial.read
theorem dateAccepted : Paper.Native.dateAccepted := @Interval.verify
theorem joint : Paper.Native.joint := by
  intro F G f d g m n k
  exact @Family.reconcile F G f g m n k d
theorem matched : Paper.Native.matched := @Polynomial.matched

theorem dateView : Paper.Native.dateView := by
  intro F G _ _ _ n C D N W T ctx d nonce lo hi m g h ρ u mask decode w v left right
    ne hl hh ml mh size nz
  obtain ⟨ok₁,f₁⟩ := Interval.verify decode w lo hi m g h ρ u mask hl hh ml mh size nz
  obtain ⟨ok₂,f₂⟩ := Interval.verify decode v lo hi m g h ρ u mask hl hh ml mh size nz
  dsimp only
  refine ⟨fun eq => ne (congrArg Prod.fst eq),?_,?_,ok₁,ok₂,fun eq => by rw [eq]⟩
  · simp only [Date.payload,f₁]
  · simp only [Date.payload,f₂]

end CredProofs.Results.Predicates
