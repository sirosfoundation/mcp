import CredProofs.Applied.DateDomain.Extension
import CredProofs.Applied.DateDomain.Logged
import CredProofs.Applied.DateDomain.Support

/-! The projected submission can even supply a compatible second response.
The obstacle is interpreting the verified difference as ordered dates.
These checks do not postulate a knowledge theorem for arbitrary writers. -/
namespace CredProofs.DateDomain
open OracleComp ENNReal Primitives Model Installation
noncomputable section
variable {r : ℕ} [Fact r.Prime] {G : Type} [AddCommGroup G] [Module (ZMod r) G]

namespace Provider
variable {s : Plan r G} (x : Provider s)

open Plan

theorem box (h : ∀ i m σ, x.auth.registered i (x.key i) → x.auth.auth (x.key i) m σ →
    (m 0 : ZMod r).val ≤ s.span.hi) : x.Domain := by
  intro i m σ a b
  have t := h i m σ a b
  have w := s.safe
  change (m 0 : ZMod r).val + s.span.hi < r
  omega

theorem signedBox (g : Early x.old) (h : ∀ i m, g.permitted i m = true →
    (m 0 : ZMod r).val ≤ s.span.hi) : x.Policy g := by
  intro i m a
  have t := h i m a
  have w := s.safe
  omega

variable (n : ℕ)

def supply (h : s.small.Public) (v : x.KeptTape) : s.span.Proof :=
  let ρ := v.2.2.1
  let C := points h.1 (-1) (0 : ZMod r) ρ
  let m := (0 - (-1) : ZMod r)
  let a := ρ 1 - ρ 0
  let p := s.span.send (h.2 s.index) h.1 C n (C 1 - C 0) m a v.2.2.2.1
  s.span.play h.1 m a v.2.2.2.1 (p.1+1)

theorem respondsAtWrap (h : s.small.Public) (v : x.KeptTape) :
    s.pairs.valid h (x.retained n h v) (x.supply n h v) := by
  let ρ := v.2.2.1
  let C := points h.1 (-1) (0 : ZMod r) ρ
  let m := (0 - (-1) : ZMod r)
  let a := ρ 1 - ρ 0
  let p := s.span.send (h.2 s.index) h.1 C n (C 1 - C 0) m a v.2.2.2.1
  have eq : C 1 - C 0 = ped h.1 m a := difference h.1 (-1) 0 (ρ 0) (ρ 1)
  refine ⟨p,rfl,?_⟩
  change s.span.compatible h.1 (C 1 - C 0) p (s.span.play h.1 m a v.2.2.2.1 (p.1+1))
  unfold p
  rw [eq]
  exact s.span.honest_pair _ _ _ _ _ _ _ (wrapped s.span.pos s.span.fits).1

theorem notPairFailure :
    s.pairs.miss x.saved (x.retained n) (fun h v => pure (some (x.supply n h v))) = 0 := by
  apply prEvent_eq_zero_of_forall_mem_support
  intro z hz
  simp only [Challenge.run,mem_support_bind_iff,mem_support_pure_iff] at hz
  obtain ⟨h,_,v,_,_,rfl,rfl⟩ := hz
  exact fun miss => miss.2 ⟨_,rfl,x.respondsAtWrap n h v⟩

theorem mismatchOrFailure (dom : x.Domain) (h : x.plus.Parameters) (v : s.Tape)
    (registered : x.auth.registered () (x.key ()))
    (a : x.Raw)
    (ok : coreRelation x.auth (x.key ()) h.1
      (coreInput ((),s.d.prior (s.request n)) (points h.1 (-1) 0 v.1)) a) :
    s.c.conflict h.1 ((-1,v.1 0),(a.messages 0,a.coins 0)) := by
  refine ⟨?_,ok.2.2 0⟩
  have lo := dom () a.messages a.credential registered ok.1
  change (-1 : ZMod r) ≠ a.messages 0
  intro e
  rw [← e] at lo
  exact (wrapped s.span.pos s.span.fits).2 (sound lo (wrapped s.span.pos s.span.fits).1)

end Provider
end
end CredProofs.DateDomain
