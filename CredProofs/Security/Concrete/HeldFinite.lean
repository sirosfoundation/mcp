import CredProofs.Security.Concrete.Footprint
import CredProofs.Schemes.Held

/-! §V.C. Every reached request follows finite observer reads and a finite sequence of complete verifier tables. -/
namespace CredProofs.Security.Concrete.HeldFinite
open OracleComp ENNReal Schemes Primitives

open Model
variable {A W Y : Type} {o : Oracle A W}

theorem reads (n : Nat) (t : Table A W) (p : Law (Client A W Y n))
    (ht : Oracle.consistent t) (r : Y × Table A W) (hr : possible (o.run t p) r) :
    Oracle.consistent r.2 := by
  induction n generalizing t with
  | zero =>
    have base (v : Law Y) (seen : possible ((fun y => (y,t)) <$> v) r) :
        Oracle.consistent r.2 := by
      rw [possible,support_map] at seen
      obtain ⟨_,_,rfl⟩ := seen
      exact ht
    exact base p hr
  | succ n ih =>
    rw [possible,Oracle.run,interact,mem_support_bind_iff] at hr
    obtain ⟨a,_,seen⟩ := hr
    cases a with
    | inl v => rw [eq_of_mem_support_pure _ seen]; exact ht
    | inr z =>
      simp only [mem_support_bind_iff] at seen
      obtain ⟨⟨w,u⟩,hu,rest⟩ := seen
      exact ih u (z.2 w) (Footprint.entry o ht z.1 w hu) rest

variable (h : History o) (g : h.Public) (x : h.Credential)

theorem reached (start : ∀ t, possible (h.init g) t → Oracle.consistent t.2)
    (step : ∀ n t, Oracle.consistent t → ∀ r, possible (h.showReal g x n t) r →
      Oracle.consistent r.verifier)
    (q : h.Request) (u : Table A W) (live : h.reachable g x q u) :
    Oracle.consistent u := by
  let send := fun a => h.showReal a x
  have inv (j : Nat) (t : h.Trace) (ht : possible (h.prefixLaw send g j) t) :
      Oracle.consistent (h.current t).2 := by
    induction j generalizing t with
    | zero =>
      change possible ((fun z => (z,[])) <$> h.init g) t at ht
      rw [possible,support_map] at ht
      obtain ⟨v,hv,rfl⟩ := ht
      exact start v hv
    | succ j ih =>
      change possible (h.prefixLaw send g j >>= h.round send g j) t at ht
      simp only [possible,History.round,mem_support_bind_iff,Prod.exists,
        mem_support_pure_iff] at ht
      obtain ⟨a,b,c,prev,r,z,prior,choice,report,seen,state,_,rfl⟩ := ht
      have hc := ih ((a,b),c) prev
      have hp := reads (o:=o) _ _ _ hc ((r,z),prior) choice
      have last := step r prior hp report seen
      simp only [History.current,List.getLast?_concat]
      exact last
  obtain ⟨j,_,t,ht,z,hz⟩ := live
  exact reads (o:=o) _ _ _ (inv j t ht) ((q,z),u) hz

end CredProofs.Security.Concrete.HeldFinite
