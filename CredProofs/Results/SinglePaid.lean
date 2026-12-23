import CredProofs.Security.Issuer.Views
import CredProofs.Theory.Oracle.Multiuser

/-! §VII.C. The single-credential delayed operator charges direct refusals and identifies the successful ledger. -/
namespace CredProofs.Results.SinglePaid
open OracleComp ENNReal Schemes Primitives

open Model Model.Replay Lemmas.Probability.Expectation Lemmas.Probability.Distance
open Lemmas.Probability.Bind Lemmas.Probability.Events
noncomputable section
variable {A W : Type} {o : Oracle A W} {game : Replay A W o}
  (x : Installation game) (p : Profile) (b : Counts) (r : Nat) (k : x.Key)

open Theory.Oracle Security.Issuer Security.Issuer.Stage Security.Issuer.Single Security.Issuer.Views
open Service
variable (a : x.Aux)

theorem one {j : J x k} (hj : Journal.within (x.service k) (p.limits b) j)
    (run : j.stopped = false) (act : (x.service k).Action)
    (z : (x.service k).Reply × J x k)
    (hz : possible (turn x p b k (some (x.simulation k a)) j act) z) :
    Journal.within (x.service k) (p.limits b) z.2 := by
  rcases act with q|y
  · simp only [possible,turn] at hz
    split at hz
    · rename_i h
      have room : j.direct < b.direct := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).2
      have calls := hj.2.2.2.1 run
      have hd : j.corrupt ≤ b.corrupt := hj.2.1
      simp only [sign,bind_assoc,pure_bind] at hz
      erw [mem_support_bind_iff] at hz
      obtain ⟨y,_,hz⟩ := hz
      rw [eq_of_mem_support_pure _ hz]
      refine ⟨room,hd,?_,?_,?_,hj.2.2.2.2.2⟩
      · simp only [Profile.limits]; omega
      · intro _; dsimp; omega
      · simp [hj.2.2.2.2.1]
    · exact Journal.paid _ _ _ hj run _ z hz
  · exact Journal.paid _ _ (x.simulation k a) hj run (.inr y) z hz

theorem limits (n : Nat) (program : (x.service k).Strategy game.State n) (j : J x k)
    (hj : Journal.within (x.service k) (p.limits b) j) (run : j.stopped = false)
    (z : Z x k) (hz : possible (x.single p b k (some (x.simulation k a)) n j program) z) :
    Journal.within (x.service k) (p.limits b) z.2 := by
  induction n generalizing j with
  | zero =>
    rw [possible,Installation.single] at hz
    erw [support_map, Set.mem_image] at hz
    obtain ⟨_,_,rfl⟩ := hz
    exact hj
  | succ n ih =>
    rw [possible,Installation.single,mem_support_bind_iff] at hz
    obtain ⟨(v|⟨act,next⟩),_,hz⟩ := hz
    · rw [eq_of_mem_support_pure _ hz]
      exact hj
    · erw [mem_support_bind_iff] at hz
      obtain ⟨⟨w,y⟩,hy,hz⟩ := hz
      have ht := one x p b k a hj run act (w,y) hy
      change z ∈ support (if y.stopped then pure (none,y) else _) at hz
      split at hz
      · rw [eq_of_mem_support_pure _ hz]
        exact ht
      · rename_i h
        exact ih (next w) y ht (Bool.eq_false_iff.mpr h) hz

theorem fee (first : p ≠ Profile.multiple) : paid x p b k a := by
  intro z hz
  rw [chosen x p b k first,possible,support_map] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  have within := limits x p b k a _ (strategy x k) _ (Journal.initial _ _) rfl t ht
  refine ⟨?_,Nat.zero_le _,fun _ => within.2.2.2.2.1⟩
  have eq : p.signing b = p.extraCall + (b.direct + b.corrupt) := by
    rcases p with ⟨_|_,_|_⟩ <;> simp [Profile.signing,Profile.extraCall,add_comm]
  rw [eq]
  exact Nat.add_le_add_left within.2.2.1 _

theorem close_phase (first : p ≠ Profile.multiple) (ok : x.shows p b r)
    (hk : possible x.keys k) (old : Option game.Row)
    (ha : possible (x.registration.auxiliary k) (some (old,a))) :
    close x p b r k a := by
  have bound := Multiuser.multiuser (x.service k) (p.limits b) (x.simulation k a)
    (p.lazyRate r) (x.price r k) x.depth (strategy x k)
    ((ok k hk).2.2 old a ha).1 (close_single x p b r k first a ok hk old ha)
  rw [close,visible x p b k first,visible x p b k first,fees x p b r k first]
  exact bound.1

end

end CredProofs.Results.SinglePaid
