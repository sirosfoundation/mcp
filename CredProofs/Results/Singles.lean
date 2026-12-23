import CredProofs.Results.SingleLive

/-! §VII.B–C. One credential per slot. Every charged comparison is on the earlier table. Use the delayed-issuance theorem from §V.D. -/
namespace CredProofs.Results.Singles
open OracleComp ENNReal Schemes Primitives

open Model Model.Replay Lemmas.Probability.Expectation Lemmas.Probability.Distance
open Lemmas.Probability.Bind Lemmas.Probability.Events
noncomputable section
variable {A W : Type} {o : Oracle A W} {game : Replay A W o}
  (x : Installation game) (p : Profile) (b : Counts) (r : Nat) (k : x.Key)

open Theory.Oracle Security.Issuer Security.Issuer.Stage Security.Issuer.Single Security.Issuer.Views
open Service SingleLive
variable (first : p ≠ Profile.multiple) (policy : x.policy p b) (showing : x.shows p b r)
  (hk : possible x.keys k)

include first policy showing hk

theorem actual (n : Nat) (program : (x.service k).Strategy game.State n)
    (j : J x k) (start : ok x p b r k j) (z : Z x k)
    (hz : possible ((x.service k).execute (p.limits b) none n j program) z) :
    z.1 ≠ none ∧ ok x p b r k z.2 := by
  induction n generalizing j with
  | zero =>
    rw [possible,execute] at hz
    erw [support_map, Set.mem_image] at hz
    obtain ⟨_,_,rfl⟩ := hz
    exact ⟨by simp,start⟩
  | succ n ih =>
    rw [possible,execute,mem_support_bind_iff] at hz
    obtain ⟨(v|⟨act,next⟩),_,hz⟩ := hz
    · rw [eq_of_mem_support_pure _ hz]
      exact ⟨by simp,start⟩
    · erw [mem_support_bind_iff] at hz
      obtain ⟨⟨w,y⟩,hy,hz⟩ := hz
      have each : turnOk x p b r k j act := by
        rcases act with q|⟨i,m⟩|⟨i,u⟩|a|i
        · exact SingleLive.direct x p b r k start policy hk q
        · exact SingleLive.reserve x p b r k start i m
        · exact SingleLive.display x p b r k start hk first showing i u
        · exact SingleLive.read x p b r k start a
        · exact SingleLive.release x p b r k start policy hk i
      have ht : ok x p b r k y := each (w,y) hy
      change z ∈ support (if y.stopped then pure (none,y) else _) at hz
      rw [ht.2.1,ite_eq_right (by decide : ¬ false = true)] at hz
      exact ih (next w) y ht hz

theorem eager : eagerOk x p b r k := by
  intro z hz
  obtain ⟨t,ht,eq⟩ := support_left x p b k first z hz
  have init : ok x p b r k (x.service k).start := by
    refine ⟨fun _ => trivial,rfl,?_,Nat.zero_le _,History.init x p b r k⟩
    simp [Legal,Service.start]
  obtain ⟨returned,_,_,issued,reads,shows,account⟩ :=
    actual x p b r k first policy showing hk x.depth (strategy x k) _ init t ht
  have hv : t.1 = z.1 := congrArg Prod.fst eq
  have table : t.2.table = z.2.table := congrArg (fun y => y.2.1) eq
  have rows : (show List x.base.Request from t.2.entitled) = z.2.entitled :=
    congrArg (fun y => y.2.2.1) eq
  have visits : (show History.Visits x from t.2.visits) = z.2.visits :=
    congrArg (fun y => y.2.2.2) eq
  have used : History.active x p b k t.2.visits := by
    intro v h
    exact ⟨z,hz,by rw [← visits]; exact h⟩
  obtain ⟨size,cost⟩ := account used
  rw [← hv,← table,← rows]
  refine ⟨returned,History.lift (Nat.add_le_add (reads.trans_eq (prior p b first))
    (Nat.mul_le_mul_left _ shows)) size,issued,?_⟩
  change History.debit x r k z.2.visits ≤ History.elapsed p b r b.shows
  rw [← visits]
  exact cost.trans (History.later p b r shows)

theorem one : stage x p b r k :=
  ⟨eager x p b r k first policy showing hk,fun old a ha =>
    ⟨SinglePaid.fee x p b k a first,SinglePaid.close_phase x p b r k a first showing hk old ha⟩⟩

end

end CredProofs.Results.Singles
