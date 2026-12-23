import CredProofs.Security.Issuer.History

/-! §VII.B. Denied direct requests have the same visible result even when a keyed issuer charges for the call. -/
namespace CredProofs.Security.Issuer.Single
open OracleComp ENNReal Schemes Primitives

open Model Model.Replay Lemmas.Probability.Expectation Lemmas.Probability.Distance
open Lemmas.Probability.Bind Lemmas.Probability.Events
noncomputable section
variable {A W : Type} {o : Oracle A W} {game : Replay A W o}
  (x : Installation game) (p : Profile) (b : Counts) (r : Nat) (k : x.Key)
open Model.Service Stage
variable (mode : Option (x.service k).Simulation)
abbrev J := (x.service k).Journal
abbrev Z := Option game.State × J x k
def turn (j : J x k) (action : (x.service k).Action) :
    Law ((x.service k).Reply × J x k) :=
  match action with
  | .direct q => if p.1 && j.direct < b.direct then do
      let (sig,t) ← (x.service k).sign {j with direct := j.direct+1} q
      pure (Service.Reply.signed (s := x.service k) sig,
        {t with entitled := if sig.isSome then t.entitled ++ [q] else t.entitled})
    else (x.service k).step (p.limits b) mode j action
  | _ => (x.service k).step (p.limits b) mode j action

def zero {R : Type} (z : R × J x k) := (z.1,{z.2 with calls := 0})

theorem direct (j : J x k) (q : x.base.Request) :
    zero x k <$> turn x p b k mode j (.direct q) =
      zero x k <$> (x.service k).step (p.limits b) mode j (.direct q) := by
  simp only [turn,step,Profile.limits]
  by_cases room : j.direct < b.direct
  · simp only [room,decide_true,Bool.and_true,not_le_of_gt room,↓reduceIte]
    cases h : (x.service k).admitted q
    · have deny : (x.service k).issue q = pure none := by
        change x.admission (x.publish k) q = false at h
        simp [Installation.service,Installation.issue,h]
      cases p.1 <;> simp [sign,deny,zero]
    · cases p.1 <;> rfl
  · simp [room]

theorem standard (j : J x k) (a : (x.service k).Action) :
    zero x k <$> turn x p b k mode j a =
    zero x k <$> (x.service k).step (p.limits b) mode j a := by
  rcases a with q|_
  · exact direct x p b k mode j q
  · rfl

theorem irrelevant {A W : Type} {o : Oracle A W} (s : Service o) (b : Limits)
    (mode : Option s.Simulation) (j : s.Journal) (a : s.Action) (n : Nat) :
    let clean := fun z : s.Reply × s.Journal => (z.1,{z.2 with calls := 0})
    clean <$> s.step b mode {j with calls := n} a = clean <$> s.step b mode j a := by
  intro clean
  rcases a with q|⟨i,m⟩|⟨i,t⟩|addr|i
  · simp only [step]
    split
    · rfl
    split
    · rfl
    simp only [sign,bind_assoc,pure_bind,map_bind,map_pure,clean]
  · simp only [step,reserve]
    split
    · simp only [map_bind]
      congr 1
      funext y
      split
      · rfl
      cases mode <;> simp only [sign,map_bind,map_pure,bind_assoc,pure_bind,clean]
      congr 1
      funext a
      cases a <;> simp
    · rfl
  · simp only [step]
    split
    · rfl
    split
    · rename_i _ _ a _
      cases mode <;> cases a <;> simp only [map_bind,map_pure,clean]
    · rfl
  · simp only [step]
    split
    · rfl
    · simp only [map_bind,map_pure,clean]
  · simp only [step,release]
    split
    · rfl
    · rename_i _ _ a _
      split
      · rfl
      · cases a <;> simp only [sign,bind_assoc,pure_bind,map_bind,map_pure,clean]
        congr 1
        funext q
        cases q <;> rfl
    · rfl

theorem integrate {R Y : Type} (P Q : Law (R × J x k))
    (h : zero x k <$> P = zero x k <$> Q) (f g : R × J x k → Law Y)
    (step : ∀ a j n, f (a,{j with calls := n}) = g (a,j)) :
    P >>= f = Q >>= g := by
  have inv (z : R × J x k) : f z = g (zero x k z) :=
    step z.1 {z.2 with calls := 0} z.2.calls
  have other (z : R × J x k) : f z = g z := step z.1 z.2 z.2.calls
  calc
    _ = (zero x k <$> P) >>= g := by rw [bind_map_left]; exact congrArg _ (funext inv)
    _ = _ := by
      rw [h,bind_map_left]
      exact congrArg _ (funext fun z => (inv z).symm.trans (other z))

theorem law (m : Nat) (program : (x.service k).Strategy game.State m) (j : J x k) (t : Nat) :
    zero x k <$> x.single p b k mode m {j with calls := t} program =
    zero x k <$> (x.service k).execute (p.limits b) mode m j program := by
  induction m generalizing j t with
  | zero =>
    rw [Installation.single,execute]
    erw [Functor.map_map,Functor.map_map]
    rfl
  | succ m ih =>
    rw [Installation.single,execute,map_bind,map_bind]
    congr 1
    funext a
    rcases a with y|⟨a,next⟩
    · simp only [map_pure,zero]
    · simp only [map_bind]
      refine integrate x k (turn x p b k mode {j with calls := t} a)
        ((x.service k).step (p.limits b) mode j a) ?_ _ _ ?_
      · exact (standard x p b k mode _ a).trans (irrelevant _ _ _ _ _ _)
      · intro w z n
        simp only
        by_cases stop : z.stopped = true
        · rw [ite_eq_left stop,ite_eq_left stop,map_pure,map_pure]
          rfl
        · rw [ite_eq_right stop,ite_eq_right stop]
          exact ih (next w) z n

end

end CredProofs.Security.Issuer.Single
