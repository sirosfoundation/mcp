import CredProofs.Security.Issuer.Prepended

/-! §VII.C–D. Terminal projections shared by the two controller arguments. The reader keeps the actual prefix. -/
namespace CredProofs.Security.Issuer.Stage
open OracleComp ENNReal Schemes Primitives

open Model Model.Replay Lemmas.Probability.Expectation Lemmas.Probability.Distance
open Lemmas.Probability.Bind Lemmas.Probability.Events
noncomputable section
variable {A W : Type} {o : Oracle A W} {game : Replay A W o}
  (x : Installation game) (p : Profile) (b : Counts) (r : Nat) (k : x.Key)

abbrev Terminal := Option game.State × x.base.Journal
abbrev View := Option game.State × Table A W × List x.base.Request
abbrev Ticket := Receipt x.Key game.Row x.Out

def cost (z : Terminal x) : Cost :=
  (z.2.visits.map fun v => x.price r k v.1 v.2.1 v.2.2).sum

def weight := mean (x.eager p b k) (cost x r k)

def eagerOk : Prop :=
  ∀ z, possible (x.eager p b k) z →
    z.1 ≠ none ∧
    Replay.cover (p.cells b) (fun a => (z.2.table a).isSome) ∧
    (∀ m ∈ z.2.entitled, game.issued (x.publish k) (x.row m)) ∧
    cost x r k z ≤ p.exposure b r

def paid (a : x.Aux) : Prop :=
  ∀ z, possible (x.run p b k (some a)) z →
    p.extraCall + z.1.2.calls ≤ p.signing b ∧ z.2 ≤ p.checks b ∧
    (z.1.1 ≠ none → z.1.2.successes = z.1.2.entitled)

def view (a : Option x.Aux) : Law (View x) :=
  (fun t => x.base.observe t.1) <$> x.run p b k a

def close (a : x.Aux) : Prop :=
  distance (view x p b k none) (view x p b k (some a)) ≤
    weight x p b r k + (b.corrupt : Cost) * p.lazyRate r

def stage : Prop :=
  eagerOk x p b r k ∧
  ∀ old a, possible (x.registration.auxiliary k) (some (old,a)) →
    paid x p b k a ∧ close x p b r k a

theorem priority (policy : x.policy p b)
    (all : ∀ k, possible x.keys k → stage x p b r k)
    (h : Phase A W game.Issuer game.State game.Row) (hh : possible game.first h) :
    Replay.cover (p.cells b) (fun a => (h.table a).isSome) ∧
      ∀ m ∈ h.entitled, game.issued h.issuer m := by
  have law : (Prod.fst <$> x.prior p b) =ᵈ game.first := policy.2.1
  unfold possible at hh
  rw [← support_eq_of_evalDistEq law,support_map] at hh
  obtain ⟨z,hz,rfl⟩ := hh
  simp only [Installation.prior,mem_support_bind_iff,mem_support_pure_iff] at hz
  obtain ⟨k,hk,y,hy,rfl⟩ := hz
  obtain ⟨_,cover,issued,_⟩ := (all k hk).1 y hy
  refine ⟨cover,?_⟩
  intro m hm
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
  exact issued q hq

theorem exposure (all : ∀ k, possible x.keys k → stage x p b r k) :
    x.exposure p b r ≤ p.exposure b r :=
  bound _ _ _ (fun k hk => bound _ _ _ (fun z hz => ((all k hk).1 z hz).2.2.2))

end

end CredProofs.Security.Issuer.Stage
