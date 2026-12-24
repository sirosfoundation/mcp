import CredProofs.Security.Issuer.Budget
import CredProofs.Security.Issuer.Prefix
import CredProofs.Security.Issuer.Comparison

/-! §VII.B–C. Compare the reporter after the same phase, averaging over real draws before the auxiliary row is inserted. -/
namespace CredProofs.Security.Issuer.Report
open OracleComp ENNReal Schemes Primitives

open Model Model.Replay Lemmas.Probability.Expectation Lemmas.Probability.Distance
open Lemmas.Probability.Bind Lemmas.Probability.Events
noncomputable section
variable {A W : Type} {o : Oracle A W} {game : Replay A W o}
  (x : Installation game) (p : Profile) (b : Counts) (r : Nat) (k : x.Key)

open Stage Comparison Prefix Budget
variable (sh : W → Law (List W))

def read (z : View x) : Law (List game.Row × Option x.Out) := do
  let h := x.phase k z.1 z.2.1 z.2.2
  if z.1.isNone then return (h.entitled,none)
  let t ← given (game:=game) sh h
  return (h.entitled,x.report (x.publish k) t.1.1.2.1 t.1.2 t.2)

def trial (a : Option x.Aux) := view x p b k a >>= read x k sh

theorem eager_read (e : game.Reader) (honest : eagerOk x p b r k)
    (survives : x.survives p b e sh) (hk : possible x.keys k) :
    mean (x.eager p b k) (fun z =>
      probability (given (game:=game) sh (x.phase k z.1 z.2.table z.2.entitled)) e.issuerEvent) ≤
    probability (trial x p b k sh none) (actual x.registration k) := by
  have eq : view x p b k none = x.base.observe <$> x.eager p b k := by
    rw [Installation.eager,Functor.map_map]
    rfl
  rw [trial,eq,bind_map_left,bind_probability]
  refine monotone _ _ _ ?_
  intro z hz
  have live := (honest z hz).1
  simp only [Service.observe,read,Option.isNone_iff_eq_none,live,
    ↓reduceIte,probability,bind_pure_comp,prEvent_map]
  exact prEvent_mono_of_support _ _ _ (survives.2 k hk z hz)

theorem paid_read (old : Option game.Row) (a : x.Aux) (ok : paid x p b k a) :
    probability (trial x p b k sh (some a)) (extended x.registration k (some (old,a))) ≤
    probability (ticket x p b k sh (some (old,a))) x.wins := by
  simp only [trial,view,bind_map_left,ticket,bind_probability]
  refine monotone _ _ _ ?_
  rintro ⟨⟨v,j⟩,n⟩ hz
  cases v with
  | none =>
    simp [read,Service.observe,extended,succeeds,probability]
  | some v =>
    have eq : j.successes = j.entitled := (ok _ hz).2.2 (by simp)
    simp only [Service.observe,read,Option.isNone_some,Bool.false_eq_true,
      ↓reduceIte,probability,bind_pure_comp,prEvent_map]
    apply prEvent_mono
    rintro t ⟨out,hy,_,eq',win⟩
    cases eq'
    exact ⟨out,hy,by rw [eq]; exact win⟩

theorem moved (old : Option game.Row) (a : x.Aux) (ok : paid x p b k a)
    (le : close x p b r k a) :
    probability (trial x p b k sh none) (extended x.registration k (some (old,a))) ≤
    probability (ticket x p b k sh (some (old,a))) x.wins +
      (weight x p b r k + (b.corrupt : Cost) * p.lazyRate r) := by
  let : MeasurableSpace (List game.Row × Option x.Out) := ⊤
  refine (prEvent_le_prEvent_add_measureETVDist _ (trial x p b k sh (some a)) _
    Measurable.of_discrete).trans ?_
  exact add_le_add (paid_read x p b k sh old a ok)
    ((distance_bind_le_of_common_kernel _ _ (read x k sh)).trans le)

theorem per_key (dec : x.registration.Decomposes) (policy : x.policy p b) (sup : x.supply p r)
    (hk : possible x.keys k) (ok : stage x p b r k) :
    probability (trial x p b k sh none) (actual x.registration k) ≤
    probability (x.registration.auxiliary k >>= ticket x p b k sh) x.wins +
      (weight x p b r k + (b.corrupt : Cost) * p.lazyRate r) + Prepended.feeAux p r := by
  rw [bind_probability]
  refine averaged x.registration p k r _ dec policy.1 (fun e => sup e k hk) _ _ _ ?_
  rintro (_|⟨old,a⟩) ha
  · have zero : ∀ w, ¬ extended x.registration k none w := by simp [extended,succeeds]
    rw [show probability _ _ = 0 from prEvent_eq_zero_of_forall_mem_support _ _ (fun w _ => zero w)]
    exact zero_le
  · exact moved x p b r k sh old a (ok.2 old a ha).1 (ok.2 old a ha).2

theorem total (e : game.Reader) (dec : x.registration.Decomposes) (policy : x.policy p b) (sup : x.supply p r)
    (survives : x.survives p b e sh) (report : x.reporter p b sh)
    (all : ∀ k, possible x.keys k → stage x p b r k) :
    probability (game.trials sh) e.issuerEvent ≤
      probability x.provider x.wins + x.exposure p b r + p.supply b r := by
  rw [conditional_mean x p b sh policy]
  have sub := monotone x.keys _ _ (fun k hk =>
    (eager_read x p b r k sh e (all k hk).1 survives hk).trans
      (per_key x p b r k sh dec policy sup hk (all k hk)))
  refine sub.trans_eq ?_
  have eq : b.corrupt * p.lazyRate r + Prepended.feeAux p r = p.supply b r := by
    rcases p with ⟨_|_,_|_⟩ <;>
      simp [Profile.lazyRate,Prepended.feeAux,Profile.supply,Profile.bbs,div_eq_mul_inv]
    ring
  change x.provider = x.switched p b sh at report
  rw [report,identity,bind_probability,← eq]
  simp only [Lemmas.Probability.Expectation.add,constant]
  change _ + (x.exposure p b r + _) + _ = _
  ac_rfl

end

end CredProofs.Security.Issuer.Report
