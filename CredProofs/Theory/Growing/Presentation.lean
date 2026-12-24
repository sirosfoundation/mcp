import CredProofs.Theory.Growing.Series

/-! Projection with ordinary bit tapes. Program classes and closure are
quantified over sequences, before the challenge index or parameters. -/
namespace CredProofs.Theory.Growing
open Model Model.Installation Primitives OracleComp
open CredProofs.Theory.Composition
open Lemmas.Probability.Distance
noncomputable section

structure Prover (d : Series) where
  length : Nat → Nat
  write : ∀ n, (d n).s.Writer (Bits (length n))

namespace Prover
variable {d : Series} (p : Prover d) (k : Keys d)

abbrev Extract := ∀ n, ((d n).s.trial (k n)).Reader (Bits (p.length n))

def cases : Points d := fun n =>
  ⟨k n,Bits (p.length n),uniform _,uniform _,p.write n⟩

def output (e : Readers (p.cases k)) : p.Extract k :=
  fun n => (d n).s.ordinary (k n) ((p.cases k n).readers (e n))

def loss (e : p.Extract k) (n : Nat) :=
  ((d n).s.trial (k n)).miss (uniform (Bits (p.length n))) (p.write n) (e n)

theorem no_state_fee : Small (adjustment (p.cases k)) := by
  intro j
  refine ⟨0,fun n _ => ?_⟩
  simp [adjustment,cases,distance_self]

end Prover

variable {d : Series} {k : Keys d}

structure Presentation (d : Series) (k : Keys d) where
  writers : Prover d → Prop
  readers : ∀ p : Prover d, p.Extract k → Prop

def Presentation.closes (q : Presentation d k) (a : Policy d k) : Prop :=
  ∀ p, q.writers p → ∃ h : Codes (p.cases k), Small (sampling (p.cases k) h) ∧
    eligible (p.cases k) h a (fun e => q.readers p (p.output k e))

def Presentation.knowledge (q : Presentation d k) : Prop :=
  ∀ p, q.writers p → ∃ e, q.readers p e ∧ Small (p.loss k e)

theorem knowledge (q : Presentation d k) (a : Policy d k)
    (poly : Polynomial fun n => (d n).f.count+1)
    (close : q.closes a) (proofs : a.localKnowledge) (binding : a.secure) :
    q.knowledge := by
  intro p adm
  obtain ⟨h, sample, ok⟩ := close p adm
  obtain ⟨e, allow, good⟩ := recover (p.cases k) h a _ poly ok proofs binding
    sample (p.no_state_fee k)
  refine ⟨p.output k e, allow, good.mono fun n => ?_⟩
  exact Knowledge.ordinary_error_le_opening_error (d n).s (k n) _ (p.write n)
    ((p.cases k n).readers (e n))

/-- The rates are per occurrence. Each member simulator is independent
on a fixed true input, with shared openings prepared before any call. -/
structure Honest (z : Profile) where
  dummy : z.c.Message
  head : z.s.core.Simulator
  rest : ∀ i, (z.s.members i).Simulator
  permit : z.s.Simulator → Prop
  rates : z.Index → Cost
  hide : z.c.PublicHiding
  core : z.s.coreComplete 0
  members : ∀ i u x w, possible z.c.setup u → z.f.localRelation u i x w →
    (z.s.members i).failure () u x w ≤ 0
  corePrivate : z.s.corePrivate head (rates 0)
  membersPrivate : ∀ i u x w, possible z.c.setup u → z.f.localRelation u i x w →
    distance ((z.s.members i).real u x w) ((z.s.members i).simulated (rest i) u x)
      ≤ rates i.succ
  allowed : permit (z.s.dummy dummy head (z.f.byMember z.s.members rest))

def Statistical (b : ∀ n, Honest (d n)) :=
  ∃ err : Nat → Cost, Small err ∧ ∃ sim : ∀ n, (d n).s.Simulator,
    ∀ n, (b n).permit (sim n) ∧ (d n).s.honestSetup (sim n) ∧
      (d n).s.Accurate (sim n) (err n)

theorem honest (b : ∀ n, Honest (d n))
    (poly : Polynomial fun n => (d n).f.count+1)
    (sim : Small fun n => avg (b n).rates) :
    (∀ n, (d n).s.Reliable 0) ∧ Statistical b := by
  have one (n : Nat) := Corollaries.perfect_and_private_of_core_and_members
    (d n).s (b n).dummy (b n).head (b n).rest (b n).permit ((b n).rates 0)
    (fun i => (b n).rates i.succ) (b n).core (b n).members (b n).hide
    (b n).corePrivate (b n).membersPrivate (b n).allowed
  refine ⟨fun n => (one n).1, _, sim.polynomial poly, ?_⟩
  choose s ok using fun n => (one n).2
  exact ⟨s,fun n => by rw [scale]; exact ok n⟩

end
end CredProofs.Theory.Growing
