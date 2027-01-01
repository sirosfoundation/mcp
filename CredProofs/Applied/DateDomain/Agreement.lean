import CredProofs.Applied.DateDomain.Setup

/-! The two original openings come from the credential reader. The DATE
reader supplies only the opening on the difference, or an exceptional
nonzero relation. One public binding test covers either disagreement. -/
namespace CredProofs.DateDomain
open OracleComp ENNReal Primitives Model Installation
noncomputable section
variable {r : ℕ} [Fact r.Prime] {G : Type} [AddCommGroup G] [Module (ZMod r) G]

namespace Plan
variable (s : Plan r G)
abbrev index : Fin s.f.count := (0 : Fin 1)
def slot (q : s.f.Request) (i : Fin 2) := q.slots s.index i
def delta (q : s.f.Request) (C : Fin 2 → G) := C (s.slot q 1) - C (s.slot q 0)

/-- Same statements, accepted single responses and setup as the retained
family. The reader need only supply a compatible second response. -/
def pairs : Challenge :=
  { s.small with
    Witness := s.span.Proof
    valid h z y := ∃ p, z.2.2 s.index = some p ∧
      s.span.compatible h.1 (s.delta z.2.1.1 z.2.1.2) p y }

theorem selection (q : s.f.Request) (h : s.f.WellFormed q) (i : Fin 2) :
    q.positions (s.slot q i) = i :=
  congrFun (show s.f.selected q s.index = id from (h.2.2.2 s.index).2) i

end Plan

namespace Provider
variable {s : Plan r G} (x : Provider s)

abbrev Raw := CoreWitness s.c x.auth 2
abbrev Return := Evidence s.f x.auth

def reveal (v : x.Raw) : x.Return :=
  (⟨v.messages,v.credential,fun _ => ()⟩,v.coins)

/-- A guarded return always contains the authentication and both original
openings. The order follows if the first signed value cannot wrap. -/
def guarded (h : x.old.Parameters) (z : x.old.Submission) (a : x.Return) : Prop :=
  coreRelation x.auth (x.key z.1.1) h.1 (coreInput z.1 z.2.1) (coreWitness a.1 a.2) ∧
  ((a.1.messages 0 : ZMod r).val + s.span.hi < r → x.earlier.valid h z a)

def report (q : s.f.Request) (v : x.Raw) (p y : s.span.Proof) :
    s.c.Opening × s.c.Opening :=
  match s.span.read p y with
  | .inr z => (z,(0,0))
  | .inl (n,b) => ((v.messages 1 - v.messages 0,v.coins (s.slot q 1) - v.coins (s.slot q 0)),
      ((n : ZMod r),b))

def inspect (z : x.old.Submission) (v : Option x.Raw) (y : Option s.span.Proof) :
    Option (s.c.Opening × s.c.Opening) := do
  return x.report z.1.2 (← v) (← z.2.2.2 s.index) (← y)

theorem agree (h : x.old.Parameters) (z : x.old.Submission) (v : x.Raw)
    (p y : s.span.Proof) (form : s.f.WellFormed z.1.2)
    (core : coreRelation x.auth (x.key z.1.1) h.1 (coreInput z.1 z.2.1) v)
    (mate : s.span.compatible h.1 (s.delta z.1.2 z.2.1) p y) :
    x.guarded h z (x.reveal v) ∨ s.c.conflict h.1 (x.report z.1.2 v p y) := by
  have point (i : Fin 2) :
      z.2.1 (s.slot z.1.2 i) = ped h.1 (v.messages i) (v.coins (s.slot z.1.2 i)) := by
    have e := core.2.2 (s.slot z.1.2 i)
    simp only [coreInput,s.selection _ form] at e
    exact e
  have proof := s.span.extracted _ _ _ _ mate
  unfold report
  cases eq : s.span.read p y with
  | inr z' =>
    rw [eq] at proof
    obtain ⟨a,b⟩ := z'
    right
    refine ⟨proof.1,?_⟩
    change a • h.1.1 + b • h.1.2 = (0 : ZMod r) • h.1.1 + (0 : ZMod r) • h.1.2
    rw [zero_smul,zero_smul,add_zero]
    exact proof.2
  | inl z' =>
    rw [eq] at proof
    obtain ⟨n,b⟩ := z'
    obtain ⟨_,small,opensAt⟩ := proof
    by_cases same : v.messages 1 - v.messages 0 = (n : ZMod r)
    · left
      refine ⟨core,fun first => ⟨⟨core.1,core.2.1,?_⟩,funext core.2.2⟩⟩
      intro i
      have ei : i = s.index := Subsingleton.elim (α := Fin 1) _ _
      subst i
      change ((v.messages (z.1.2.positions (s.slot z.1.2 0))) : ZMod r).val ≤
        (v.messages (z.1.2.positions (s.slot z.1.2 1)) : ZMod r).val
      rw [s.selection _ form,s.selection _ form]
      apply sound (a := (v.messages 0 : ZMod r)) first
      rw [same,ZMod.val_cast_of_lt (lt_of_le_of_lt small s.span.fits)]
      exact small
    · right
      refine ⟨same,?_⟩
      unfold Plan.delta at opensAt
      rw [point,point,difference] at opensAt
      exact opensAt.symm

end Provider
end
end CredProofs.DateDomain
