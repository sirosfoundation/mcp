import CredProofs.Applied.DateDomain.Lower

/-! A quantitative lower bound on both actual projections. Every reader
has a specific comparison client. Its eligibility is a separate premise. -/
namespace CredProofs.DateDomain
open OracleComp ENNReal Primitives Model Installation
noncomputable section
variable {r : ℕ} [Fact r.Prime] {G : Type} [AddCommGroup G] [Module (ZMod r) G]

namespace Provider
variable {s : Plan r G} (x : Provider s) (n : ℕ)

def submitWrap := s.submit x n (-1) 0 (fun _ _ => none)
def projected := x.plus.projectFamily (x.submitWrap n)
def tape := x.plus.familyTape s.tape
def saved := (s.d.previous s.ms).tape x.tape
def retained := (s.d.previous s.ms).writer (x.projected n)

theorem sameProjection (body : x.plus.Parameters → s.Tape → Option x.core.Proof) :
    x.plus.projectFamily (s.submit x n (-1) 0 body) = x.projected n := rfl

theorem refused (h : x.plus.Parameters) (v : s.Tape) :
    ¬ x.extended.accepts h (x.submitWrap n h v) := by
  rintro ⟨_,⟨_,bad,_⟩,_⟩
  cases bad

theorem always (h : s.large.Public) (v : x.plus.FamilyTape s.Tape) :
    s.large.accepts h (x.projected n h v) := by
  refine ⟨rfl,s.form n,?_⟩
  let C := Plan.points h.1 (-1) (0 : ZMod r) v.2.1
  intro i
  change Fin 2 at i
  fin_cases i
  · exact ⟨_,rfl,s.limit.accepts (h.2 (0 : Fin 2)) h.1 C n (C 1)
      0 (v.2.1 1) v.2.2.2 rfl (by simp)⟩
  · exact ⟨_,rfl,s.span.accepts (h.2 (1 : Fin 2)) h.1 C n (C 1 - C 0)
      (0 - (-1)) (v.2.1 1 - v.2.1 0) v.2.2.1 (difference _ _ _ _ _)
      (wrapped s.span.pos s.span.fits).1⟩

abbrev KeptTape := s.d.system.Parameter × x.plus.FamilyTape s.Tape

theorem priorAlways (h : s.small.Public) (v : x.KeptTape) :
    s.small.accepts h (x.retained n h v) := by
  refine ⟨rfl,Theory.Append.Projection.form s.d (s.form n),?_⟩
  intro i
  change Fin 1 at i
  fin_cases i
  exact (x.always n (h.1,s.d.pack s.ms h.2 v.1) v.2).2.2 (1 : Fin 2)

def newClient (e : s.large.Reader (x.plus.FamilyTape s.Tape)) : s.c.Client :=
  report (s.d.members s.ms) x.tape e fun v w =>
    s.take v.2.1 (w (1 : Fin 2)).values (w (1 : Fin 2)).coins

def oldClient (e : s.small.Reader x.KeptTape) : s.c.Client :=
  report s.ms x.saved e fun v w =>
    s.take v.2.2.1 (w (0 : Fin 1)).values (w (0 : Fin 1)).coins

theorem enlargedBound (e : s.large.Reader (x.plus.FamilyTape s.Tape)) :
    1 ≤ s.large.miss x.tape (x.projected n) e + s.c.advantage (x.newClient e) := by
  apply lower _ _ _ _ _ (x.always n)
  intro h v w valid
  have good := valid (1 : Fin 2)
  exact s.take_ok h.1 v.2.1 _ _ good.1 good.2

theorem retainedBound (e : s.small.Reader x.KeptTape) :
    1 ≤ s.small.miss x.saved (x.retained n) e + s.c.advantage (x.oldClient e) := by
  apply lower _ _ _ _ _ (x.priorAlways n)
  intro h v w valid
  have good := valid (0 : Fin 1)
  exact s.take_ok h.1 v.2.2.1 _ _ good.1 good.2

def reductions (large : s.large.Rules) (small : s.small.Rules)
    (allowed : s.c.Client → Prop) : Prop :=
  (∀ e, large.reader _ x.tape (x.projected n) e → allowed (x.newClient e)) ∧
  (∀ e, small.reader _ x.saved (x.retained n) e → allowed (x.oldClient e))

/-- The projections are precisely the ones required by the presentation
and retained-block classes. No claim for an arbitrary restricted class. -/
theorem excluded (bs : x.plus.Classes x.key) (b : s.small.Rules) (z : s.d.star.Rules)
    (allowed : s.c.Client → Prop) {ε β : Cost} (strict : ε + β < 1)
    (safe : s.c.Binding allowed β) (close : x.reductions n bs.family b allowed)
    (admitted : bs.family.writer _ x.tape (x.projected n)) :
    ¬ s.large.Knowledge bs.family ε ∧
    ((s.d.blocks s.ms).closes bs.family (s.d.rules s.ms b z) → ¬ s.small.Knowledge b ε) := by
  constructor
  · intro valid
    obtain ⟨e,ok,miss⟩ := valid _ _ _ admitted
    exact strict.not_ge ((x.enlargedBound n e).trans (add_le_add miss (safe _ (close.1 _ ok))))
  · intro cls valid
    have incl := (cls _ _ _ admitted).1 0
    obtain ⟨e,ok,miss⟩ := valid _ _ _ incl
    exact strict.not_ge ((x.retainedBound n e).trans (add_le_add miss (safe _ (close.2 _ ok))))

end Provider
end
end CredProofs.DateDomain
