import CredProofs.Applied.DateDomain.Knowledge
import CredProofs.Applied.DateDomain.Strict
import CredProofs.Applied.DateDomain.Deadline
import CredProofs.Theory.Append.Knowledge

/-! Route B and the two failures of standalone qualification apply to
exactly the same installation, deadline, class and challenge law. -/
namespace CredProofs.DateDomain
open OracleComp ENNReal Primitives Model Installation
noncomputable section
variable {r : ℕ} [Fact r.Prime] {G : Type} [AddCommGroup G] [Module (ZMod r) G]

namespace Provider
variable {s : Plan r G} (x : Provider s)


theorem survives (b : x.Classes) (old : x.earlier.Rules) (final : x.extended.Rules)
    (z : s.d.star.Rules) (binding : s.c.Client → Prop)
    {C M B D E J : Cost} (dom : x.Domain) (q : x.qualified b C M B)
    (ok : ∀ (T : Type) (t : Law T) (p : x.old.Writer T), old.writer T t p →
      x.closed b t p (old.reader T t p))
    (fresh : s.deadlineInputs z D E) (bind : s.c.Binding binding J)
    (close : s.d.closed x.old x.key final old z binding) :
    x.earlier.Knowledge old (C + M + B) ∧ s.d.star.Knowledge z (D + E) ∧
    x.extended.Knowledge final (C + M + B + (D + E) + J) := by
  have K := x.knowledge b old dom q ok
  have F := s.deadline fresh
  exact ⟨K,F,Theory.Append.Knowledge.appendOpenedKnowledge s.d x.old x.key
    final old z binding _ _ _ K F bind close⟩

/-- An applicability separation. No implication about other definitions of
a standalone predicate, or classes omitting the displayed projected writer. -/
theorem contrast (b : x.Classes) (old : x.earlier.Rules) (final : x.extended.Rules)
    (z : s.d.star.Rules) (binding : s.c.Client → Prop)
    {C M B D E J : Cost} (dom : x.Domain) (q : x.qualified b C M B)
    (ok : ∀ (T : Type) (t : Law T) (p : x.old.Writer T), old.writer T t p →
      x.closed b t p (old.reader T t p))
    (fresh : s.deadlineInputs z D E) (bind : s.c.Binding binding J)
    (close : s.d.closed x.old x.key final old z binding)
    (n : ℕ) (body : x.plus.Parameters → s.Tape → Option x.core.Proof)
    (writer : final.writer _ s.tape (s.submit x n (-1) 0 body))
    (bs : x.plus.Classes x.key) (small : s.small.Rules)
    (project : ∀ (T : Type) (t : Law T) (p : x.plus.Writer T), final.writer T t p →
      x.plus.projects x.key bs t p)
    (blocks : (s.d.blocks s.ms).closes bs.family (s.d.rules s.ms small z))
    (allowed : s.c.Client → Prop) {ε β : Cost} (strict : ε + β < 1)
    (safe : s.c.Binding allowed β) (red : x.reductions n bs.family small allowed) :
    (x.earlier.Knowledge old (C + M + B) ∧ s.d.star.Knowledge z (D + E) ∧
     x.extended.Knowledge final (C + M + B + (D + E) + J)) ∧
    ¬ s.large.Knowledge bs.family ε ∧ ¬ s.small.Knowledge small ε := by
  have projection := (project _ _ _ writer).2
  rw [x.sameProjection n body] at projection
  obtain ⟨wide,retained⟩ := x.excluded n bs small z allowed strict safe red projection
  exact ⟨x.survives b old final z binding dom q ok fresh bind close,wide,retained blocks⟩

end Provider
end
end CredProofs.DateDomain
