import CredProofs.Applied.DateDomain.Recovery

/-! No issuance, log, signing distribution or honest-input hypothesis is
available to the opening experiment. Domain constrains the actual relation. -/
namespace CredProofs.DateDomain
open OracleComp ENNReal Primitives Model Installation
noncomputable section
variable {r : ℕ} [Fact r.Prime] {G : Type} [AddCommGroup G] [Module (ZMod r) G]

namespace Provider
variable {s : Plan r G} (x : Provider s)


structure Classes where
  core : x.base.Rules
  mate : s.pairs.Rules
  admitted : s.c.Client → Prop

variable (b : x.Classes) {T : Type} (t : Law T) (p : x.old.Writer T)
    (eligible : x.earlier.Reader T → Prop)

def closed : Prop :=
  b.core.writer _ (x.old.coreTape t) (x.old.submitCore x.key p) ∧
  b.mate.writer _ (x.old.familyTape t) (x.old.projectFamily p) ∧
  ∀ c m, b.core.reader _ (x.old.coreTape t) (x.old.submitCore x.key p) c →
    b.mate.reader _ (x.old.familyTape t) (x.old.projectFamily p) m →
    eligible (x.recover c) ∧ b.admitted (x.binding t p c m)

def qualified (C M B : Cost) : Prop :=
  x.base.Knowledge b.core C ∧ s.pairs.Knowledge b.mate M ∧ s.c.Binding b.admitted B

theorem guardedAt {C M B : Cost} (q : x.qualified b C M B) (ok : x.closed b t p eligible) :
    ∃ e, eligible e ∧ x.guardMiss t p e ≤ C + M + B := by
  obtain ⟨c,ic,lc⟩ := q.1 _ _ _ ok.1
  obtain ⟨m,im,lm⟩ := q.2.1 _ _ _ ok.2.1
  obtain ⟨allowed,client⟩ := ok.2.2 c m ic im
  exact ⟨_,allowed,(x.recoverBound t p c m).trans
    (add_le_add (add_le_add lc lm) (q.2.2 _ client))⟩

theorem byAuth (dom : x.Domain) (e : x.earlier.Reader T) :
    x.earlier.miss t p e ≤ x.guardMiss t p e := by
  unfold Challenge.miss guardMiss probability
  refine prEvent_mono _ _ _ fun z miss => ⟨miss.1,?_⟩
  rintro ⟨a,found,v,h⟩
  exact miss.2 ⟨a,found,h (dom _ _ _ miss.1.1.1 v.1)⟩

theorem knowledge (old : x.earlier.Rules) {C M B : Cost}
    (dom : x.Domain) (q : x.qualified b C M B)
    (ok : ∀ (T : Type) (t : Law T) (p : x.old.Writer T), old.writer T t p →
      x.closed b t p (old.reader T t p)) :
    x.earlier.Knowledge old (C + M + B) := by
  intro T t p allowed
  obtain ⟨e,good,bound⟩ := x.guardedAt b t p _ q (ok _ _ _ allowed)
  exact ⟨e,good,(x.byAuth t p dom e).trans bound⟩

end Provider
end
end CredProofs.DateDomain
