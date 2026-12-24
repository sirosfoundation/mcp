import CredProofs.Theory.Growing.Siblings

/-! The two uses of random-role knowledge have a common sampler for
all sibling public parameters. No efficiency conclusion is derived. -/
namespace CredProofs.Theory.Growing
open Model Primitives ENNReal
noncomputable section

variable {d : Series} {k : Keys d}
abbrev Shared (d : Series) := ∀ n, (d n).Siblings

def charge (h : Shared d) (n : Nat) := avg ((d n).cost (h n))

def fill (x : Points d) (h : Shared d) (v : ∀ n, Seed (x n).T) : Codes x :=
  fun n => (d n).supply (h n) (v n)

theorem sample_bound (x : Points d) (h : Shared d) (v : ∀ n, Seed (x n).T)
    (ok : ∀ n, (x n).approx = (v n).law) (fee : Small (charge h)) :
    Small (sampling x (fill x h v)) := by
  apply fee.mono
  intro n
  exact ENNReal.div_le_div_right (Finset.sum_le_sum fun i _ =>
    pointwise (x n) (h n) (v n) (ok n) i) _

def original (p : Prover d) (n : Nat) : Seed (Bits (p.length n)) :=
  ⟨p.length n,id⟩

def projects (q : Presentation d k) (a : Policy d k) (h : Shared d) :=
  ∀ p, q.writers p → eligible (p.cases k) (fill (p.cases k) h (original p)) a
    (fun e => q.readers p (p.output k e))

theorem closure (q : Presentation d k) (a : Policy d k) (h : Shared d)
    (project : projects q a h) (fee : Small (charge h)) : q.closes a := by
  intro p adm
  refine ⟨fill (p.cases k) h (original p),
    sample_bound (p.cases k) h (original p) ?_ fee, project p adm⟩
  intro n
  change uniform (Bits (p.length n)) = id <$> uniform (Bits (p.length n))
  exact (id_map _).symm

/-- Scope appendix, growing suites. One sampler per occurrence works for
both stages, and the exposed-state approximation is paid only once.
All program closures precede the uniform draws. -/
theorem fromSiblings (i : Issue d) (v : i.States) (h : Shared d)
    (q : Presentation d i.keys) (a : Policy d i.keys)
    (ok : i.Readers → Prop) (permitted : i.Forgeries → Prop)
    (b : ∀ n, Honest (d n))
    (poly : Polynomial fun n => (d n).f.count+1)
    (pub : ∀ n, (i.service n).publicVectors)
    (project : projects q a h)
    (close : i.closes v (fill (i.cases v) h v) a ok permitted)
    (proofs : a.localKnowledge) (binding : a.secure)
    (sample : Small (charge h)) (state : Small (adjustment (i.cases v)))
    (signer : i.unforgeable permitted) (sim : Small fun n => avg (b n).rates) :
    (∀ n, (d n).s.Reliable 0) ∧ q.knowledge ∧ Statistical b ∧ i.attained ok permitted :=
  presentationAndIssuance i v (fill (i.cases v) h v) q a ok permitted b poly pub
    (closure q a h project sample) close proofs binding
    (sample_bound (i.cases v) h v (fun _ => rfl) sample) state signer sim

end
end CredProofs.Theory.Growing
