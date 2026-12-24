import CredProofs.Theory.Growing.Point

/-! A class of program families fixed before sampling the public role.
Closure and statistical security are independent hypotheses. -/
namespace CredProofs.Theory.Growing
open Model Primitives
noncomputable section

abbrev Series := Nat → Profile
abbrev Keys (d : Series) := ∀ n, (d n).I → (d n).a.Key

/-- Only a single component and its literal uniform tape occur in this game. -/
structure Program (d : Series) (k : Keys d) where
  width : (n : Nat) → (d n).Index → Nat
  writer : ∀ n i, ((d n).role (k n) i).Writer (Bits (width n i))

namespace Program
variable {d : Series} {k : Keys d} (p : Program d k)

abbrev Readers := ∀ n i, ((d n).role (k n) i).Reader (Bits (p.width n i))

def error (r : p.Readers) (n : Nat) (i : (d n).Index) :=
  ((d n).role (k n) i).miss (uniform (Bits (p.width n i))) (p.writer n i) (r n i)

def sampled (r : p.Readers) (n : Nat) :=
  mean (uniform (d n).Index) (p.error r n)

end Program

structure Policy (d : Series) (k : Keys d) where
  writers : Program d k → Prop
  readers : ∀ p : Program d k, p.Readers → Prop
  binding : (∀ n, (d n).c.Client) → Prop

variable {d : Series} {k : Keys d}

/-- A single eligible family of bit readers covers all parameters and roles. -/
def Policy.localKnowledge (a : Policy d k) :=
  ∀ p, a.writers p → ∃ r, a.readers p r ∧ Small (p.sampled r)

def Policy.secure (a : Policy d k) :=
  ∀ b, a.binding b → Small fun n => (d n).c.advantage (b n)

abbrev Points (d : Series) := ∀ n, Point (d n)
abbrev Codes (x : Points d) := ∀ n, (x n).Seeds
abbrev Readers (x : Points d) := ∀ n, (x n).Readers

def projected (x : Points d) (h : Codes x) : Program d (fun n => (x n).key) where
  width n i := (h n i).length
  writer n i := onBits _ ((x n).projected i) (h n i)

def eligible (x : Points d) (h : Codes x) (a : Policy d (fun n => (x n).key))
    (ok : Readers x → Prop) : Prop :=
  a.writers (projected x h) ∧
  ∀ r, a.readers (projected x h) r →
    ∃ e, (∀ n, (x n).factors (h n) (r n) (e n)) ∧ ok e ∧
      a.binding (fun n => (x n).client (e n))

def sampling (x : Points d) (h : Codes x) (n : Nat) :=
  avg ((x n).payment (h n))

def adjustment (x : Points d) (n : Nat) :=
  distance (x n).real (x n).approx

theorem recover (x : Points d) (h : Codes x) (a : Policy d (fun n => (x n).key))
    (ok : Readers x → Prop) (poly : Polynomial fun n => (d n).f.count+1)
    (close : eligible x h a ok) (localGame : a.localKnowledge) (binding : a.secure)
    (sample : Small (sampling x h)) (state : Small (adjustment x)) :
    ∃ e, ok e ∧ Small fun n => (x n).risk (e n) := by
  obtain ⟨r, hr, success⟩ := localGame (projected x h) close.1
  obtain ⟨e, he, adm, bind⟩ := close.2 r hr
  have loss : Small (fun n => avg ((x n).losses (h n) (r n))) := by
    refine success.mono fun n => ?_
    exact (index_mean ((x n).losses (h n) (r n))).symm.le
  refine ⟨e,adm,?_⟩
  apply ((((loss.add sample).polynomial poly).add (binding _ bind)).add state).mono
  exact fun n => (x n).finite (h n) (r n) (e n) (he n)

end
end CredProofs.Theory.Growing
