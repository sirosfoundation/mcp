import CredProofs.Theory.Growing.Rates
import CredProofs.Theory.Composition.Corollaries

/-! Equations for projection and knowledge, with one public random role.
Wallet approximation is charged before the component union bound. -/
namespace CredProofs.Theory.Growing
open Model Model.Installation Primitives OracleComp ENNReal
open CredProofs.Theory.Composition
noncomputable section

structure Profile where
  c : Commitment
  I : Type
  L : Nat
  N : Nat
  f : Family c L N
  a : Authentication c.Message I L
  s : Installation f a

namespace Profile
variable (d : Profile)
abbrev Index := Fin (d.f.count+1)
abbrev blocks := d.f.blocks d.s.members

/-- Slot zero is the core. A repeated member has its own occurrence. -/
def role (k : d.I → d.a.Key) : d.Index → Challenge :=
  Fin.cons (α := fun _ => Challenge) (d.s.coreTrial k) d.blocks.part

def tape (T : Type) : d.Index → Type :=
  Fin.cons (α := fun _ => Type) (d.s.CoreTape T)
    (fun i => (d.blocks.project i).Other × d.s.FamilyTape T)

end Profile

structure Point (d : Profile) where
  key : d.I → d.a.Key
  T : Type
  real : Law T
  approx : Law T
  writer : d.s.Writer T

namespace Point
variable {d : Profile} (x : Point d)

abbrev Game := d.role x.key
abbrev Tape := d.tape x.T

def law : (i : d.Index) → Law (x.Tape i) :=
  Fin.cons (α := fun i => Law (x.Tape i)) (d.s.coreTape x.approx)
    (fun i => (d.blocks.project i).tape (d.s.familyTape x.approx))

def projected : (i : d.Index) → (x.Game i).Writer (x.Tape i) :=
  Fin.cons (α := fun i => (x.Game i).Writer (x.Tape i))
    (d.s.submitCore x.key x.writer) (fun i =>
      (d.blocks.project i).writer (d.s.projectFamily x.writer))

abbrev Readers := (i : d.Index) → (x.Game i).Reader (x.Tape i)
abbrev Seeds := (i : d.Index) → Seed (x.Tape i)
abbrev BitReaders (h : x.Seeds) := (i : d.Index) → (x.Game i).Reader (Bits (h i).length)

def readers (e : x.Readers) : d.s.Readers x.T :=
  ⟨e 0,d.blocks.joint fun i => e i.succ⟩

def client (e : x.Readers) := d.s.bindingClient x.approx x.writer (x.readers e)

def extraction (e : x.Readers) := d.s.joint x.key (x.readers e)

def payment (h : x.Seeds) (i : d.Index) := distance (x.law i) (h i).law

def losses (h : x.Seeds) (r : x.BitReaders h) (i : d.Index) :=
  (x.Game i).miss (uniform (Bits (h i).length))
    (onBits (x.Game i) (x.projected i) (h i)) (r i)

def factors (h : x.Seeds) (r : x.BitReaders h) (e : x.Readers) :=
  ∀ i, Factors (x.Game i) (h i) (r i) (e i)

def risk (e : x.Readers) :=
  (d.s.openedTrial x.key).miss x.real x.writer (x.extraction e)

theorem split (e : x.Readers) :
    x.risk e ≤ (∑ i, (x.Game i).miss (x.law i) (x.projected i) (e i)) +
      d.c.advantage (x.client e) + distance x.real x.approx := by
  apply (replace_tape _ _ x.approx _ _).trans
  refine add_le_add ?_ le_rfl
  apply (Knowledge.joint_miss_le_core_miss_add_family_miss_add_conflict
    d.s x.key x.approx x.writer (x.readers e)).trans
  rw [Fin.sum_univ_succ]
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  exact Members.joint_bound d.blocks (Members.member_blocks_wired d.f d.s.members)
    (d.s.familyTape x.approx) (d.s.projectFamily x.writer) (fun i => e i.succ)

theorem finite (h : x.Seeds) (r : x.BitReaders h) (e : x.Readers)
    (ok : x.factors h r e) :
    x.risk e ≤ ((d.f.count+1 : Nat) : Cost) * (avg (x.losses h r) + avg (x.payment h)) +
      d.c.advantage (x.client e) + distance x.real x.approx := by
  refine (x.split e).trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  rw [mul_add,avg,avg,ENNReal.mul_div_cancel (by simp) (by simp),
    ENNReal.mul_div_cancel (by simp) (by simp),← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ =>
    read_bits _ (x.law i) (x.projected i) (h i) (r i) (e i) (ok i)

end Point
end
end CredProofs.Theory.Growing
