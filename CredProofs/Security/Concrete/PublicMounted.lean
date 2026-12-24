import CredProofs.Security.Concrete.PublicBridge
import CredProofs.Security.Concrete.FiniteVisits
import CredProofs.Security.Concrete.Footprint

/-! §VII.B. Lift single-request laws to every reached display of the actual service. Only holder inputs require the public range and pseudonym guards. -/
namespace CredProofs.Security.Concrete.PublicMounted
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G K N D B F Sig X : Type} [AddCommGroup G] [Module Fr G]
open Concrete.Triad Concrete.NativeRead Concrete.Wiring Model
variable (s : Inputs K N D G B F Sig X)
open Concrete.PublicScore

open Concrete.PublicSlots
variable {Key Aux Out S T : Type}
open Concrete.PublicServiceData
variable [enum : Fintype N] [Nonempty N] (a : PublicServiceData.Data s Key Aux Out)
  (keys : Law Key) (p : Profile) (b : Counts) (c : Controller s S T b.post)

open Concrete.PublicGame Concrete.WideWords
local notation "inst" => installation s a keys p b c
local notation "pre" => earlier s a keys p b c
local notation "ext" => PublicGame.read s b c (pre)
open Concrete.PublicBridge

structure Local : Prop where
  finite : ∀ k m sig n t, Oracle.consistent t → ∀ v, possible (a.real k m sig n t) v →
    Oracle.consistent v.2
  price : ∀ k m, a.admitRow (a.reg.publish k) m = true →
    Readiness.prices (a.reg.sign k m) a.reg.ready (p.lazyRate scalarOrder)
  cover : ∀ k n t r, Replay.cover r (fun i => (t i).isSome) → a.count k n t ≤ r
  valid : ∀ k m, Owners.usable s.scope s.base s.z m → a.admitRow (a.reg.publish k) m = true →
    ∀ sig, possible (a.reg.sign k m) (some sig) → ∀ n t, Oracle.consistent t →
      (∀ v, possible (a.real (a.reg.publish k) m sig n t) v → Footprint.adds t v.2 3) ∧
      ∀ old aux, possible (a.reg.auxiliary k) (some (old,aux)) →
        distance (a.real (a.reg.publish k) m sig n t)
          (a.simulation (a.reg.publish k) aux (m 0) (Pseudonym.nym s.z s.scope m) n t) ≤
          (a.count (a.reg.publish k) n t : Cost)/scalarOrder

theorem ready (profile : p = .ps ∨ p = .bbs) (m : Vector6) (h : Unit)
    (member : (inst).enrolled p m h) : Owners.usable s.scope s.base s.z m := by
  have one : p ≠ Profile.multiple := by rcases profile with rfl|rfl <;> decide
  unfold Installation.enrolled at member
  rw [ite_eq_right one] at member
  obtain ⟨q,hq⟩ := member
  change possible (pure (q.val,())) (m,h) at hq
  have eq : m = q.val := congrArg Prod.fst (eq_of_mem_support_pure _ hq)
  exact eq.symm ▸ q.property

theorem shows (profile : p = .ps ∨ p = .bbs) (localFacts : Local s a p) :
    (inst).shows p b scalarOrder := by
  have count : p.growth = 3 := by rcases profile with rfl|rfl <;> rfl
  intro k _
  have old := fun m n t => FiniteVisits.reached (inst) p b k m n t
    (fun q _ sig u cache => localFacts.finite (a.reg.publish k) q sig u cache)
  refine ⟨?_,?_,?_⟩
  · intro m h member ok sig paid n t seen
    have hr := ready s a keys p b c profile m h member
    change possible ((inst).issue k m) (some sig) at paid
    erw [Installation.issue,ite_eq_left ok] at paid
    rw [count]
    exact (localFacts.valid k m hr ok sig paid n t (old m n t seen)).1
  · intro m n t _ i cap
    exact localFacts.cover (a.reg.publish k) n t i cap
  · intro init aux given
    constructor
    · intro m ok
      have law : (inst).issue k m = a.reg.sign k m := ite_eq_left ok
      obtain ⟨dist,h1,h2⟩ := localFacts.price k m ok
      refine ⟨dist,?_,?_⟩
      · change sameLaw ((inst).issue k m) _
        rw [law]
        exact h1
      · change distance _ ((inst).issue k m) ≤ _
        rw [law]
        exact h2
    · intro m h member ok sig paid n t seen
      have hr := ready s a keys p b c profile m h member
      change possible ((inst).issue k m) (some sig) at paid
      erw [Installation.issue,ite_eq_left ok] at paid
      exact (localFacts.valid k m hr ok sig paid n t (old m n t seen)).2 init aux given

end

end CredProofs.Security.Concrete.PublicMounted
