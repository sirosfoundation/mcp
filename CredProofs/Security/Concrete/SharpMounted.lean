import CredProofs.Security.Concrete.SharpGame
import CredProofs.Security.Concrete.SharpWrites
import CredProofs.Security.Concrete.FiniteVisits

/-! §VII.C. The simulator receives a public request. It uses only position zero and the public pseudonym, with the public issuer point, nonce and previous table. -/
namespace CredProofs.Security.Concrete.SharpMounted
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.SharpFrame
variable (s : Config G N D)
open Model Concrete.SharpGame Concrete.SharpAudit Concrete.HolderService
variable [DecidableEq G] [Fintype N] [Nonempty N] {S T : Type}
  (p : Profile) (b : Counts) (c : Controller s S T b.post)

def sampler : Public G N D :=
  fun issuer q n t => SharpSample.notice s issuer (q.2 0) (Pseudonym.nym s.z s.scope q.2) n t

omit [DecidableEq G] [Fintype N] [Nonempty N] in
theorem same_input (issuer : G) (q r : Row G) (n : N) (t : Cache G N D)
    (open0 : q.2 0 = r.2 0)
    (name : Pseudonym.nym s.z s.scope q.2 = Pseudonym.nym s.z s.scope r.2) :
    sampler s issuer q n t = sampler s issuer r n t := by
  rw [sampler,sampler,open0,name]

local notation "inst" => installation s p b c (sampler s)

theorem enrolled (q : Row G) (h : Fr) (member : (inst).enrolled p q h) : q.1 = h • s.H := by
  unfold Installation.enrolled at member
  split at member
  · obtain ⟨_,m,e⟩ := member
    change q = (h • s.H,m) at e
    rw [e]
  · obtain ⟨m,e⟩ := member
    change possible (Keyed.enroll (draw Frˣ) s.H m) (q,h) at e
    simp only [possible,Keyed.enroll,mem_support_bind_iff,mem_support_pure_iff] at e
    obtain ⟨v,_,eq⟩ := e
    cases eq
    rfl

theorem visits (k : Frˣ) (q : Row G) (n : N) (t : Cache G N D)
    (seen : (inst).live p b k q n t) : Oracle.consistent t := by
  refine FiniteVisits.reached inst p b k q n t ?_ seen
  intro r h u m cache ht z hz
  exact SharpWrites.finite s k h u m cache r ht hz

variable (hu : s.U ≠ 0) (diff : s.U ≠ s.H)
    (gen : ∀ y : G, ∃ d : Fr, d • s.U = y) (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y)
include hu diff gen cyc

omit [Fintype N] [Nonempty N] in
theorem ready (k : Frˣ) (m : Vector6) (h : Fr) (sig : G × Fr)
    (ok : allowed s.B s.Y s.z s.scope s.base (h • s.H,m) = true)
    (paid : possible (if allowed s.B s.Y s.z s.scope s.base (h • s.H,m) then
      Keyed.issue (draw Fr) s.B s.Y k.val (h • s.H) m else pure none) (some sig)) :
    SharpSample.Ready s k m h sig := by
  rw [ite_eq_left ok] at paid
  obtain ⟨_,nz,valid⟩ := (allowed_iff _ _ _ _ _ _).mp ok
  exact ⟨valid,hu,diff,nz,paid,gen,cyc⟩
theorem shows (profile : p = .keyed ∨ p = .multiple) (hb : s.h ≠ 0) :
    (inst).shows p b scalarOrder := by
  have count : p.growth = 4 := by rcases profile with rfl|rfl <;> rfl
  have coin : p.lazyRate scalarOrder = 1 / scalarOrder := by
    rcases profile with rfl|rfl <;> rfl
  intro k _
  refine ⟨?_,?_,?_⟩
  · intro q h member ok sig paid n t seen z release
    have old := visits s p b c k q n t seen
    have eq := enrolled s p b c q h member
    change Row G at q
    rcases q with ⟨pk,m⟩
    change pk = (show Fr from h) • s.H at eq
    subst pk
    have hr := ready s hu diff gen cyc k m h sig ok paid
    rw [count]
    exact SharpWrites.growth s k m h sig n t hr old release
  · intro q n t _ i cap
    exact PriorCharge.bounded t i cap
  · intro _ _ _
    constructor
    · rw [coin]
      exact ReadyService.keyed (oracle G N D) s.U s.H s.B s.Y s.g s.h s.z
        s.scope s.base k (SharpTrace.live s k) c.slots (sampler s (k.val • s.U))
    · intro q h member ok sig paid n t seen
      have old := visits s p b c k q n t seen
      have eq := enrolled s p b c q h member
      change Row G at q
      rcases q with ⟨pk,m⟩
      change pk = (show Fr from h) • s.H at eq
      subst pk
      have hr := ready s hu diff gen cyc k m h sig ok paid
      exact SharpPrior.service s k m h sig n t hb old hr
end

end CredProofs.Security.Concrete.SharpMounted
