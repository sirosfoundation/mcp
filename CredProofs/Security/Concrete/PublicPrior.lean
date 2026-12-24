import CredProofs.Security.Concrete.ThreeMarked
import CredProofs.Security.Concrete.PriorCharge

/-! §VII. All three native addresses determine one opening coordinate, even after digest recomputation. -/
namespace CredProofs.Security.Concrete.PublicPrior
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G K N D B F Sig X : Type} [AddCommGroup G] [Module Fr G]
open Concrete.Triad Concrete.NativeRead Concrete.Wiring Model
variable (s : Inputs K N D G B F Sig X)
open Concrete.PublicServiceData Concrete.ThreeReads
variable (pk : K) (n : N) (t : Cache K N D G F)
local notation "o" => oracle K N D G F
open Concrete.ThreeNotice Concrete.ThreeFresh
open Concrete.ThreeMarked Concrete.PriorCharge Lemmas.Probability.Distance

def pin : Query K N D G F → G
  | .credential f _ => f.commitments 0
  | .date d => d.2.2.2.2.2.1
  | .pm y => y.2.2.2.1 1

theorem pinned (p : Packet K N D G B) (i : Fin 3) :
    pin (address s p i) = p.header.commitments 0 := by
  fin_cases i <;> rfl

/-- Duplicate the first address in the indexing of the union. This performs no read. -/
def cover (i : Fin 4) : Fin 3 := Fin.cases 0 id i
theorem covers (i : Fin 3) : cover i.succ = i := rfl

open scoped Classical in
def relevant (q : Query K N D G F) := if visible q = (pk,n) then t q else none

omit [AddCommGroup G] [Module Fr G] in
theorem sub (b : Nat) (hc : Replay.cover b (fun a => (t a).isSome)) :
    size (relevant pk n t) ≤ b := by
  obtain ⟨xs,hx,subset⟩ := hc
  apply bounded
  refine ⟨xs,hx,?_⟩
  intro i hi
  unfold relevant at hi
  split at hi
  · exact subset i hi
  · contradiction

variable {T : Type} (src : Law T)
    (play : T → Plan K N D G B) (build : Words → T → Ticket K N D G B)

def target (z : T) (i : Fin 4) := queries s (play z) (cover i)

theorem bound (ht : Oracle.consistent t)
    (hv : ∀ z, Valid s pk n (play z))
    (same : ∀ w, (fun z => ticket (play z) w) <$> src =ᵈ build w <$> src)
    (old : Cache K N D G F) (finite : Oracle.consistent old)
    (contact : ∀ z i, old (target s play z i) = t (target s play z i))
    (coin : T → Fr) (fixed : G) (hh : s.h ≠ 0)
    (unif : coin <$> src =ᵈ draw Fr)
    (coord : ∀ z, ((play z).play 0).header.commitments 0 = fixed + coin z • s.h) :
    distance (src >>= fun z => real s pk n t (play z)) (simulate s t src build) ≤
      (size old : Cost)/scalarOrder := by
  have pay := price src old (target s play) coin pin fixed s.h hh finite unif
    (fun z i => (pinned s _ (cover i)).trans (coord z))
  rw [distance_congr EvalDistEq.rfl (simulated s t src play build same).symm]
  refine (Security.Privacy.Source.clip _ _ _ _ ?_).trans pay
  intro z _ miss
  refine matches_trial s pk n t (play z) ht (hv z) ?_
  intro i
  have no := Option.not_isSome_iff_eq_none.mp (fun yes => miss ⟨i.succ,yes⟩)
  rw [contact] at no
  exact no

end

end CredProofs.Security.Concrete.PublicPrior
