import CredProofs.Security.Concrete.FullJoin
import CredProofs.Security.Concrete.FieldDraws
import CredProofs.Security.Concrete.HonestRates

/-! App. E.C. For a held credential the holder blinding, two commitments and the final mask are the four independent admission checks. -/
namespace CredProofs.Security.Concrete.FullRate
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.SharpFrame
variable (s : Config G N D)
open Concrete.FullFrame
variable (k : Frˣ) (m : Vector6) (secret : Fr) (sig : G × Fr) (n : N)
  (t : Cache G N D)
local notation "pk₀" => k.val • s.U
local notation "nym₀" => Pseudonym.nym s.z s.scope m
variable (u : Last G N D)
open Concrete.FullFirst
local notation "run₃" => FullFirst.program s k m secret sig n t
local notation "see₃" => FullFirst.read s k m secret sig n t
local notation "part₃" => response s k m secret sig n

open Concrete.FullJoin
local notation "show₄" => display s k m secret sig n t u

open Lemmas.Probability.Rate Lemmas.Probability.Events

def projected (v : SharpReply.Tape) := (v.2.1,v.2.2.1)
def swap (q : SharpReply.Tape × (Fr × Opening)) :=
  ((q.1.1,q.2.1,q.2.2,q.1.2.2.2),projected q.1)

theorem product :
    projected <$> draw SharpReply.Tape =ᵈ draw (Fr × Opening) := by
  have inv : Function.Involutive swap := fun _ => rfl
  exact Uniform.swap projected swap inv.injective (fun _ => rfl)

theorem prepare (v : Frˣ) :
    SharpReply.gate s m v.val <$> draw SharpReply.Tape =ᵈ
      Schemes.Honest.prepared (draw Fr) s.H s.g s.h v (m ∘ overlap.positions) := by
  let f (z : Fr × Opening) := (v.val + z.1) • s.H ≠ 0 ∧ ∀ j, commits s.toSetup m z.2 j ≠ 0
  have law := (product.trans (FieldDraws.product (draw Fr) _
    EvalDistEq.rfl (FieldDraws.vector Fr 2))).map f
  rw [← comp_map] at law
  simp only [map_bind,map_pure] at law
  exact law

local notation "a₀" => (1 - (scalarOrder : Cost)⁻¹)

theorem share (v : Frˣ) (hn : s.H ≠ 0) (hh : s.h ≠ 0)
    (cyc : ∀ a : G, ∃ d : Fr, d • s.h = a) :
    probability (draw SharpReply.Tape) (SharpReply.gate s m v.val) = a₀^3 := by
  have law := (prepare s m v).prEvent_eq id
  rw [prEvent_map] at law
  exact law.trans (HonestRates.preparation s.H s.g s.h v (m ∘ overlap.positions) hn hh cyc)

theorem last (f : Header3 G N D) (y : G) (a : FullLast.Mask) (nz : s.scope ≠ 0) :
    probability (FullLast.program s u f y a) (fun z => z.1.isSome) = a₀ := by
  refine Eq.trans (decide_at _ _ _ (FullLast.allowed s) ?_) ?_
  · intro b _ z hz
    unfold FullLast.read at hz
    split at hz
    · rename_i h
      simp only [possible,mem_support_bind_iff,Prod.exists,mem_support_pure_iff] at hz
      obtain ⟨w,t',_,rfl⟩ := hz
      exact iff_of_true rfl h
    · rename_i h
      rw [eq_of_mem_support_pure _ hz]
      exact iff_of_false (by simp) h
  · have eq := FieldDraws.mask.prEvent_eq (FullLast.allowed s)
    exact eq.trans (by simpa only [order] using!
      Security.Honest.Mask.mask s.g s.h s.scope s.z (draw Fr) (atoms Fr) nz)

def released (j : Journal G N D) : Prop :=
  j.prefixResult.1.isSome = true ∧ j.pmResult.1.isSome = true

theorem attempt (v : SharpReply.Tape) (nz : s.scope ≠ 0) :
    probability (see₃ v >>= fun p =>
      continueWith u p (FullLast.program s u p.1.1 nym₀ (witness m v))) released =
      fee (SharpReply.gate s m secret v) * a₀ := by
  by_cases early : allowed (part₃ v 0).front
  · rw [fee_true (show SharpReply.gate s m secret v from early),one_mul]
    apply toss
    intro p hp
    dsimp only [FullFirst.read] at hp
    rw [ite_eq_left early] at hp
    simp only [possible,mem_support_bind_iff,Prod.exists,mem_support_pure_iff] at hp
    obtain ⟨w,t',_,rfl⟩ := hp
    simp only [continueWith,Option.isSome_some,ite_true]
    rw [← last s u (part₃ v 0).front.1 nym₀ (witness m v) nz]
    apply decide_at
    intro z _ a ha
    rw [eq_of_mem_support_pure _ ha]
    exact and_iff_right rfl
  · rw [fee_false (show ¬SharpReply.gate s m secret v from early),zero_mul]
    simp only [FullFirst.read,ite_eq_right early,pure_bind,continueWith,Option.isSome_none,
      Bool.false_eq_true,ite_false]
    simp [probability,released]

theorem release (v : Frˣ) (hn : s.H ≠ 0) (hh : s.h ≠ 0) (nz : s.scope ≠ 0)
    (cyc : ∀ a : G, ∃ d : Fr, d • s.h = a) :
    probability (display s k m v.val sig n t u) released = a₀^4 := by
  refine (contingent _ _ _ _ a₀ (fun z _ => attempt s k m v.val sig n t u z nz)).trans ?_
  rw [share s m v hn hh cyc]
  exact (pow_succ _ 3).symm
end

end CredProofs.Security.Concrete.FullRate
