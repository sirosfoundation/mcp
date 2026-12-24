import CredProofs.Security.Concrete.SharpPrior

/-! App. E.C. Record the actual table before collection and the table after verification. Repeated reads preserve both snapshots, including on refusal. -/
namespace CredProofs.Security.Concrete.SharpSnapshots
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.SharpFrame
variable (s : Config G N D)
open Concrete.SharpTrace Concrete.SharpSample
open Lemmas.Probability.Distance Concrete.PriorCharge
variable [DecidableEq G]
variable (k : Frˣ) (m : Vector6) (secret : Fr) (sig : G × Fr) (n : N)
  (t : Cache G N D)
local notation "pk₀" => k.val • s.U
local notation "nym₀" => Pseudonym.nym s.z s.scope m

def copy (z : View G N D) := (z.1,z.2,z.2)

def capture := do
  let z ← SharpDisplay.display s pk₀ (secret • s.H,m) secret sig n t
  let r ← finish s k.val n z
  return (r.1,z.2,r.2)

theorem snapshots (h : Ready s k m secret sig) :
    capture s k m secret sig n t = copy <$> live s k (secret • s.H,m) secret sig n t := by
  rw [capture,live,map_bind]
  apply OracleComp.bind_congr_of_forall_mem_support
  rintro ⟨_|p,u⟩ seen
  · simp [finish,copy]
  obtain ⟨_,w,yes,hit⟩ :=
    SharpDisplay.release s k m secret sig n t u p h.ok h.base h.diff h.nz h.signed seen
  simp only [reads s k.val n p u w yes hit,pure_bind,map_pure]
  rfl

theorem service (hh : s.h ≠ 0) (ht : Oracle.consistent t) (h : Ready s k m secret sig) :
    distance (capture s k m secret sig n t)
      (copy <$> notice s pk₀ (m 0) nym₀ n t) ≤ (size t : Cost)/scalarOrder := by
  rw [snapshots s k m secret sig n t h]
  exact (distance_map copy _ _).trans (SharpPrior.service s k m secret sig n t hh ht h)

theorem fresh (h : Ready s k m secret sig) :
    capture s k m secret sig n (fun _ => none) =ᵈ
      copy <$> notice s pk₀ (m 0) nym₀ n (fun _ => none) := by
  let empty : Cache G N D := fun _ => none
  have law : live s k (secret • s.H,m) secret sig n empty =
      (draw SharpReply.Tape >>= SharpFresh.real s k m secret sig n empty) := by
    rw [live,SharpDisplay.display,bind_assoc]
    rfl
  have E : live s k (secret • s.H,m) secret sig n empty =ᵈ
      notice s pk₀ (m 0) nym₀ n empty := by
    rw [law]
    refine EvalDistEq.trans ?_ (comparison s k m secret sig n empty h)
    exact EvalDistEq.bind_right _ fun v => SharpFresh.clear_trial s k m secret sig n
      empty v h (fun _ => rfl)
  rw [snapshots s k m secret sig n _ h]
  exact E.map copy
end

end CredProofs.Security.Concrete.SharpSnapshots
