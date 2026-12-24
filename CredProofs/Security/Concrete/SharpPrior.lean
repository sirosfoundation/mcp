import CredProofs.Security.Concrete.PriorCharge
import CredProofs.Security.Concrete.SharpFresh
import CredProofs.Security.Concrete.SharpCheck

/-! §VII.C. All four tags determine one common commitment. Price the cache before the new opening draw, including all public reads and prior denials. -/
namespace CredProofs.Security.Concrete.SharpPrior
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.SharpFrame
variable (s : Config G N D)
open Concrete.SharpTrace Concrete.SharpTape Concrete.SharpSample
variable [DecidableEq G] (k : Frˣ) (m : Vector6) (secret : Fr) (sig : G × Fr)
  (n : N) (t : Cache G N D)

open Lemmas.Probability.Distance Concrete.PriorCharge

def coin (v : SharpReply.Tape) : Fr := v.2.2.1 0

def exchange (p : SharpReply.Tape × Fr) : SharpReply.Tape × Fr :=
  let (⟨ij,z,ρ,u,r,l⟩,x) := p
  ((ij,z,Function.update ρ 0 x,u,r,l),ρ 0)

theorem exchange_twice : Function.Involutive exchange := by
  rintro ⟨⟨ij,z,ρ,u,r,l⟩,x⟩
  simp [exchange]

theorem uniform_coin : coin <$> draw SharpReply.Tape =ᵈ draw Fr :=
  Uniform.swap coin exchange exchange_twice.injective (fun _ => rfl)

def pin : Query G N D → G
  | .holder f _ _ | .validity f _ _ => f.commitments 0
  | .date d => d.2.2.2.2.2.1
  | .pm y => y.2.2.2.1 1

omit [DecidableEq G] in
theorem pinned (p : Packet G N D) (i : Fin 4) :
    pin (address s p i) = p.header.commitments 0 := by
  fin_cases i <;> rfl

def queries (v : SharpReply.Tape) :=
  address s (SharpReply.play s (k.val • s.U) m secret sig n v 0)

omit [DecidableEq G] in
theorem allowance (nz : s.h ≠ 0) (ht : Oracle.consistent t) :
    probability (draw SharpReply.Tape) (touched t (queries s k m secret sig n)) ≤
      (size t : Cost)/scalarOrder := by
  apply price _ t _ coin pin (m 1 • s.g) s.h nz ht uniform_coin
  intro v i
  exact pinned s _ i

theorem service (nz : s.h ≠ 0) (ht : Oracle.consistent t) (h : Ready s k m secret sig) :
    distance (live s k (secret • s.H,m) secret sig n t)
      (notice s (k.val • s.U) (m 0) (Pseudonym.nym s.z s.scope m) n t) ≤
      (size t : Cost)/scalarOrder := by
  have law : live s k (secret • s.H,m) secret sig n t =
      (draw SharpReply.Tape >>= SharpFresh.real s k m secret sig n t) := by
    rw [live,SharpDisplay.display,bind_assoc]
    rfl
  rw [law,distance_congr EvalDistEq.rfl (comparison s k m secret sig n t h).symm]
  refine (Security.Privacy.Source.clip _ _ _ _ ?_).trans (allowance s k m secret sig n t nz ht)
  intro v _ off
  apply SharpFresh.clear_trial _ _ _ _ _ _ _ _ h
  intro i
  exact Option.not_isSome_iff_eq_none.mp (fun yes => off ⟨i,yes⟩)
end

end CredProofs.Security.Concrete.SharpPrior
