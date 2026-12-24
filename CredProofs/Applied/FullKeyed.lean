import CredProofs.Security.Concrete.FullRate
import CredProofs.Security.Concrete.FullScore
import CredProofs.Applied.Held

/-! App. E.C. Compare both unfiltered records on common prior tables. The public simulation instead uses fresh addresses and the always-true decision on released packets. -/
namespace CredProofs.Applied.FullKeyed
open OracleComp ENNReal Schemes Primitives

open Security Security.Concrete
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

open Concrete.SharpSample (Ready)
variable [DecidableEq G]
local notation "real" => observation s k m secret sig n t u

def simulator (issuer : G) (d : Fr) (y : G) (n : N) (t : Cache G N D) (u : Last G N D) :=
  FullReport.report y (pack s) (fun _ => true) <$>
    FullReport.display u (FullFirst.simulator s issuer d y n t)
      (fun f => FullLast.simulator s u f.1 y)

theorem two (w : Vector6) (other : Fr) (tag : G × Fr)
    (ok : Ready s k m secret sig) (ok' : Ready s k w other tag)
    (d : m 0 = w 0) (ny : nym₀ = Pseudonym.nym s.z s.scope w) :
    real =ᵈ observation s k w other tag n t u := by
  refine ((common s k m secret sig n t u).map _).trans (EvalDistEq.trans ?_
    ((common s k w other tag n t u).map _).symm)
  rw [ny]
  exact Applied.Held.fuller u _ _ _ _ _ _ _ (FirstLaw.two s k m secret sig n t w other tag
    ok ok' d ny) (fun _ _ _ => EvalDistEq.rfl)

theorem public_exact (ok : Ready s k m secret sig)
    (clear : FirstLaw.Clear s k m secret sig n t) (free : LastLaw.Clear u nym₀) :
    real =ᵈ simulator s pk₀ (m 0) nym₀ n t u := by
  have eq : real = FullReport.report nym₀ (pack s) (fun _ => true) <$> show₄ := by
    rw [observation,map_eq_bind_pure_comp,map_eq_bind_pure_comp]
    apply OracleComp.bind_congr_of_forall_mem_support
    exact fun z hz => congrArg pure (FullScore.honest s k m secret sig n t u ok z hz)
  rw [eq]
  let K := fun f : Front3 G N D => FullLast.simulator s u f.1 nym₀
  refine ((FullJoin.append s k m secret sig n t u K
    (fun f a good => LastLaw.fresh s u f.1 nym₀ a good free)).map _).trans ?_
  exact Applied.Held.fuller u _ _ _ _ _ _ _ (FirstLaw.fresh s k m secret sig n t ok clear)
    (fun _ _ _ => EvalDistEq.rfl)

theorem acceptance (v : Frˣ) (ok : Ready s k m v.val sig) (hn : s.H ≠ 0) (hh : s.h ≠ 0) :
    probability (observation s k m v.val sig n t u) (fun z => z.2.2.2 = some true) =
      (1 - (scalarOrder : Cost)⁻¹)^4 := by
  rw [observation,probability,prEvent_map]
  refine Eq.trans ?_ (FullRate.release s k m sig n t u v hn hh ok.ok.2.2.1 ok.cyc)
  apply Lemmas.Probability.Rate.pointwise
  intro z hz
  rw [FullScore.honest s k m v.val sig n t u ok z hz]
  rcases z with ⟨f,⟨_|p,t'⟩,⟨_|r,u'⟩⟩ <;> simp [FullReport.report,FullRate.released]
end

end CredProofs.Applied.FullKeyed
