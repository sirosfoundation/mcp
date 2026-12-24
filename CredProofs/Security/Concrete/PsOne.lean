import CredProofs.Security.Concrete.PsRisk

/-! App. E.B. Joint issuer and nonce experiment, with one fresh nonzero signing draw and the public output of both checks. -/
namespace CredProofs.Security.Concrete.PsOne
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Concrete.NativeRead Schemes.Honest
noncomputable section
variable {G H T N D : Type} [AddCommGroup G] [Module Fr G]
  [AddCommGroup H] [Module Fr H] [AddCommGroup T] [Module Fr T]
open Concrete.Triad Concrete.ThreeMarked Concrete.PsPort Concrete.PsReply
open Concrete.Kept Concrete.HeldView Model
open Lemmas.Probability.Rate Lemmas.Probability.Events
variable (s : Config G H T N D) (pm : Bool)
open Concrete.TransferTable
open Concrete.PsBoard
variable (g : PsBoard.Public G H) (n : N) (t : Board G H T N D) (x : Witness G)
local notation "reg" => PsPort.inputs s
local notation "orc" => oracle (Key H) N D G (First T G)

abbrev Draw (N : Type) := PSKeys × Frˣ × N

def sample (p : Law PSKeys) (q : Law N) : Law (Draw N) := do
  let k ← p
  let d ← draw Frˣ
  let j ← q
  pure (k,d,j)

variable (m : Vector6)
def signed (a : Draw N) : Witness G :=
  let v := a.2.1.val • s.signBase
  (m,v,exponent a.1 m • v)

def disclosed (a : Draw N) := publish s pm (key s a.1) m

theorem admissible (a : Draw N) (gen : s.signBase ≠ 0) (ok : Owners.usable s.scope s.base s.z m) :
    eligible s pm (disclosed s pm m a) (signed s m a) := by
  refine ⟨a.1,rfl,ok,issued s a.1 m _ gen ?_⟩
  change some (signed s m a).2 ∈ support (some <$>
    PS.issue (draw Frˣ) s.signBase (IssuerKeys.plain a.1) m)
  rw [support_map]
  refine ⟨(signed s m a).2,?_,rfl⟩
  simp only [PS.issue,mem_support_bind_iff,mem_support_pure_iff]
  exact ⟨a.2.1,full _,rfl⟩

def showOne (a : Draw N) :=
  let datum := disclosed s pm m a
  (fun r => (datum,a.2.2,r)) <$> PsWallet.actual s pm datum a.2.2 t (signed s m a)

def observe (p : Law PSKeys) (q : Law N) :=
  sample p q >>= showOne s pm t m

def limit (p : Law PSKeys) (q : Law N) (h : Nat) : Prop :=
  ∀ a, possible (sample p q) a →
    (PsCharge.prior s pm (disclosed s pm m a) a.2.2 t).card ≤ h

theorem envelope (p : Law PSKeys) (q : Law N) (h : Nat)
    (bound : limit s pm t m p q h) (a : Draw N) (ha : possible (sample p q) a) :
    ((PsCharge.prior s pm (disclosed s pm m a) a.2.2 t).card : Cost) / scalarOrder ≤
    (h : Cost)/scalarOrder :=
  ENNReal.div_le_div_right (Nat.cast_le.mpr (bound a ha)) _
end

end CredProofs.Security.Concrete.PsOne
