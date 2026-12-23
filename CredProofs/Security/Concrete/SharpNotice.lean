import CredProofs.Security.Concrete.SharpDisplay
import CredProofs.Security.Concrete.MultipleLive
import CredProofs.Security.Concrete.Repeat

/-! App. D.E. The holder checks a released packet on the same table. A refusal keeps its writes and gives no decision. -/
namespace CredProofs.Security.Concrete.SharpNotice
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.SharpFrame
variable (s : Config G N D)
open Model Schemes.Multiple Concrete.HolderService
variable [DecidableEq G] (k : Frˣ)

abbrev Notice (G N D : Type) := Option (Packet G N D) × Option Bool

def showAt (q : G × Vector6) (secret : Fr) (sig : G × Fr) (n : N)
    (u : Cache G N D) : Law (Notice G N D × Cache G N D) := do
  let (p,v) ← SharpDisplay.display s (k.val • s.U) q secret sig n u
  match p with
  | none => pure ((none,none),v)
  | some a =>
    let (b,y) ← verify s k.val n a v
    pure ((some a,some b),y)

def service (slots : Nat) :=
  live (oracle G N D) s.U s.H s.B s.Y s.g s.h s.z s.scope s.base k (showAt s k) slots

def port (slots holders : Nat) :
    Port (service s k slots) (N × Packet G N D) :=
  MultipleLive.port (oracle G N D) s.U s.H s.B s.Y s.g s.h s.z s.scope s.base k
    (showAt s k) (fun z => address s z.2) slots holders

def canCheck (m : Vector6) (secret : Fr) (sig : G × Fr) (n : N)
    (u v : Cache G N D) : Prop :=
  ∃ p, possible (showAt s k (secret • s.H,m) secret sig n u) ((some p,some true),v) ∧
    Four.keeps u v ∧ verify s k.val n p v = pure (true,v)

theorem supported (hu : s.U ≠ 0) (hg : s.g ≠ 0) (distinct : s.U ≠ s.H)
    (m : Vector6) (secret : Fr) (sig : G × Fr)
    (ok : allowed s.B s.Y s.z s.scope s.base (secret • s.H,m) = true)
    (pos : 0 < probability ((service s k 2).issue (secret • s.H,m)) (· = some sig))
    (n : N) (u : Cache G N D) :
    ∃ v, canCheck s k m secret sig n u v := by
  obtain ⟨_,hs,rfl⟩ := (prEvent_pos_iff _ _).mp pos
  change _ ∈ support (if allowed s.B s.Y s.z s.scope s.base (secret • s.H,m) then
    Keyed.issue (draw Fr) s.B s.Y k.val (secret • s.H) m else pure none) at hs
  rw [ite_eq_left ok] at hs
  obtain ⟨nz,num,good⟩ := (allowed_iff _ _ _ _ _ _).mp ok
  obtain ⟨p,v,hp⟩ := SharpDisplay.available s (k.val • s.U) m secret sig n u hg nz good
  obtain ⟨keep,yes⟩ := SharpDisplay.release s k m secret sig n u v p good hu distinct num hs hp
  have check := SharpFrame.again s k.val n p v yes
  refine ⟨v,p,?_,keep,check⟩
  rw [possible,showAt,mem_support_bind_iff]
  exact ⟨(some p,v),hp,by simp [check]⟩

end

end CredProofs.Security.Concrete.SharpNotice
