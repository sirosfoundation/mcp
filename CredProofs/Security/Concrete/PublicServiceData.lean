import CredProofs.Security.Concrete.PublicSlots
import CredProofs.Security.Concrete.PublicService

/-! §VII.B. Actual private requests range over ready holder records. Direct and auxiliary signing retain the separate issuer policy. A public simulator sees the disclosure, pseudonym and issuer image. -/
namespace CredProofs.Security.Concrete.PublicServiceData
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G K N D B F Sig X : Type} [AddCommGroup G] [Module Fr G]
open Concrete.Triad Concrete.NativeRead Concrete.Wiring Model
variable (s : Inputs K N D G B F Sig X)
open Concrete.PublicScore

open Concrete.PublicSlots
variable {Key Aux Out S T : Type}

abbrev Notice (K N D G B : Type) := Option (Packet K N D G B × Words) × Option Bool
abbrev Bare (G B : Type) := Fr × (Fin 2 → G) × B × Proof G
def strip (p : Packet K N D G B) : Bare G B :=
  (p.header.disclosed,p.header.commitments,p.body,p.family)
abbrev Prior (K N D G F S : Type) := Phase (Query K N D G F) Word K S Vector6
abbrev Reported (Key Out : Type) := Receipt Key Vector6 Out
abbrev Outcome (K N D G B F : Type) := Notice K N D G B × Cache K N D G F

structure Data (_inputs : Inputs K N D G B F Sig X) (Key Aux Out : Type) where
  reg : Provider Key K Vector6 Out Sig Aux
  admitRow : K → Vector6 → Bool
  toOut : PublicScore.Report Sig X → Out
  real : K → Vector6 → Sig → N → Cache K N D G F → Law (Outcome K N D G B F)
  simulation : K → Aux → Fr → G → N → Cache K N D G F → Law (Outcome K N D G B F)
  count : K → N → Cache K N D G F → Nat

abbrev Eligible := {m : Vector6 // Owners.usable s.scope s.base s.z m}

def base (slots : Nat) : Service (oracle K N D G F) where
  slots := slots
  Input := Eligible s
  Request := Vector6
  Secret := Unit
  Credential := Sig
  Nonce := N
  Notice := Notice K N D G B
  enroll m := pure (m.val,())
  admitted _ := false
  issue _ := pure none
  display _ _ _ _ u := pure ((none,none),u)

/-- This field is unused for either public profile. There is no multiple-holder action. -/
def port (slots : Nat) : Multiple.Port (base s slots) (N × Packet K N D G B) where
  holders := 0
  Point := Unit
  fresh := pure ()
  point := id
  bindRow _ m := m.val
  address z _ := address s z.2 0

def stop (Q R : Type) (x : S) : (n : Nat) → Client Q R S n
  | 0 => x
  | _+1 => .inl x

structure Controller (S T : Type) (q : Nat) where
  slots : Nat
  depth : Nat
  plan : K → (base s slots).Strategy S depth
  halt : S
  client : Slots.Client (Query K N D G F) K S T N (Packet K N D G B) q

end

end CredProofs.Security.Concrete.PublicServiceData
