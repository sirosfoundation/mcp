import CredProofs.Security.Concrete.IssuePrefix

/-! App. D.C. Public provers submit both the packet and their own answer words. Each supplied word must agree with the actual final table at that role. -/
namespace CredProofs.Security.Concrete.AnswerPacket
open OracleComp ENNReal Schemes Primitives

open Model Concrete.ReplayKit Schemes.Honest
noncomputable section
variable {A I R S T N P E K C : Type} {q m : Nat}

variable (f : Ready A I R N P E m)

abbrev Packet (P : Type) (m : Nat) := P × (Fin m → Word)

def port : Slots.Protocol A I R N (Packet P m) E m where
  issued := f.port.issued
  key p := f.port.key p.1
  session p := f.port.session p.1
  mandatory k n p := f.port.mandatory k n p.1
  check k p i w := p.2 i = w ∧ f.port.check k p.1 i w
  explains k r p := f.port.explains k r p.1
  extract p ps := f.port.extract p.1 (fun i => (ps i).1)

theorem retained (k : I) (p : Packet P m) (i : Fin m) (t : Packet P m)
    (pair : Slots.beside (port f) k p i t) : Slots.beside f.port k p.1 i t.1 := by
  obtain ⟨eq,a,b,ha,hb,ne⟩ := pair
  exact ⟨eq,a,b,ha.2,hb.2,ne⟩

def declared : Ready A I R N (Packet P m) E m where
  port := port f
  owner := f.owner
  index := f.index
  aligned p := f.aligned p.1
  issuer k log p := f.issuer k log p.1
  localTest k log p := f.localTest k log p.1
  result k n p ok ps h log := f.result k n p.1 ok (fun i => (ps i).1)
    (fun i => retained f k p i _ (h i)) log

end

end CredProofs.Security.Concrete.AnswerPacket
