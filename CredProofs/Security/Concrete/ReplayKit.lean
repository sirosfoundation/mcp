import CredProofs.Security.Concrete.TagLayout
import CredProofs.Security.Concrete.Collected
import CredProofs.Security.Concrete.ReplayOrder

/-! App. D.C–D. Produce the replay premises directly from the tagged roles and their actual reader on one original packet. -/
namespace CredProofs.Security.Concrete.ReplayKit
open OracleComp ENNReal Schemes Primitives

open Model Schemes.Honest Concrete.Scalars Concrete.Slots
noncomputable section
variable {A I R S T N P E : Type} {q m : Nat}

structure Ready (A I R N P E : Type) (m : Nat) where
  port : Slots.Protocol A I R N P E m
  owner : A → N
  index : A → Fin m
  aligned : ∀ p i, owner (port.key p i) = port.session p ∧ index (port.key p i) = i
  issuer : I → List R → P → E → Prop
  localTest : I → List R → P → E → Prop
  result : ∀ k n p, port.mandatory k n p → ∀ ps,
    (∀ i, beside port k p i (ps i)) → ∀ log,
    (∃ r ∈ log, port.explains k r p (port.extract p ps)) ∨
    issuer k log p (port.extract p ps) ∨ localTest k log p (port.extract p ps)

def oracle (A : Type) : Oracle A Word := ⟨Classical.typeDecidableEq _,word⟩

variable (f : Ready A I R N P E m) (d : Slots.Client A I S T N P q)
  (pre : Law (Phase A Word I S R)) [Fintype N] [Nonempty N]

def prior (limit : Nat) : Prop := ∀ z, possible pre z →
  Replay.cover limit (fun a => (z.table a).isSome) ∧ ∀ l ∈ z.entitled, f.port.issued z.issuer l

def issued := Slots.game f.port d pre (draw N) (oracle A)
def read : (issued f d pre).Reader :=
  Slots.reader f.port d pre (draw N) (oracle A) f.issuer f.localTest

theorem resolves (sh : Word → Law (List Word)) :
    (issued f d pre).resolves (read f d pre) sh :=
  Sibling.resolve _ _ _ _ _ _ _ f.result sh

theorem layout (u count : Nat) (pos : 1 ≤ count) (base : prior f pre u) :
    @Replay.layout _ _ _ (issued f d pre) inferInstance (inferInstanceAs (Fintype N))
      ⟨u,count,1,WideWords.ell⟩ :=
  TagLayout.layout _ _ _ _ _ u count pos (atoms N) rfl base f.owner f.index f.aligned

end

end CredProofs.Security.Concrete.ReplayKit
