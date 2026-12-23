import Spec.Foundations.Games

/-!
The credential provider authenticates a vector and opens the requested
commitments. It need not decide the predicate. The group, encoding,
signature and domain rules are parameters of the provider.
-/
namespace Spec
open OracleComp OracleSpec ENNReal

structure Commitment (F R U G : Type) where
  setup : ProbComp U
  coins : U → ProbComp R
  apply : U → F → R → G
  dummy : U → ProbComp G

variable {F R U G K A Context S X Y W : Type} {L N : Nat}
abbrev Report (F R : Type) := Option ((F × R) × (F × R))

namespace Commitment
variable (c : Commitment F R U G)
def visible (x : F) := c.setup >>= fun u => Prod.mk u <$> (c.apply u x <$> c.coins u)
def PublicHiding : Prop := ∀ x y, c.visible x =ᵈ c.visible y
def Win (u : U) (out : Report F R) : Prop :=
  ∃ a, out = some a ∧ a.1.1 ≠ a.2.1 ∧ c.apply u a.1.1 a.1.2 = c.apply u a.2.1 a.2.2
noncomputable def binding (permit : (U → ProbComp (Report F R)) → Prop) : Binding where
  Client := U → ProbComp (Report F R)
  allowed := permit
  advantage r := Pr{let z ← (c.setup >>= fun u => Prod.mk u <$> r u)}[c.Win z.1 z.2]
end Commitment

structure CoreInput (F G Context K : Type) (L N : Nat) where
  issuer : K
  disclosed : List (Fin L × F)
  committed : Fin N → Fin L
  context : Context × (Fin N → G)

abbrev CredentialWitness (F A R : Type) (L N : Nat) :=
  (Fin L → F) × A × (Fin N → R)

def Authenticates (c : Commitment F R U G) (verify : K → (Fin L → F) → A → Prop)
    (u : U) (x : CoreInput F G Context K L N) (w : CredentialWitness F A R L N) : Prop :=
  verify x.issuer w.1 w.2.1 ∧ (∀ a ∈ x.disclosed, w.1 a.1 = a.2) ∧
  ∀ j, x.context.2 j = c.apply u (w.1 (x.committed j)) (w.2.2 j)

structure Method (U S X Y W : Type) where
  setup : ProbComp S
  check : U → S → X → Y → Prop
  prove : S → U → X → W → ProbComp Y
  simulated : ProbComp S
  simulate : S → U → X → ProbComp Y

/-- After local setup the client chooses even the public common input.
A reader sees that setup and this client's tape. -/
structure Prover (U S X Y T : Type) where
  coins : ProbComp T
  choose : S → T → (U × X) × Y

abbrev Extract (S T W : Type) := S → T → ProbComp (Option W)

structure Policy (U S X Y W : Type) where
  client : ∀ T, Prover U S X Y T → Prop
  reader : ∀ T, Prover U S X Y T → Extract S T W → Prop

namespace Method
variable (m : Method U S X Y W) (rel : U → X → W → Prop)

def view : View where
  Common := U
  Statement := X
  Witness := W
  Output := S × Y
  valid := rel
  honest u x w := m.setup >>= fun s => Prod.mk s <$> m.prove s u x w
  simulate u x := m.simulated >>= fun s => Prod.mk s <$> m.simulate s u x
  accepts u x z := m.check u z.1 x z.2

def trial {T : Type} (p : Prover U S X Y T) (e : Extract S T W) :
    ProbComp (Unit × S × T × Option W) := do
  let u ← pure ()
  let s ← m.setup
  let t ← p.coins
  let w ← e s t
  pure (u,s,t,w)

def bad {T : Type} (p : Prover U S X Y T) (z : Unit × S × T × Option W) : Prop :=
  let v := p.choose z.2.1 z.2.2.1
  m.check v.1.1 z.2.1 v.1.2 v.2 ∧ ¬ ∃ w, z.2.2.2 = some w ∧ rel v.1.1 v.1.2 w

noncomputable def game (a : Policy U S X Y W) : Game where
  Client := Prover U S X Y
  Reader := fun T => Extract S T W
  eligible := a.client
  allowed := a.reader
  loss _ p e := Pr{let z ← m.trial p e}[m.bad rel p z]

noncomputable def system (a : Policy U S X Y W) : System :=
  ⟨m.view rel,m.game rel a⟩
end Method

structure Core (F R U G Context : Type) (L N : Nat) where
  Key : Type
  Auth : Type
  Setup : Type
  Proof : Type
  verify : Key → (Fin L → F) → Auth → Prop
  method : Method U Setup (CoreInput F G Context Key L N) Proof (CredentialWitness F Auth R L N)

noncomputable def Core.system (c : Commitment F R U G) (k : Core F R U G Context L N)
    (a : Policy U k.Setup (CoreInput F G Context k.Key L N) k.Proof
      (CredentialWitness F k.Auth R L N)) :=
  k.method.system (Authenticates c k.verify) a
end Spec
