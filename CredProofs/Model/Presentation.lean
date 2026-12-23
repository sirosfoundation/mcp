import CredProofs.Model.Family

/-! §III. The credential proof sees the issuer, disclosed and committed
    positions, context and commitment vector. Predicate choices enter its
    public input only through the context. -/
namespace CredProofs.Model
open Primitives

/-- §III.A, public input to the committed-disclosure proof. -/
structure CoreInput (c : Commitment) (I Context : Type) (L N : Nat) where
  issuer : I
  disclosed : List (Fin L × c.Message)
  positions : Fin N → Fin L
  context : Context
  commitments : Fin N → c.Word

variable {c : Commitment} {I : Type} {L N : Nat}

/-- §III.A, the holder provides exactly N commitment randomizers. -/
structure CoreWitness (c : Commitment) {I : Type} {L : Nat}
    (a : Authentication c.Message I L) (N : Nat) where
  messages : Fin L → c.Message
  credential : a.Credential
  coins : Fin N → c.Coin

/-- §III.A, eq:core. Context and key registration are additional checks. -/
def coreRelation {Context : Type} (a : Authentication c.Message I L)
    (k : a.Key) (u : c.Parameter) (x : CoreInput c I Context L N)
    (v : CoreWitness c a N) : Prop :=
  a.auth k v.messages v.credential ∧
  (∀ d ∈ x.disclosed, v.messages d.1 = d.2) ∧
  ∀ j, x.commitments j = c.commit u (v.messages (x.positions j)) (v.coins j)

/-- §III.C, an installation specifies the components, the supported requests
    and the context checks. Family membership is fixed before sampling. -/
structure Installation (f : Family c L N) (a : Authentication c.Message I L) where
  contextOK : I → f.Request → Prop
  core : System c.Parameter a.Key (CoreInput c I f.Context L N) (CoreWitness c a N)
  members : f.Members

namespace Installation
variable {f : Family c L N} {a : Authentication c.Message I L}

/-- §III, statement x = (ι,q), with no hidden issuer verifier key. -/
abbrev Statement (f : Family c L N) (I : Type) := I × f.Request

/-- §III.C, one credential and auxiliary witness per predicate occurrence. -/
structure Witness (f : Family c L N) (a : Authentication c.Message I L) where
  messages : Fin L → c.Message
  credential : a.Credential
  auxiliary : (i : Fin f.count) → (f.member i).Auxiliary

/-- §III.C, eq:claim, evaluated on the ordered signed coordinates. -/
def relation (k : a.Key) (x : Statement f I) (w : Witness f a) : Prop :=
  a.auth k w.messages w.credential ∧
  (∀ d ∈ x.2.disclosed, w.messages d.1 = d.2) ∧
  ∀ i, (f.member i).holds (f.selected x.2 i) (x.2.input i)
    (w.messages ∘ f.selected x.2 i) (w.auxiliary i)

/-- §III.C, the only public data passed to the core. -/
def coreInput (x : Statement f I) (C : Fin N → c.Word) : CoreInput c I f.Context L N :=
  ⟨x.1, x.2.disclosed, x.2.positions, x.2.context, C⟩

/-- §III.A, honest core conversion on the actual opening tape. -/
def coreWitness (w : Witness f a) (ρ : Fin N → c.Coin) : CoreWitness c a N :=
  ⟨w.messages, w.credential, ρ⟩

/-- §III.B, use the same opening even when two members select one slot. -/
def familyWitness (q : f.Request) (w : Witness f a) (ρ : Fin N → c.Coin) : f.Witness :=
  fun i => ⟨w.messages ∘ f.selected q i, ρ ∘ q.slots i, w.auxiliary i⟩

/-- §III.C, each individual commitment is formed only once. -/
def commitments (u : c.Parameter) (q : f.Request) (m : Fin L → c.Message)
    (ρ : Fin N → c.Coin) : Fin N → c.Word :=
  fun j => c.commit u (m (q.positions j)) (ρ j)

/-- §III.C, eq:agreement for the actual core and member returns. -/
def agreement (u : c.Parameter) (q : f.Request) (C : Fin N → c.Word)
    (v : CoreWitness c a N) (ws : f.Witness) : Prop :=
  ∀ i h, let j := q.slots i h
         c.commit u ((ws i).values h) ((ws i).coins h) = C j ∧
         C j = c.commit u (v.messages (q.positions j)) (v.coins j)

/-- §III.C, all occurrence values agree with the core's signed vector. -/
def sameValues (q : f.Request) (v : CoreWitness c a N) (ws : f.Witness) : Prop :=
  ∀ i h, (ws i).values h = v.messages (f.selected q i h)

/-- §IV.B, opening-preserving recovery retains the original commitment tape. -/
abbrev Evidence (f : Family c L N) (a : Authentication c.Message I L) :=
  Witness f a × (Fin N → c.Coin)

/-- §IV.B, the stronger witness requirement at the submitted vector. -/
def opens (k : a.Key) (u : c.Parameter) (x : Statement f I)
    (C : Fin N → c.Word) (r : Evidence f a) : Prop :=
  relation k x r.1 ∧ C = commitments u x.2 r.1.messages r.2

/-- §III.C, one row must explain this vector and these commitments.
    The authenticator can be a fresh valid authentication of the same record. -/
def explains (k : a.Key) (u : c.Parameter) (row : a.Record) (x : Statement f I)
    (C : Fin N → c.Word) : Prop :=
  ∃ r : Evidence f a, opens k u x C r ∧ a.matchRecord x.1 row r.1.messages r.1.credential

variable (s : Installation f a)

/-- §III.C, public structure checks are separate from satisfaction of the claim. -/
def aligned (k : a.Key) (x : Statement f I) : Prop :=
  a.registered x.1 k ∧ f.WellFormed x.2 ∧ s.contextOK x.1 x.2

/-- §II.B, an eligible input to the independent honest program. -/
def eligible (k : a.Key) (x : Statement f I) (w : Witness f a) : Prop :=
  s.aligned k x ∧ relation k x w

end Installation
end CredProofs.Model
