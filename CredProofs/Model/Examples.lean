import CredProofs.Model.Attachment
import CredProofs.Primitives.Oracle

/-! §VI.D, finite semantic examples. The bit and flag constructions
    concern privacy only. Each is an actual one-slot installation. -/
namespace CredProofs.Model.Examples
open Primitives Installation

/-- §VI.D, prop:bit and prop:flag. One fair independent draw. -/
def fair : Law Bool := (fun x => decide (x.val = 1)) <$> ProbComp.uniformFin 1

/-- §VI.D, prop:bit. The opening is ignored by the constant commitment. -/
def constant : Commitment where
  Message := Unit
  Coin := Bool
  Parameter := Unit
  Word := Unit
  setup := pure ()
  fresh := fair
  commit _ _ _ := ()

/-- §VI.D, prop:flag. The extra public bit is independent of the fresh opening. -/
def xorCommit : Commitment where
  Message := Bool
  Coin := Bool
  Parameter := Bool
  Word := Bool
  setup := fair
  fresh := fair
  commit _ v ρ := v ^^ ρ

/-- §VI.D, one signed position, one commitment and one predicate reading it. -/
def singleton (c : Commitment) (ok : c.Message → Prop) : Family c 1 1 where
  Context := Unit
  count := 1
  member _ := { arity := 1, Input := Unit, Auxiliary := Unit, supported := fun _ _ _ => True, holds := fun _ _ v _ => ok (v 0) }

/-- §VI.D, fixed request. No disclosure of the committed value. -/
def question (c : Commitment) (ok : c.Message → Prop) : (singleton c ok).Request :=
  ⟨[],id,(),fun _ _ => 0,fun _ => ()⟩

/-- §VI.D, fixed unit credential and a variable verification relation. -/
def authentication (c : Commitment) (valid : Bool → c.Message → Prop) :
    Authentication c.Message Bool 1 where
  Key := Bool
  Credential := Unit
  Record := c.Message
  registered i k := i = k
  auth k m _ := valid k (m 0)
  -- The separation examples use verification only and have no issuance calls.
  State := Unit
  generate := pure (true,())
  sign _ st _ := pure (none,st)
  matchRecord _ row m _ := row = m 0

/-- §VI.D, prop:bit and prop:flag. The predicate returns the specified bit. -/
def tests (c : Commitment) (ok : c.Message → Prop) (read : c.Message → c.Coin → Bool) :
    (singleton c ok).Members :=
  fun _ => {Parameter := Unit, Proof := Bool, setup := pure (), prove := fun _ _ _ w => pure (some (read (w.values (0 : Fin 1)) (w.coins (0 : Fin 1)))), check := fun _ _ _ _ _ => True}

/-- §VI.D, fixed core output, same predicate system on both sides. -/
def one (c : Commitment) (ok : c.Message → Prop) (read : c.Message → c.Coin → Bool)
    (valid : Bool → c.Message → Prop) :
    Installation (singleton c ok) (authentication c valid) where
  contextOK _ _ := True
  members := tests c ok read
  core := { Parameter := Unit, Proof := Unit, setup := pure (), prove := fun _ _ _ _ => pure (some ()), check := fun _ _ _ _ _ => True }

/-- §VI.D, auxiliary data is uniquely determined. -/
def witness (c : Commitment) (ok : c.Message → Prop) (valid : Bool → c.Message → Prop)
    (m : c.Message) : Witness (singleton c ok) (authentication c valid) :=
  ⟨fun _ => m, (), fun _ => ()⟩

/-- §VI.D, prop:bit. The predicate discloses only fresh opening randomness. -/
def bit := one constant (fun _ => True) (fun _ ρ => ρ) (fun _ _ => True)

/-- §VI.D, prop:bit. The simulator samples the visible bit independently. -/
def bitSim : bit.Simulator where
  setup := bit.setup
  run _ _ := do
    let x ← fair
    return (fun _ => (),some (),fun _ => some x)

/-- §VI.D, prop:flag. The old relation restricts every issuer key. -/
def flag (changed : Bool) :=
  one xorCommit (fun _ => True) (fun v _ => v) (fun _ b => changed = true ∨ b = true)

/-- §VI.D, prop:flag. Both cores are simulated exactly by their constant output. -/
def fixedCore (changed : Bool) : (flag changed).core.Simulator where
  setup := pure ()
  run _ _ _ := pure (some ())

/-- §VI.D, prop:flag. The old simulator commits to zero and outputs a set flag. -/
def oldSim : (flag false).Simulator :=
  (flag false).dummy false (fixedCore false)
    {setup := pure (fun _ => ()), run := fun _ _ _ => pure (fun _ => some true)}

/-- §VI.D, example following prop:bit. A separate public failure never erases ρ. -/
def appendBit (b : Bool) (ρ : Bool) : Law (Bool × Bool × Option Bool) := do
  let s ← fair
  return (ρ,s,if s then some b else none)

/-- §VI.D, last example. A request can depend on the sampled setup label. -/
def labelled (n : Nat) (hidden : Bool) (choose : (Fin n → Bool) → (Fin n → Bool)) :
    Law ((Fin n → Bool) × Bool) := do
  let label ← ProbComp.sampleIID n fair
  return (label, if choose label = label then hidden else false)

/-- §V.A, two real reads, with the second address determined by the first reply. -/
def retry (t : Table (Option Bool) Bool) : Law (Bool × Table (Option Bool) Bool) := do
  let o : Oracle (Option Bool) Bool := ⟨inferInstance,fair⟩
  let (b,u) ← o.step t none
  o.step u (some b)

/-- §VI.D, coverage example on the authenticated bit. No choice of commitment
    or authentication algorithm is required by this relation-level test. -/
def maskedAuth (changed k b : Bool) : Prop := b = if changed then k else true

/-- §VI.D, the intended predicate and the defective checker differ. -/
def maskedClaim (changed k b : Bool) : Prop := maskedAuth changed k b ∧ b = true

/-- §VI.D, the defective verifier accepts the credential without testing b. -/
def maskedCheck (changed k b : Bool) : Prop := maskedAuth changed k b ∧ True

/-- §VI.D, the second member takes the public bit as input and selects the
    first member's only slot. Its honest refusal exposes the setup bit. -/
def second (b : Bool) : Attachment (singleton constant (fun _ => True)) where
  predicate := ⟨1,Bool,Unit,fun _ _ _ => True,fun _ _ _ _ => True⟩
  slots _ := 0
  argument := b
  system := ⟨Bool,Bool,fair,fun s _ x _ => pure (if (s : Bool) then some x.argument else none),
    fun _ s _ x y => s = true ∧ y = x.argument⟩

/-- §VI.D, a standalone simulator for the added member needs only the public bit. -/
def secondSim (b : Bool) : (second b).system.Simulator :=
  ⟨fair,fun s _ x => pure (cond s (some x.argument) none)⟩

/-- §VI.D, the challenge selects the public verifier key and a submitted bit.
    An explanation is a bit satisfying the authenticated predicate. -/
def maskedGame (changed : Bool) : Challenge where
  Public := Unit
  Output := Bool × Bool
  Witness := Bool
  draw := pure ()
  accepts _ y := maskedCheck changed y.1 y.2
  valid _ y b := maskedClaim changed y.1 b

/-- §VI.D, the finite example admits even a writer returning a constant pair. -/
def unrestricted (g : Challenge) : g.Rules :=
  ⟨fun _ _ _ => True,fun _ _ _ _ => True⟩

namespace Separation

/-- §VI.D. The public parameter and commitment determine the bit. Only binding
    is claimed. An honest opening has no private randomness. -/
def c : Commitment where
  Message := Bool
  Coin := Unit
  Parameter := Bool
  Word := Bool
  setup := fair
  fresh := pure ()
  commit u b _ := u ^^ b

/-- §VI.D. One selected signed coordinate must contain the bit one. -/
def f : Family c 1 1 where
  Context := Bool
  count := 1
  member _ := {
    arity := 1
    Input := Unit
    Auxiliary := Unit
    supported := fun _ _ _ => True
    holds := fun _ _ v _ => v 0 = true }

/-- §VI.D. Each public context requests that same slot without disclosing it. -/
def request (n : Bool) : f.Request :=
  ⟨[],id,n,fun _ _ => 0,fun _ => ()⟩

/-- §VI.D. The predicate verifier accepts every present proof. Refusal still fails. -/
def ms : f.Members :=
  fun _ => {
    Parameter := Unit
    Proof := Unit
    setup := pure ()
    prove := fun _ _ _ _ => pure (some ())
    check := fun _ _ _ _ _ => True }

/-- §VI.D. The old relation forces one. The new relation authenticates the key bit. -/
def auth (b : Bool) := authentication c (maskedAuth b)

/-- §VI.D. The core obtains the authenticated bit from the submitted commitment. -/
def decode (b : Bool) (u : Bool) (z : CoreInput c Bool Bool 1 1) :
    CoreWitness c (auth b) 1 :=
  ⟨fun _ => u ^^ z.commitments 0, (), fun _ => ()⟩

/-- §VI.D. The core verifier checks the decoded opening and authentication relation. -/
def side (b : Bool) : Side f ms where
  Issuer := Bool
  auth := auth b
  contextOK _ _ := True
  core := {
    Parameter := Unit
    Proof := Unit
    setup := pure ()
    prove := fun _ _ _ _ => pure (some ())
    check := fun k _ u z _ => coreRelation (auth b) k u z (decode b u z) }

/-- §VI.D. Attach the same predicate implementation on either side. -/
abbrev inst (b : Bool) := (side b).installation

/-- §VI.D. The common honest vector contains one. -/
def good (b : Bool) : Witness f (auth b) := ⟨fun _ => true,(),fun _ => ()⟩

/-- §VI.D. Only the authentication type changes. The request, key, credential,
    entire message vector and each auxiliary witness are preserved. -/
def prior {q : f.Request} (y : (side true).Input q) : (side false).Input q :=
  ⟨y.issuer,y.key,⟨y.witness.messages,y.witness.credential,y.witness.auxiliary⟩⟩

/-- §VI.D. The core always returns the unit proof. -/
def coreSim (b : Bool) : (inst b).core.Simulator where
  setup := pure ()
  run _ _ _ := pure (some ())

/-- §VI.D. On valid inputs the public dummy one equals the committed value. -/
def sim (b : Bool) : (inst b).Simulator :=
  (inst b).dummy true (coreSim b)
    { setup := pure (fun _ => ()), run := fun _ _ _ => pure (fun _ => some ()) }

/-- §VI.D. The verifier uses the public issuer bit as its verification key. -/
abbrev whole (b : Bool) := (inst b).trial id
/-- §VI.D. The new core in its own local knowledge game. -/
abbrev component := (inst true).coreTrial id

/-- §VI.D. One writer, fixed before the public setup, for every reader. -/
def submit : (whole true).Writer Unit :=
  fun pp _ => ((false,request true),(fun _ => c.commit pp.1 false ()),some (),fun _ => some ())

end Separation

end CredProofs.Model.Examples
