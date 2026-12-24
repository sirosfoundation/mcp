import CredProofs.Model.Examples

/-! §VI.D. Finite examples delimiting the quantifiers. These are statements
    about toy relations, not assertions about any installed scheme. -/
namespace CredProofs.Paper
open Model Model.Examples Primitives

/-- §VI.D, prop:bit. The input and commitment are fixed outside the simulator
    quantifier. The adverse opening is chosen afterwards. -/
def «Prop».bit : Prop :=
  let f := singleton constant (fun _ => True)
  let q := question constant (fun _ => True)
  let C : Fin 1 → constant.Word := fun _ => ()
  let i : Fin 1 := 0
  let x := f.project q C i
  let w := witness constant (fun _ => True) (fun _ _ => True) ()
  Examples.bit.eligible false (false,q) w ∧ Examples.bit.Accurate bitSim 0 ∧
  ∀ b : (Examples.bit.members i).Simulator, ∃ ρ : Bool,
    let v : f.LocalWitness i := ⟨fun _ => (),fun _ => ρ,()⟩
    f.localRelation () i x v ∧
    (2 : Cost)⁻¹ ≤ distance ((Examples.bit.members i).real () x v) ((Examples.bit.members i).simulated b () x)

/-- §VI.D, prop:flag. Old authentication restricts every issuer.
    A single common new statement admits both disclosed-proof distributions. -/
def «Prop».flag : Prop :=
  let q := question xorCommit (fun _ => True)
  let x := (false,q)
  let w := fun b => witness xorCommit (fun _ => True)
    (fun _ v => true = true ∨ v = true) b
  let old := Examples.flag false
  let new := Examples.flag true
  xorCommit.PublicHiding ∧
  old.Accurate oldSim 0 ∧ old.corePrivate (fixedCore false) 0 ∧
  new.corePrivate (fixedCore true) 0 ∧
  (∀ k i v, old.eligible k (i,q) v → v.messages (0 : Fin 1) = true) ∧
  (∃ v, old.eligible false x v) ∧
  (∀ b, new.eligible false x (w b)) ∧
  distance (new.real x (w false)) (new.real x (w true)) = 1 ∧
  (∀ k i v, old.eligible k (i,q) v →
    distance (new.retain <$> new.real x (w false)) (old.retain <$> old.real (i,q) v) = 1) ∧
  ∀ b : new.Simulator, ∃ v : Bool,
    (2 : Cost)⁻¹ ≤ distance (new.real x (w v)) (new.simulated b x)

/-- §VI.D, the second failure remains visible together with the original opening. -/
def Ex.visibleFailure : Prop :=
  ∀ b, let law := fair >>= appendBit b
       (sameLaw (Prod.fst <$> law) fair ∧
       probability law (fun x => x.2.2 = none) = (2 : Cost)⁻¹ ∧
       sameLaw law (do
         let ρ ← fair
         let h ← fair
         return (ρ,h,if h then some b else none))) ∧
    let x := (false,question constant (fun _ => True))
    let w := witness constant (fun _ => True) (fun _ _ => True) ()
    let d := (second b).edit bit false x w bitSim () (secondSim b)
    let extra := (second b).added bit false x w bitSim () (secondSim b)
    «Prop».bit ∧ d.covered ∧ extra.wired ∧ extra.accurate 0 ∧
    sameLaw ((second b).simulate bit x bitSim (secondSim b)) (d.simulated >>= d.rebuild) ∧
    distance ((second b).display bit x w ()) ((second b).simulate bit x bitSim (secondSim b)) = 0 ∧
    probability ((second b).display bit x w ()) (fun z => z.2.2 = none) = (2 : Cost)⁻¹

/-- §VI.D, honest coverage does not transport arbitrary new acceptance. -/
def Ex.honestOnly : Prop :=
  ((∀ k b, maskedClaim true k b → maskedClaim false k b) ∧
  (∀ k b, maskedCheck false k b → maskedClaim false k b) ∧
  maskedCheck true false false ∧ ¬ ∃ b, maskedClaim true false b) ∧
  (maskedGame false).Knowledge (unrestricted _) 0 ∧
  ¬ (maskedGame true).Knowledge (unrestricted _) 0

/-- §VI.D, after-setup selection. A fixed context and an adaptive context
    have different quantifier orders. -/
def Ex.labelChoice : Prop :=
  ∀ n : Nat,
    (∀ ctx : Fin n → Bool, ∀ b : Bool,
      distance (labelled n b (fun _ => ctx)) (labelled n false (fun _ => ctx)) ≤
        ((2 : Cost)^n)⁻¹) ∧
    distance (labelled n false id) (labelled n true id) = 1

/-- §V.A, retry example. Equality of joint and first refusal masses expresses
    conditional probability one, with a nonzero conditioning event. -/
def Ex.retry : Prop :=
  let first := Examples.retry (fun _ => none)
  let both := do
    let x ← first
    let y ← Examples.retry x.2
    return (x.1,y.1)
  probability first (fun x => x.1 = false) = (2 : Cost)⁻¹ ∧
  probability both (fun x => x.1 = false ∧ x.2 = false) = (2 : Cost)⁻¹

end CredProofs.Paper

namespace CredProofs
open Model Model.Installation Primitives

open Model.Examples Model.Examples.Separation in
/-- §VI.D. A single pair of installations satisfies the positive and negative
    clauses simultaneously. All knowledge games use unrestricted rules. -/
def Paper.«Prop».knowledgeSeparation : Prop :=
  (∀ n : Bool,
    (inst false).eligible true (true,request n) (good false) ∧
    (inst true).eligible true (true,request n) (good true)) ∧
  (∀ q (y : (side true).Input q), (side true).valid y →
    (side false).valid (prior y) ∧
    (side false).selected (side true) q (prior y) y ∧
    sameLaw ((inst false).real ((prior y).issuer,q) (prior y).witness)
      ((inst true).real (y.issuer,q) y.witness)) ∧
  c.Binding (fun _ => True) 0 ∧
  (∀ b : Bool, (inst b).Reliable 0 ∧ (inst b).honestSetup (sim b) ∧
    (inst b).Accurate (sim b) 0) ∧
  (whole false).Knowledge (unrestricted _) 0 ∧
  (inst true).coreComplete 0 ∧ (inst true).corePrivate (coreSim true) 0 ∧
  component.Knowledge (unrestricted _) 0 ∧
  (∀ h, (whole true).accepts h (submit h ()) ∧
    ¬ ∃ w, (whole true).valid h (submit h ()) w) ∧
  (∀ e : (whole true).Reader Unit, (whole true).miss (pure ()) submit e = 1) ∧
  ∀ ε : Cost, ε < 1 → ¬ (whole true).Knowledge (unrestricted _) ε

end CredProofs
