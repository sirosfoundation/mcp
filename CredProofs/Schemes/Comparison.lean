import CredProofs.Schemes.Held
import CredProofs.Schemes.Allowances
import CredProofs.Schemes.Direct
import CredProofs.Schemes.OnePass
import CredProofs.Schemes.FullReport

/-! §VII.B and Appendix D. The auxiliary credential is confined to the source
    comparison. The target installation sees a public rule, including on refusal. -/
namespace CredProofs.Schemes
open Primitives Model
noncomputable section

/-- §D.B, a BBS source observation, a partial projection and the unsuppressed
    predicate law. A genuine pseudonym stop lives inside the latter law. -/
structure Source (B Z : Type) where
  actual : Law B
  simulated : Law B
  cut : B → Option Z
  retained : Law Z
  error : Cost
  missing : Cost

/-- §D.B, event domination is required on both sides. Only a missing real
    projection incurs a separate charge. -/
def Source.supports {B Z : Type} (s : Source B Z) (model : Law Z) : Prop :=
  distance s.actual s.simulated ≤ s.error ∧
  probability s.actual (fun b => s.cut b = none) ≤ s.missing ∧
  (∀ E, probability s.actual (fun b => succeeds E (s.cut b)) ≤ probability s.retained E) ∧
  (∀ E, probability s.simulated (fun b => succeeds E (s.cut b)) ≤ probability model E)

/-- §VII.B, one reconstruction program shared by every supported credential.
    The digest may depend on the freshly revealed commitments. -/
structure Transfer {A W : Type} {o : Oracle A W} (h : History o)
    (G D R Digest : Type) where
  model : h.Public → h.Request → Law (Option (Visible.Atom G D R W))
  digest : h.Public → h.Request → (Fin 2 → G) → Digest
  extend : h.Public → h.Request → Digest → Visible.Atom G D R W →
    Law (h.Packet × List (A × W))
  verify : h.Public → h.Request → h.Packet → Table A W → Law (Bool × Table A W)
  canAsk : h.Public → h.Request → Digest → A → Prop
  prior : h.Public → h.Request → Table A W → Finset A

namespace Transfer
variable {A W G D R Digest : Type} {o : Oracle A W} {h : History o}
    (b : Transfer h G D R Digest)

/-- §D.B, the same postprocessing acts on real and simulated predicate inputs. -/
def kernel (g : h.Public) (q : h.Request) (t : Table A W)
    (p : Option (Visible.Atom G D R W)) : Law (Report h.Packet (Table A W)) :=
  letI := o.equal
  Visible.rebuild g q t b.digest b.extend p >>= Visible.visible (b.verify g q)

/-- §VII.B, the target simulator has no source issuer point or hidden signing draw. -/
def simulation : h.Simulator :=
  fun g q t => b.model g q >>= b.kernel g q t

/-- §VII.B, price occupied addresses before the fresh commitments are drawn. -/
def localFee (r : Nat) (g : h.Public) (q : h.Request) (t : Table A W) : Cost :=
  ((b.prior g q t).card : Cost) / r

/-- §D.B, constrain every produced list of cells to the stated address scope.
    A cover of this union is fixed before sampling the front. -/
def scope : Prop :=
  ∀ g q d a z, possible (b.extend g q d a) z →
    ∀ cell ∈ z.2, b.canAsk g q d cell.1

/-- §D.B, keep the wallet and verifier tables on both sides. A difference
    requires contact at an occupied address for some recomputed digest.
    Each fixed occupied address constrains a fresh blinding, before
    sampling that blinding. This is a local coupling, with no total TV
    bound or hypothesis about the whole adaptive execution. -/
def consistentDraw (r : Nat) (g : h.Public) (w : h.Credential) (q : h.Request)
    (t : Table A W) (retained : Law (Option (Visible.Atom G D R W))) : Prop :=
  ∃ z : Law (Report h.Packet (Table A W) × Report h.Packet (Table A W) × List A),
    sameLaw (Prod.fst <$> z) (h.showReal g w q t) ∧
    sameLaw ((fun y => y.2.1) <$> z) (retained >>= b.kernel g q t) ∧
    (∀ y, possible z y → y.1 ≠ y.2.1 →
      ∃ a ∈ y.2.2, (t a).isSome ∧ ∃ d, b.canAsk g q d a) ∧
    ∀ a ∈ b.prior g q t, probability z (fun y => a ∈ y.2.2) ≤ (r : Cost)⁻¹

/-- §D.B, a source comparison is needed for each supported key, signing
    draw and reached request. The public rule is fixed outside these quantifiers. -/
def hypotheses {B : Type} (r : Nat) (joint : Law (h.Public × h.Credential))
    (src : h.Public → h.Credential → h.Request → Source B (Option (Visible.Atom G D R W))) :
    Prop :=
  b.scope ∧ Held.covered h joint b.canAsk b.prior ∧
  ∀ g w, possible joint (g,w) → ∀ q t, h.reachable g w q t →
    let s := src g w q
    s.supports (b.model g q) ∧ s.error + s.missing ≤ ((2 : Cost)^250)⁻¹ ∧
    b.consistentDraw r g w q t s.retained
end Transfer

/-- §D.B–C, share the same fresh draw, with arbitrary outputs on prior contact. -/
def contactOnly {T X : Type} (p : Law T) (hit : T → Prop) (x y : T → Law X) : Prop :=
  ∀ t, possible p t → ¬ hit t → sameLaw (x t) (y t)

/-- §D.B, the marking operation distinguishes a prior hit from a genuine stop. -/
def mark {A W P : Type} (t : Table A W) (keys : P → List A) (y : Option P × Table A W) :
    Option (Option P × Table A W) :=
  match y.1 with
  | none => some y
  | some p => if (keys p).any (fun a => (t a).isSome) then none else some y

end
end CredProofs.Schemes
