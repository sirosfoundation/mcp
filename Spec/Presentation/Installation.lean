import Spec.Presentation.Recovery
import Spec.Credential.Issuance

namespace Spec
open ENNReal

/-- The issued client may require a richer witness than the public reader.
Forgetting openings must preserve eligibility and never increase failure. -/
structure Forget (publicGame rich : Game) where
  lift : ∀ T, publicGame.Client T → rich.Client T
  erase : ∀ T, rich.Reader T → publicGame.Reader T

variable {P J : Game}
def Forget.Sound (f : Forget P J) : Prop :=
  ∀ T p r, J.allowed T (f.lift T p) r →
    P.allowed T p (f.erase T r) ∧ P.loss T p (f.erase T r) ≤ J.loss T (f.lift T p) r

/-- Presentation and issuance are two distinct closures. Even if their
policies agree, one cannot derive the second from the first without a
separate eligibility check. -/
structure Routes (L R : Game) (B : Binding) where
  publicGame : Game
  opened : Game
  pregame : Game
  present : Installation L R opened B
  issued : Installation L R pregame B
  forget : Forget publicGame opened
  issuer : Issuance
  prefixClient : PrefixClient pregame issuer

namespace Routes
variable {L R : Game} {B : Binding} (d : Routes L R B)

def PublicClosed : Prop :=
  ∀ T p, d.publicGame.eligible T p → d.present.Closed (d.forget.lift T p)

def IssuedClosed : Prop := d.issued.Closed d.prefixClient.client

def Sound : Prop :=
  d.present.cmp.Sound ∧ d.present.Aligned ∧ d.forget.Sound ∧
  d.issued.cmp.Sound ∧ d.issued.Aligned ∧ d.prefixClient.Faithful ∧ d.issuer.Accounting

def Result (ε : ℝ≥0∞) (s : ℕ) : Prop :=
  d.publicGame.Knowledge ε ∧ d.prefixClient.Logged ε s

def Requirements (α η β : ℝ≥0∞) (s : ℕ) : Prop :=
  d.PublicClosed ∧ d.IssuedClosed ∧ L.Knowledge α ∧ R.Knowledge η ∧
  B.Secure β ∧ d.issuer.calls s

def Joint (α η β : ℝ≥0∞) (s : ℕ) : Prop :=
  d.Requirements α η β s → d.Result (α + (η + β)) s

/-- The issued-only route has no public presentation closure premise. -/
def Issued (α η β : ℝ≥0∞) (s : ℕ) : Prop :=
  d.IssuedClosed → L.Knowledge α → R.Knowledge η → B.Secure β → d.issuer.calls s →
    d.prefixClient.Logged (α + (η + β)) s

end Routes
end Spec
