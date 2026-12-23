import Spec.Foundations.Games

/-! A reader can see only the exposed state. The challenger retains the
private state and the full successful log for scoring. -/
namespace Spec
open OracleComp OracleSpec ENNReal

structure Prefix (H V T : Type) where
  coins : ProbComp T
  showAt : H → T → V
  restore : H → V → ProbComp T

variable {H V T State : Type}
def Prefix.Faithful (v : Prefix H V T) (state : H → ProbComp State) (visible : State → V) : Prop :=
  ∀ h, (do let s ← state h
           let t ← v.restore h (visible s)
           pure (visible s,t)) =ᵈ (do let t ← v.coins
                                      pure (v.showAt h t,t))

def Prefix.early (draw : ProbComp V) : Prefix H V V := ⟨draw, fun _ => id, fun _ => pure⟩

/-- All tests below are on one outcome. Refusals count against the budget.
The record test can require the auth value to be valid on the logged vector
without demanding the exact authenticator bytes returned on issuance. -/
structure Issuance where
  Run : Type
  Answer : Type
  Reader : Type
  original : ProbComp Run
  audit : Reader → ProbComp (Run × Answer)
  unsupported : Run → Prop
  missing : Run × Answer → Prop
  failed : Run × Answer → Prop
  forgery : Run × Answer → Prop
  advantage : Reader → ℝ≥0∞
  calls : ℕ → Prop
  charged : Reader → ℕ → Prop

namespace Issuance
variable (a : Issuance)
noncomputable def win := Pr{let z ← a.original}[a.unsupported z]
noncomputable def failure (e : a.Reader) := Pr{let z ← a.audit e}[a.failed z]
noncomputable def readerLoss (e : a.Reader) := Pr{let z ← a.audit e}[a.missing z]

def Recorded (ε : ℝ≥0∞) (s : ℕ) (e : a.Reader) : Prop :=
  (Prod.fst <$> a.audit e =ᵈ a.original) ∧
    a.win ≤ a.failure e ∧ a.failure e ≤ ε + a.advantage e ∧ a.charged e s

def Logged (ε : ℝ≥0∞) (s : ℕ) (e : a.Reader) : Prop :=
  (Prod.fst <$> a.audit e =ᵈ a.original) ∧ a.readerLoss e ≤ ε ∧
    a.win ≤ a.failure e ∧ a.failure e ≤ ε + a.advantage e ∧ a.charged e s

def Accounting : Prop :=
  ∀ e, (Prod.fst <$> a.audit e =ᵈ a.original) ∧
    (∀ z : a.Run × a.Answer, a.unsupported z.1 → a.failed z) ∧
    (∀ z ∈ support (a.audit e), a.failed z → a.missing z ∨ a.forgery z) ∧
    a.advantage e = Pr{let z ← a.audit e}[a.forgery z] ∧
    ∀ s, a.calls s → a.charged e s
end Issuance

structure PrefixClient (g : Game) (a : Issuance) where
  Seed : Type
  client : g.Client Seed
  restore : g.Reader Seed → a.Reader

variable {g : Game} {a : Issuance}
def PrefixClient.Faithful (p : PrefixClient g a) : Prop :=
  ∀ r, a.readerLoss (p.restore r) = g.loss _ p.client r

def PrefixClient.Logged (p : PrefixClient g a) (ε : ℝ≥0∞) (s : ℕ) : Prop :=
  ∃ r, g.allowed _ p.client r ∧ a.Logged ε s (p.restore r)
end Spec
