import CredProofs.Model.Logged
import CredProofs.Model.LoggedExample
import CredProofs.Model.AdditionWallet

/-! §§IV.C and IV.E. Supporting a submission, recovering a valid opening and
recovering a logged opening are three distinct tests on one wallet. -/
namespace CredProofs.Paper.Logged
open Model Model.Installation Primitives LogReview

section
open LogReview.Example

/-- §IV.C, One wallet has perfect support and admits perfect opening recovery.
    Every reader has logged miss at least one half. -/
def separation : Prop :=
    g.publicVectors ∧ c.Binding (fun _ => True) 0 ∧
    (∀ h n, g.accepted w h (tape n)) ∧ g.unsupported w = 0 ∧
    (∃ r, (s.openedTrial g.key).miss (g.marginal w) (g.writer w) r = 0) ∧
    (∀ r, 1 / 2 ≤ g.miss w r)

end

/-- §IV.C, For a fixed reader, full-vector uniqueness bounds logged miss by
    unsupported acceptance plus opening error on the corresponding marginal. -/
def logged_bounds : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} {s : Installation f a} (g : Early s)
    {T : Type} {cap : Nat} (w : g.Wallet T cap) (e : g.Extract T)
    (_pub : g.publicVectors) (_unique : UniqueVector g w),
    g.unsupported w ≤ g.miss w e ∧
    g.miss w e ≤ g.unsupported w +
      (s.openedTrial g.key).miss (g.marginal w) (g.writer w) e

/-- §IV.C, Disclosure or commitment of every position on accepted submissions
    gives uniqueness under pointwise value binding. -/
def unique_of_full_coverage : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} {s : Installation f a} (g : Early s)
    {T : Type} {cap : Nat} (w : g.Wallet T cap)
    (_bind : ∀ (u : c.Parameter) (x y : c.Message) (r t : c.Coin),
      c.commit u x r = c.commit u y t → x = y)
    (_coverage : ∀ h t, g.accepted w h t →
      let q := (g.writer w h t).1.2
      ∀ i, (∃ v, (i,v) ∈ q.disclosed) ∨ ∃ j, q.positions j = i),
    UniqueVector g w

/-- §IV.E, U bounds unsupported acceptance and K bounds opening miss for
    the same admitted E on the actual projected wallet. Substitute U + K for
    the prior logged-miss allowance and retain S11's local and binding costs. -/
def loggedViaUniqueVector : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} {s : Installation f a} (d : Addition f)
    (g : Early s) (T : Type) (cap : Nat) (w : (d.issued g).Wallet T cap)
    (oldPermit : g.Extract (d.system.Parameter × T) → Prop)
    (permit : (d.issued g).Extract T → Prop) (E : g.Extract (d.system.Parameter × T))
    (z : d.star.Rules) (binding : c.Client → Prop) (U K e B : Cost)
    (_pub : g.publicVectors) (_allowed : oldPermit E)
    (_unique : UniqueVector g (d.projectWallet g w))
    (_support : g.unsupported (d.projectWallet g w) ≤ U)
    (_opening : (s.openedTrial g.key).miss (g.marginal (d.projectWallet g w))
      (g.writer (d.projectWallet g w)) E ≤ K)
    (_closed : ∀ l, oldPermit l → d.issueClosed g w l z binding permit)
    (_localBound : d.star.Knowledge z e) (_bind : c.Binding binding B),
    ∃ R, permit R ∧ (d.issued g).unsupported w ≤ (d.issued g).miss w R ∧
      (d.issued g).miss w R ≤ U + K + e + B

end CredProofs.Paper.Logged
