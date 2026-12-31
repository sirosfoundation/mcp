import CredProofs.Model.Partners
import CredProofs.Model.TreeExtraction
import CredProofs.Model.Extensions

/-! §V and App. D. Additional conditional statements on observation,
    costs and successful ledger entries. No private verifier is assumed public. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Paper.Lem
open CredProofs.Model.Trees
open CredProofs.Model.Trees.Star Socket

/-- §V.B and App. D.C, linked, not stated in paper.
    The fixed-tape tree extractor meets both the success and the
    corrected K′ expected-cost bound. -/
def multiRound : Prop :=
  ∀ {M n : ℕ} {S P C : Fin M → Type} {H W O : Type}
    [DecidableEq H] [DecidableEq W] [Fintype W] [Inhabited W] [SampleableType W]
    (s : StarSetting M S P C H W O) (l : TreeLayout M W O n) (ℓ : ℕ),
    treeExtractionStatementK' s l ℓ

open Model Primitives

/-- §V.A, tagged calls. Couple only until first contact, preserving prior
    replies even when the real or simulated result is a refusal. -/
def contact : Prop :=
  ∀ {A X Y : Type} (d : Contact A X Y) m β δ,
    d.consistent m β → distance d.fresh d.ideal ≤ δ →
    distance d.actual (d.merge <$> d.ideal) ≤ δ + (m : Cost) * β

/-- §V.A, ordered credential then suite, with possible private state H
    accompanying the public prefixes X. The suffix includes verification. -/
def suffix : Prop :=
  ∀ {X H Y : Type} (first : Law (X × H)) (sim : Law X)
    (last : X × H → Law Y) (k : X → Law Y)
    (good : X × H → Prop) (passes : Y → Prop),
    (∀ α β, probability first (fun x => ¬ good x) ≤ α →
      (∀ x, possible first x → good x → probability (last x) (fun y => ¬ passes y) ≤ β) →
      probability (first >>= last) (fun y => ¬ passes y) ≤ α + β) ∧
    (∀ α β, distance (Prod.fst <$> first) sim ≤ α →
      (∀ x, possible first x → distance (last x) (k x.1) ≤ β) →
      distance (first >>= last) (sim >>= k) ≤ α + β)

/-- §V.B, eq:replay. The explicit two-stage tape evaluator must realize
    the lazy-table laws without a prover seeing any unqueried cell. -/
def replyTape : Prop :=
  ∀ {A W : Type} {o : Oracle A W} (r : Replay A W o),
    (∀ z, possible r.first z → Oracle.consistent z.table) → r.faithful

/-- §V.B, decision agreement on every fixed run suffices for acceptance
    transfer. There is deliberately no assertion about equality of traces. -/
def decisions : Prop :=
  ∀ {X : Type} (p : Law X) (left right bad : X → Prop),
    (∀ x, possible p x → (left x ↔ right x)) →
    probability p (fun x => left x ∧ bad x) = probability p (fun x => right x ∧ bad x)

end CredProofs.Paper.Lem
