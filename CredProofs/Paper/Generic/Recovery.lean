import CredProofs.Model.Partners
import CredProofs.Model.TreeExtraction
import CredProofs.Model.Extensions
import CredProofs.Model.Interleaved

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

/-- §V.D, a supplemental successful signing row is prepended. The report
    survives unless its candidate is that row, or the pre-service call refused.
    The public comparison is conditioned on each successful auxiliary draw. -/
def supplement : Prop :=
  ∀ {Q S Z : Type} (draw : Law (Q × Option S)) (real : Law (List Q × Z))
    (provider : Q → S → Law (List Q × Z)) (candidate : Z → Q)
    (test : List Q → Z → Prop) (δ η ε : Cost),
    (∀ m log z, test log z → candidate z ≠ m → test (m :: log) z) →
    probability draw (fun r => r.2 = none) ≤ δ →
    probability (do return (← draw,← real)) (fun z => candidate z.2.2 = z.1.1) ≤ η →
    (∀ m s, possible draw (m,some s) → distance real (provider m s) ≤ ε) →
    let reported : Law (Option (List Q × Z)) := do
      let (m,x) ← draw
      let some a := x | return none
      let (log,z) ← provider m a
      return some (m :: log,z)
    probability real (fun z => test z.1 z.2) ≤
      probability reported (succeeds (fun z => test z.1 z.2)) + ε + δ + η

/-- §V.D, s+c calls plus one independent query before the service.
    Refusal at that first query ends the execution. -/
def supplementCap : Prop :=
  ∀ {A W X : Type} {o : Oracle A W} (s : Service o) b (draw : Law s.Request)
    (make : s.Request → s.Credential → s.Simulation)
    (n : Nat) (p : s.Strategy X n), (∀ m, possible draw m → s.admitted m = true) →
    ∀ z, possible (s.supplementRun b draw make p) z →
      z.1 ≤ b.direct + b.corrupt + 1 ∧
      match z.2.2 with
      | none => z.1 = 1 ∧ z.2.1 = [] ∧ ∃ m, possible draw m ∧ possible (s.issue m) none
      | some r => ∃ m a, possible draw m ∧ possible (s.issue m) (some a) ∧
          possible (s.execute b (some (make m a)) n s.start p) r ∧
          z.1 = r.2.calls + 1 ∧ z.2.1 = m :: r.2.entitled

end CredProofs.Paper.Lem
