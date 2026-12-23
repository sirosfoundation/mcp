import CredProofs.Schemes.Accounting

/-! §VII.C–D, Appendix C. Inputs to the service, replay and public
    reporting reductions. None bounds replay miss, unsupported acceptance,
    the change in terminal state or the probability of a reporter win. -/
namespace CredProofs.Schemes.Installation
open Model Primitives
noncomputable section
variable {A W : Type} {o : Oracle A W} {game : Replay A W o} (x : Installation game)

/-- §VII.C–D, actual eager prefix, admission and signing policy. The first
    projection keeps the entitled ledger intact, including duplicates. -/
def policy (p : Profile) (b : Counts) : Prop :=
  sameLaw (Prod.fst <$> x.prior p b) game.first ∧
  ∀ k, possible x.keys k → ∀ q, x.admission (x.publish k) q = true →
    ∀ a, possible (x.issue k q) (some a) → game.issued (x.publish k) (x.row q)

/-- §C.E, only BBS has an auxiliary issuer call. Refusal and maximum
    atom concern that independent draw, with the key fixed. -/
def supply (p : Profile) (r : Nat) : Prop :=
  ∀ k, possible x.keys k →
    (p = Profile.bbs →
      probability (x.auxiliary k) (· = none) ≤ 2/r ∧
      (∀ a, possible (x.auxiliary k) (some a) → (x.oldest a).isSome) ∧
      ∀ m, probability (x.auxiliary k) (fun u => u.bind x.oldest = some m)
        ≤ (r : Cost)⁻¹) ∧
    (p ≠ Profile.bbs → x.auxiliary k = pure (some (x.publicAux (x.publish k))) ∧
      x.oldest (x.publicAux (x.publish k)) = none)

/-- §V.D and §C.E, uniform local simulation for each supported credential
    on reached real tables, including refusals. The card bound applies
    before every display, regardless of how the strategy chose its request. -/
def shows (p : Profile) (b : Counts) (r : Nat) : Prop :=
  ∀ k, possible x.keys k →
    let s := x.service k
    let prog := x.plan (x.publish k)
    s.growth (p.limits b) prog ∧
    (∀ q n t, s.liveAt (p.limits b) prog q n t → ∀ m,
      Replay.cover m (fun a => (t a).isSome) → x.count (x.publish k) q n t ≤ m) ∧
    ∀ a, possible (x.auxiliary k) (some a) →
      s.splitting (x.simulation k a) (p.lazyRate r) ∧
      s.displayBound (p.limits b) prog (x.simulation k a) (x.price r k)

/-- §V.B and §VII.C–D, replay layout conditional only on the ordinary
    provenance and capacity of the first phase. Both are derived from
    the real service. This does not assume the post-challenge bound. -/
def wiring [Fintype W] [Fintype game.Nonce] (_ : Installation game)
    (p : Profile) (b : Counts) (width : Nat) : Prop :=
  (∀ h, possible game.first h →
    Replay.cover (p.cells b) (fun a => (h.table a).isSome) ∧
      ∀ m ∈ h.entitled, game.issued h.issuer m) →
  game.layout ⟨p.cells b,p.anticipated,1,width⟩

/-- §C.E, on a real terminal and its actual replay evidence, the issuer
    event gives a report. Adding a BBS row preserves its score unless the
    report names that vector. For keyed profiles all five tests travel
    with the one report. No bound on a probability is assumed. -/
def survives (p : Profile) (b : Counts) (e : game.Reader) (sh : W → Law (List W)) : Prop :=
  (p.1 = true → ∀ t, possible (game.trials sh) t → ¬ e.localEvent t) ∧
  ∀ k, possible x.keys k → ∀ z, possible (x.eager p b k) z →
    let h := x.phase k z.1 z.2.table z.2.entitled
    ∀ t, possible (({game with first := pure h} : Replay A W o).trials sh) t →
    e.issuerEvent t → ∃ out,
      x.report (x.publish k) t.1.1.2.1 t.1.2 t.2 = some out ∧
      x.win k h.entitled out ∧
      (p = Profile.bbs → ∀ m, x.candidate out ≠ some m → x.win k (m :: h.entitled) out)

/-- §C.E, literal program equality of the actual provider execution and the public
    reduction, including all outputs and call counts. Each verification
    consumes one distinct paid ticket. No signature budget is assumed. -/
def reporter (p : Profile) (b : Counts) (sh : W → Law (List W)) : Prop :=
  x.provider = x.switched p b sh ∧
  ∀ v n, ∃ f : Fin (x.checkCount v n) → Fin (p.checks b), Function.Injective f

end
end CredProofs.Schemes.Installation
