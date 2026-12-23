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
  x.registration.fits p ∧
  sameLaw (Prod.fst <$> x.prior p b) game.first ∧
  (∀ k q, x.admission (x.publish k) q = false → x.issue k q = pure none) ∧
  (p = Profile.multiple → ∃ cast : Fin game.M ≃ Fin 4,
    ∀ k (z : game.Nonce × game.Packet) (w : Fin 4 → W),
      (∀ i, x.port.address z (cast i) = game.address z.2 i) ∧
      (x.judge k z w = true ↔ game.structureOK (x.publish k) z.1 z.2 ∧
        ∀ i, game.binds z.1 z.2 i ∧ game.verify (x.publish k) z.2 i (w (cast i)))) ∧
  ∀ k, possible x.keys k → ∀ q, x.admission (x.publish k) q = true →
    ∀ a, possible (x.issue k q) (some a) → game.issued (x.publish k) (x.row q)

/-- §C.E, only BBS has an auxiliary issuer call. Refusal and maximum
    atom concern that independent draw, with the key fixed. -/
def supply (p : Profile) (r : Nat) : Prop :=
  p = Profile.bbs → ∀ k, possible x.keys k →
    (∀ m, possible (x.initial (x.publish k)) m → x.admission (x.publish k) m = true) ∧
    probability (x.auxiliary p k) (· = none) ≤ 2/r ∧
    ∀ out, probability (x.initial (x.publish k))
      (fun m => x.registration.coincides out (x.row m)) ≤ (r : Cost)⁻¹

/-- §VII.C–D, displays reached on this particular eager program. -/
def live (p : Profile) (b : Counts) (k : x.Key) (q : x.base.Request)
    (n : x.base.Nonce) (t : Table A W) : Prop :=
  ∃ z, possible (x.eager p b k) z ∧ (q,n,t) ∈ z.2.visits

/-- §VII.D, registration may precede several credential requests. -/
def enrolled (p : Profile) (q : x.base.Request) (h : x.base.Secret) : Prop :=
  if p = Profile.multiple then
    possible x.port.fresh h ∧ ∃ m, q = x.port.bindRow (x.port.point h) m
  else ∃ m, possible (x.base.enroll m) (q,h)

/-- §V.D and §C.E, the display comparison holds at every reached table,
    including calls following rejections and for every supported credential. -/
def shows (p : Profile) (b : Counts) (r : Nat) : Prop :=
  ∀ k, possible x.keys k →
    let s := x.service k
    (∀ q h, x.enrolled p q h → s.admitted q = true →
      ∀ a, possible (s.issue q) (some a) →
      ∀ n t, x.live p b k q n t → ∀ z, possible (s.display q h a n t) z →
        Oracle.extendsTable t z.2 ∧ ∃ adds : List A, adds.length ≤ p.growth ∧
          ∀ i, t i = none → (z.2 i).isSome → i ∈ adds) ∧
    (∀ q n t, x.live p b k q n t → ∀ m,
      Replay.cover m (fun a => (t a).isSome) → x.count (x.publish k) q n t ≤ m) ∧
    ∀ old a, possible (x.auxiliary p k) (some (old,a)) →
      s.splitting (x.simulation k a) (p.lazyRate r) ∧
      ∀ q h, x.enrolled p q h → s.admitted q = true →
        ∀ sig, possible (s.issue q) (some sig) →
        ∀ n t, x.live p b k q n t →
        distance (s.display q h sig n t) ((x.simulation k a).notice q n t) ≤ x.price r k q n t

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
      x.registration.win k h.entitled out

/-- §C.E, equality of provider and compiled laws. Neither oracle budget
    is a hypothesis. Both counts come from the program trace. -/
def reporter (p : Profile) (b : Counts) (sh : W → Law (List W)) : Prop :=
  x.provider = x.switched p b sh

end
end CredProofs.Schemes.Installation
