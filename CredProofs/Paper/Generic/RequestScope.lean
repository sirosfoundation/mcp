import CredProofs.Model.Addition

/-! §§IV.A, IV.D and IV.E. The input of a member is projected from a single
well-formed request and commitment vector. The core input is projected from
an aligned statement. These restrictions apply only to honest bounds. -/
namespace CredProofs.Paper.Requests
open Model Model.Installation Primitives

/-- §IV.A, Eligible input and core failure on aligned statements imply the stage premises with zero preparation error. -/
def stagesOnRequests : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (s : Installation f a)
    (k : a.Key) (x : Statement f I) (w : Witness f a) (E F : Cost)
    (_ok : s.eligible k x w)
    (_head : ∀ k u (x : Statement f I) C v, possible c.setup u → s.aligned k x →
      coreRelation a k u (coreInput x C) v → s.core.failure k u (coreInput x C) v ≤ E)
    (_rest : s.familyComplete F),
    (s.stages k x w).requirements 0 E F

/-- §IV.A, Sum the member failure bounds only on projections of well-formed requests. -/
def membersCompleteOnRequests : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (s : Installation f a)
    (δ : Fin f.count → Cost)
    (_each : ∀ i u (q : f.Request) C w, possible c.setup u → f.WellFormed q →
      f.localRelation u i (f.project q C i) w →
      (s.members i).failure () u (f.project q C i) w ≤ δ i),
    s.familyComplete (∑ i, δ i)

/-- §IV.D, The joint predicate view inherits the sum of local simulation errors on request projections. -/
def suiteOnRequests : Prop :=
  ∀ {c : Commitment} {L N : Nat}
    (f : Family c L N) (ms : f.Members)
    (sim : (i : Fin f.count) → (ms i).Simulator) (δ : Fin f.count → Cost)
    (_h : ∀ i u (q : f.Request) C w, possible c.setup u → f.WellFormed q →
      f.localRelation u i (f.project q C i) w →
      distance ((ms i).real u (f.project q C i) w)
        ((ms i).simulated (sim i) u (f.project q C i)) ≤ δ i),
    ∀ u (x : f.Input) v, possible c.setup u → f.WellFormed x.1 → f.relation u x v →
      distance (f.view ms u x v) (f.simulation ms (f.byMember ms sim) u x) ≤ ∑ i, δ i

/-- §IV.D, Use the core simulator on aligned statements and a joint family simulator. -/
def directSuiteOnRequests : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (s : Installation f a)
    (dummy : c.Message) (head : s.core.Simulator)
    (rest : f.Simulator s.members) (eligible : s.Simulator → Prop) (δ ε : Cost)
    (_hide : c.PublicHiding)
    (_hc : ∀ k u (x : Statement f I) C v, possible c.setup u → s.aligned k x →
      coreRelation a k u (coreInput x C) v →
      distance (s.core.real u (coreInput x C) v) (s.core.simulated head u (coreInput x C)) ≤ δ)
    (_hf : s.familyPrivate rest ε) (_admitSim : eligible (s.dummy dummy head rest)),
    ∃ b, eligible b ∧ s.honestSetup b ∧ s.Accurate b (δ + ε)

/-- §IV.D, Use member simulators on request projections and a core simulator on aligned statements. -/
def directOnRequests : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (s : Installation f a)
    (dummy : c.Message)
    (head : s.core.Simulator) (sim : (i : Fin f.count) → (s.members i).Simulator)
    (eligible : s.Simulator → Prop) (E : Cost) (δ : Fin f.count → Cost)
    (_hide : c.PublicHiding)
    (_core : ∀ k u (x : Statement f I) C v, possible c.setup u → s.aligned k x →
      coreRelation a k u (coreInput x C) v →
      distance (s.core.real u (coreInput x C) v) (s.core.simulated head u (coreInput x C)) ≤ E)
    (_members : ∀ i u (q : f.Request) C w, possible c.setup u → f.WellFormed q →
      f.localRelation u i (f.project q C i) w →
      distance ((s.members i).real u (f.project q C i) w)
        ((s.members i).simulated (sim i) u (f.project q C i)) ≤ δ i)
    (_admitSim : eligible (s.dummy dummy head (f.byMember s.members sim))),
    ∃ b, eligible b ∧ s.honestSetup b ∧ s.Accurate b (E + ∑ i, δ i)

/-- §IV.E, Charge new failures on earlier successes, for projections of well-formed extended requests. -/
def reliableOnRequests : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (d : Addition f) (s : Installation f a)
    (F δ : Cost) (_hf : F ≤ 1) (_hd : δ ≤ 1) (_old : s.Reliable F)
    (_extra : ∀ u (q : d.family.Request) C v, possible c.setup u → d.family.WellFormed q →
      let X := (d.atRequest q).question (d.prior q) C
      d.native.localRelation u (0 : Fin 1) X v → d.system.failure () u X v ≤ δ),
    (d.install s).Reliable (F + (1 - F) * δ)

/-- §IV.E, Keep the public simulator total and charge the added local error on request projections. -/
def accurateOnRequests : Prop :=
  ∀ {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
    {a : Authentication c.Message I L} (d : Addition f) (s : Installation f a)
    (permit : (d.install s).Simulator → Prop)
    (b : s.Simulator) (l : d.system.Simulator) (ε δ : Cost)
    (_eligible : permit (d.simulator s b l)) (_old : s.Accurate b ε)
    (_extra : ∀ u (q : d.family.Request) C v, possible c.setup u → d.family.WellFormed q →
      let X := (d.atRequest q).question (d.prior q) C
      d.native.localRelation u (0 : Fin 1) X v →
      distance (d.system.real u X v) (d.system.simulated l u X) ≤ δ),
    ∃ B, permit B ∧ (d.install s).Accurate B (ε + δ)

end CredProofs.Paper.Requests
