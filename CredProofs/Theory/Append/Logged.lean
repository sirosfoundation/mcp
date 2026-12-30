import CredProofs.Theory.Append.Knowledge
import CredProofs.Theory.Append.Wallet
import CredProofs.Theory.Composition.Issuance

/-! §IV.E. Direct logged-recovery transfer. Only the scorer gets the private
log. Its projection to the earlier game includes the real reader's return. -/
namespace CredProofs.Theory.Append.Logged
open OracleComp Model Model.Installation Primitives Knowledge

variable {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
  {a : Authentication c.Message I L} {s : Installation f a}
  (d : Addition f) (g : Early s)
  {T : Type} {cap : Nat} (w : (d.issued g).Wallet T cap)
  (e : g.Extract (d.system.Parameter × T)) (r : d.New s ((d.issued g).Tape T))

abbrev Scored (T : Type) := (d.install s).Parameters × (d.issued g).Tape T ×
  List (Early.Vector c L) × Option (Evidence f a) × Option d.star.Witness

def scored : Law (Scored d g T) := do
  let h ← (d.install s).setup
  let y ← (d.issued g).earlyRun w
  return (h,y.1,y.2,← d.both s g.key (d.liftOld g e) r h y.1)

def original (z : Scored d g T) := (z.1,z.2.1,z.2.2.1,d.combine z.2.2.2)

def prior (z : Scored d g T) :=
  (d.keepSetup s z.1,(z.2.1.1,(z.1.2.2 0,z.2.1.2.1),z.2.1.2.2),z.2.2.1,z.2.2.2.1)

def forget (z : Scored d g T) : Trace d s ((d.issued g).Tape T) :=
  (z.1,z.2.1,z.2.2.2)

theorem scored_map {X : Type} (obs : Scored d g T → X) :
    obs <$> scored d g w e r = (do
      let h ← (d.install s).setup
      let y ← (d.issued g).earlyRun w
      let o ← d.both s g.key (d.liftOld g e) r h y.1
      return obs (h,y.1,y.2,o)) := by
  simp only [scored,map_bind,map_pure]

theorem original_law :
    (d.issued g).run w (d.reader s g.key (d.liftOld g e) r) =
      original d g <$> scored d g w e r := by
  erw [scored_map]
  simp only [Early.run,Addition.reader,original]
  congr 1
  funext h
  congr 1
  funext y
  erw [bind_map_left]

theorem earlier_law :
    g.run (d.projectWallet g w) e =ᵈ prior d g <$> scored d g w e r := by
  have law := Wallet.projectWalletLaw d g T cap w e
  unfold sameLaw at law
  have forgetPacket := law.map (fun x => (x.1,x.2.1,x.2.2.1,x.2.2.2.2))
  refine EvalDistEq.trans ?_ (forgetPacket.symm.trans ?_)
  · simp only [Early.run,map_bind,map_pure]
    exact EvalDistEq.rfl
  · erw [scored_map]
    simp only [Addition.projectedRun,map_eq_bind_pure_comp,Function.comp_def,Addition.both,
      bind_assoc,pure_bind]
    refine EvalDistEq.bind_right _ fun h => EvalDistEq.bind_right _ fun y => ?_
    refine EvalDistEq.bind_right _ fun o => ?_
    exact (EvalDistEq.bind_const _ _).symm

theorem public_law :
    trace d s g.key ((d.issued g).marginal w) (d.liftOld g e) r =
      forget d g <$> scored d g w e r := by
  erw [scored_map]
  simp only [trace,Early.marginal,forget,map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc,pure_bind]

theorem miss_le :
    (d.issued g).miss w (d.reader s g.key (d.liftOld g e) r) ≤
      g.miss (d.projectWallet g w) e +
      d.star.miss ((d.right s g.key).tape ((d.issued g).marginal w))
        ((d.right s g.key).writer ((d.issued g).writer w)) r +
      c.advantage (d.client s g.key ((d.issued g).marginal w) ((d.issued g).writer w)
        (d.liftOld g e) r) := by
  have hr := (marginals d s g.key ((d.issued g).marginal w) ((d.issued g).writer w)
    (d.liftOld g e) r).2
  have hl := earlier_law d g w e r
  unfold Early.miss Challenge.miss Commitment.advantage probability
  erw [original_law,prEvent_map,hl.prEvent_eq,prEvent_map,hr.prEvent_eq,prEvent_map,
      candidate_law,prEvent_map,public_law,prEvent_map,prEvent_map]
  refine le_trans ?_ ((prEvent_or_le _ _ _).trans (add_le_add (prEvent_or_le _ _ _) le_rfl))
  refine prEvent_mono _ _ _ fun z miss => ?_
  let packet := (d.issued g).writer w z.1 z.2.1
  have accepted : ((d.install s).openedTrial g.key).accepts z.1 packet := miss.1.2
  obtain ⟨prev,fresh⟩ := Projection.appendAcceptanceProjection d s g.key z.1 packet accepted
  let y := prior d g z
  have back : g.writer (d.projectWallet g w) y.1 y.2.1 = d.keepSubmission s packet := by
    change d.keepSubmission s ((d.issued g).writer w
      (d.expand s (d.keepSetup s z.1) (z.1.2.2 0)) z.2.1) = _
    rw [Projection.rebuild]
  by_cases old : succeeds (g.recovered (d.projectWallet g w) y.1 y.2.1 y.2.2.1) z.2.2.2.1
  · by_cases extra : succeeds (d.star.valid (z.1.2.2 0)
        (d.starSubmission s z.1 packet)) z.2.2.2.2
    · obtain ⟨l,hl',valid,mem⟩ := old
      obtain ⟨x,hx,good⟩ := extra
      rw [back] at valid
      have eq : z.2.2.2 = (some l,some x) := Prod.ext hl' hx
      rcases (Assembly.appendEvidenceOrConflict d s g.key z.1 packet l x accepted valid
        good).2.2 with ok | conflict
      · exact False.elim (miss.2 ⟨d.extend l x,congrArg d.combine eq,ok,mem⟩)
      · rw [← eq] at conflict
        exact Or.inr conflict
    · exact Or.inl (Or.inr ⟨fresh,extra⟩)
  · refine Or.inl (Or.inl ⟨?_,old⟩)
    change g.accepted (d.projectWallet g w) y.1 y.2.1
    unfold Early.accepted
    rw [back]
    exact ⟨miss.1.1,prev⟩

theorem appendIssuedRecovery : Paper.Append.appendIssuedRecovery := by
  intro c I L N f a s d g T cap w oldPermit permit E z binding e B pub admitted
    closed star bind
  obtain ⟨project,combine⟩ := closed E admitted
  obtain ⟨r,ir,br⟩ := star _ _ _ project
  obtain ⟨keep,client⟩ := combine r ir
  exact ⟨_,keep,Composition.Issuance.unsupported_le_miss (d.issued g) w _ pub,
    (miss_le d g w E r).trans (add_le_add (add_le_add le_rfl br) (bind _ client))⟩

end CredProofs.Theory.Append.Logged
