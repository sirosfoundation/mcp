import CredProofs.Theory.Append.Projection

/-! §IV.E. The same ordered installation realizes both honest Attachment laws. -/
namespace CredProofs.Theory.Append.Honest
open Model Model.Installation Primitives OracleComp

variable {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
  {a : Authentication c.Message I L} (d : Addition f) (s : Installation f a)
  (x : Statement d.family I) (w : Witness d.family a)

theorem proofOrder (h : s.Parameters) (v : d.system.Parameter) (ρ : Fin N → c.Coin) :
    let q := d.prior x.2
    let C := commitments h.1 x.2 w.messages ρ
    let p := d.atRequest x.2
    d.family.present (d.members s.members) (d.pack s.members h.2.2 v) h.1 (x.2,C)
      (familyWitness x.2 w ρ) =
    (do let z ← p.system.prove v h.1 (p.question q C) (p.evidence q w.messages ρ (w.auxiliary 0))
        let ys ← f.present s.members h.2.2 h.1 (q,C) (familyWitness q (d.before w) ρ)
        return Fin.cases (motive := fun i => Option (d.members s.members i).Proof) z ys) := by
  dsimp only
  unfold Family.present
  change independent (f.count + 1) _ = _
  rw [independent]
  rfl

theorem realLaw : (d.install s).real x w =ᵈ d.joinView s <$>
    (d.atRequest x.2).display s (x.1,d.prior x.2) (d.before w) (w.auxiliary 0) := by
  let out := fun h => do
    let y ← (d.install s).present h x w
    return (h,y)
  refine ((Projection.old_first d s).bind_left out).trans ?_
  simp only [out,present,atTape,Attachment.display,Addition.atRequest,map_bind,map_pure,bind_assoc,pure_bind]
  refine EvalDistEq.bind_right s.setup fun h => ?_
  refine EvalDistEq.bind_right d.system.setup fun v => ?_
  refine EvalDistEq.bind_right (c.tape N) fun ρ => ?_
  let q := d.prior x.2
  let C := commitments h.1 x.2 w.messages ρ
  let p := d.atRequest x.2
  refine EvalDistEq.bind_right (s.core.prove h.2.1 h.1 (coreInput (x.1,q) C) (coreWitness (d.before w) ρ)) fun z => ?_
  have eq := proofOrder d s x w h v ρ
  dsimp only at eq
  erw [eq]
  simp only [Addition.atRequest,Addition.install,Addition.expand,bind_assoc,pure_bind]
  exact EvalDistEq.bind_bind_swap
    (p.system.prove v h.1 (p.question q C) (p.evidence q w.messages ρ (w.auxiliary 0)))
    (f.present s.members h.2.2 h.1 (q,C) (familyWitness q (d.before w) ρ))
    (fun z₁ ys => pure (d.joinView s ((h,C,z,ys),v,z₁)))

theorem simLaw (b : s.Simulator) (l : d.system.Simulator) :
    (d.install s).simulated (d.simulator s b l) x =ᵈ d.joinView s <$>
      (d.atRequest x.2).simulate s (x.1,d.prior x.2) b l := by
  simp only [simulated,Addition.simulator,Attachment.simulate,Addition.atRequest,map_bind,map_pure,bind_assoc,pure_bind]
  exact EvalDistEq.rfl

theorem appendHonestCorrespondence : Paper.Append.appendHonestCorrespondence := by
  intro c I L N f a d s k x w b l ok
  obtain ⟨⟨reg,wf,ctx⟩,auth,disc,truth⟩ := ok
  refine ⟨⟨⟨reg,Projection.form d wf,ctx⟩,auth,disc,fun j => truth j.succ⟩,
    ⟨(wf.2.2.2 0).1,(wf.2.2.2 0).2,truth 0⟩,?_,realLaw d s x w,simLaw d s x b l⟩
  intro z
  constructor
  · rintro ⟨_,core,ver⟩
    exact ⟨⟨⟨reg,Projection.form d wf,ctx⟩,core,fun j => ver j.succ⟩,ver 0⟩
  · rintro ⟨⟨_,core,ver⟩,extra⟩
    refine ⟨⟨reg,wf,ctx⟩,core,?_⟩
    intro i
    change Fin (f.count + 1) at i
    cases i using Fin.cases with
    | zero => exact extra
    | succ j => exact ver j

end CredProofs.Theory.Append.Honest
