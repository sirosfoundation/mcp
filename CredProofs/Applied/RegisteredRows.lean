import CredProofs.Applied.PsApplication
import CredProofs.Applied.BbsApplication
import CredProofs.Applied.KeyedApplication

/-! §VII.B–C, tab:three-cores. Each row fixes the issuer law, actual service, reader and reporter. Budgets include all funded attempts and all residual games are evaluated on their specified samples. -/
namespace CredProofs.Applied.RegisteredRows
open OracleComp ENNReal Schemes Primitives

open Model Security.Concrete Security.Concrete.Scalars Security.Concrete.WideWords
open Schemes.Honest
noncomputable section
variable {G N D S Z : Type} [AddCommGroup G] [Module Fr G] [DecidableEq G]
    [Fintype N] [Nonempty N]
section
variable {H T : Type} [AddCommGroup H] [Module Fr H] [AddCommGroup T] [Module Fr T]
open PublicServiceData

omit [DecidableEq G] in
theorem ps (s : PsPort.Config G H T N D) (b : Counts)
    (c : Controller (PsPort.inputs s) S Z b.post)
    (hb : s.bp ≠ 0) (hg : s.signBase ≠ 0) (hh : s.h ≠ 0)
    (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y) :
    PublicCase.guarantee (PsPort.inputs s) (PsApplication.data s) IssuerKeys.psKeys .ps b c :=
  PsApplication.sampled s b c hb hg hh cyc

theorem bbs (s : BbsPort.Config G H T N D) (b : Counts)
    (c : Controller (BbsPort.inputs s) S Z b.post)
    (hb : s.bp ≠ 0) (hy : s.Y 0 ≠ 0) (nd : ∀ y, s.e y s.bp = 0 → y = 0)
    (hh : s.h ≠ 0) (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y) :
    PublicCase.guarantee (BbsPort.inputs s)
      (BbsDraw.data s (BbsDisplay.live s) (BbsDisplay.sampler s)) (draw Frˣ) .bbs b c :=
  BbsApplication.afterDraw s _ b c hb hy nd hh cyc
end

open SharpFrame SharpGame SharpMounted
variable (s : Config G N D) (b : Counts) (c : Controller s S Z b.post)

theorem keyed
    (hu : s.U ≠ 0) (hh : s.H ≠ 0) (hb : s.h ≠ 0) (diff : s.U ≠ s.H)
    (gen : ∀ y : G, ∃ d : Fr, d • s.U = y) (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y) :
    let p : Profile := .keyed
    let prior := earlier s p b c (sampler s)
    let game := built s b c prior
    let x := installation s p b c (sampler s)
    let e := SharpGame.read s b c prior
    let sh := ReplayOrder.shuffle
    x.freshUnsupported p b ≤ game.unsupported ∧ game.unsupported ≤ game.miss e sh ∧
    game.miss e sh ≤ p.total b scalarOrder (Fintype.card N)
      ((ell : Cost)/Fintype.card Word) (x.residual e sh) (x.exposure p b scalarOrder) ∧
    x.exposure p b scalarOrder ≤ p.exposure b scalarOrder ∧ x.bounded p b ∧
    mean (game.trials sh) game.executions ≤ (p.executions b : Cost) ∧
    (∀ w, x.wins w ↔ x.event 0 w ∨ x.event 1 w ∨ x.event 2 w ∨ x.event 3 w ∨ x.event 4 w) ∧
    x.residual e sh ≤ x.split ∧
    game.miss e sh ≤ p.total b scalarOrder (Fintype.card N)
      ((ell : Cost)/Fintype.card Word) x.split (x.exposure p b scalarOrder) :=
  KeyedApplication.attribution s .keyed b c (Or.inl rfl) hu hh hb diff gen cyc

theorem multiple
    (hu : s.U ≠ 0) (hh : s.H ≠ 0) (hb : s.h ≠ 0) (diff : s.U ≠ s.H)
    (gen : ∀ y : G, ∃ d : Fr, d • s.U = y) (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y) :
    let p : Profile := .multiple
    let prior := earlier s p b c (sampler s)
    let game := built s b c prior
    let x := installation s p b c (sampler s)
    let e := SharpGame.read s b c prior
    let sh := ReplayOrder.shuffle
    x.freshUnsupported p b ≤ game.unsupported ∧ game.unsupported ≤ game.miss e sh ∧
    game.miss e sh ≤ p.total b scalarOrder (Fintype.card N)
      ((ell : Cost)/Fintype.card Word) (x.residual e sh) (x.exposure p b scalarOrder) ∧
    x.exposure p b scalarOrder ≤ p.exposure b scalarOrder ∧ x.bounded p b ∧
    mean (game.trials sh) game.executions ≤ (p.executions b : Cost) ∧
    (∀ w, x.wins w ↔ x.event 0 w ∨ x.event 1 w ∨ x.event 2 w ∨ x.event 3 w ∨ x.event 4 w) ∧
    x.residual e sh ≤ x.split ∧
    game.miss e sh ≤ p.total b scalarOrder (Fintype.card N)
      ((ell : Cost)/Fintype.card Word) x.split (x.exposure p b scalarOrder) :=
  KeyedApplication.attribution s .multiple b c (Or.inr rfl) hu hh hb diff gen cyc
end

end CredProofs.Applied.RegisteredRows

/-! §VII.C, App. D.E. A real holder already has the issued credentials.
The entire roster is returned as one reply or credit is insufficient and
nothing is released. Pending simulated credentials use Batch.granted. -/
namespace CredProofs.Applied.HolderRelease
open OracleComp Primitives Model Schemes Schemes.Multiple Security.Holders.Batch
noncomputable section
variable {A W Q : Type} {o : Oracle A W}
    (s : Service o) (p : Port s Q) (live : Access s) (b : Counts)
    (judge : Q → (Fin 4 → W) → Bool) (z : State s p) (u : Fin p.holders)
    (h : s.Secret) (xs : List (Signed s))

/-- The issued roster can be read from the account whenever every live
    cell already contains a credential. It contains each such cell and
    nothing else, including when there are no live cells. -/
theorem complete (ready : ∀ i q, (z.accounts u).live i ≠ some (q,none)) :
    ∃ ys : List (Signed s), roster s (z.accounts u) = saved s ys ∧
      ∀ i q sig, (i,q,sig) ∈ ys ↔ (z.accounts u).live i = some (q,some sig) := by
  let atSlot := fun i : Fin s.slots =>
    ((z.accounts u).live i).bind fun e => e.2.map fun d => (i,e.1,d)
  refine ⟨(List.finRange _).filterMap atSlot,?_,?_⟩
  · unfold roster saved
    generalize List.finRange s.slots = is
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [List.filterMap_cons,List.filterMap_cons]
      rcases e : (z.accounts u).live i with _|⟨q,_|sig⟩
      · simp [atSlot,e,ih]
      · exact False.elim (ready i q e)
      · simp [atSlot,e,ih]
  · intro i q sig
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨j,_,hj⟩
      simp only [atSlot,Option.bind_eq_some_iff,Option.map_eq_some_iff,Prod.mk.injEq] at hj
      obtain ⟨⟨q',opt⟩,e,s',hs,rfl,rfl,rfl⟩ := hj
      change opt = some s' at hs
      rw [hs] at e
      exact e
    · intro hi
      refine ⟨i,by simp,?_⟩
      simp [atSlot,hi]

/-- The list is the roster of that account, in slot order. No selection
    of a sublist is permitted, even when only part of the list would fit. -/
theorem atomic (key : (z.accounts u).key = some h)
    (fresh : (z.accounts u).cached = none)
    (issued : roster s (z.accounts u) = saved s xs) :
    step s p live b judge none z (.corrupt u) =
      if xs.length ≤ b.corrupt - z.journal.corrupt then
        pure (settle s p z u h z.journal xs)
      else pure (.unavailable,z) := by
  change release s p live b z u = _
  have len : (roster s (z.accounts u)).length = xs.length := by simp [issued,saved]
  split
  · rename_i room
    rw [granted s p live b z u h key fresh (len.le.trans room),issued,filled,map_pure]
    rfl
  · rename_i low
    exact denied s p live b z u h key fresh (by rw [len]; exact Nat.lt_of_not_ge low)

/-- The sealed account returns precisely the same secret and credential
    bundle on the next call, without an extra signing or entitlement row. -/
theorem again (key : (z.accounts u).key = some h)
    (fresh : (z.accounts u).cached = none)
    (issued : roster s (z.accounts u) = saved s xs)
    (room : xs.length ≤ b.corrupt - z.journal.corrupt) :
    (step s p live b judge none z (.corrupt u) >>= fun a =>
      step s p live b judge none a.2 (.corrupt u)) =
      pure (settle s p z u h z.journal xs) := by
  rw [atomic s p live b judge z u h xs key fresh issued,ite_eq_left room,pure_bind]
  let w := settle s p z u h z.journal xs
  refine cached s p live b w.2 u h ?_ xs.reverse ?_
  · simp [w,settle,sealed]
  · simp [w,settle,sealed]
end
end CredProofs.Applied.HolderRelease
