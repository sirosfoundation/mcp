import CredProofs.Applied.DateDomain.Setup
import CredProofs.Theory.Append.Projection

/-! P2.2. The projected writer knows both openings. If a reader can
justify ordinary order on the very same two commitments, it returns
a second value at one of the slots. No pointwise binding is assumed. -/
namespace CredProofs.DateDomain
open OracleComp ENNReal Primitives Model Installation
noncomputable section
variable {r : ℕ} [Fact r.Prime] {G : Type} [AddCommGroup G] [Module (ZMod r) G]


section Lower
variable {c : Commitment} {f : Family c 2 2} (ms : f.Members) {T : Type}
  (t : Law T) (p : (f.game ms).Writer T) (e : (f.game ms).Reader T)
  (pick : T → f.Witness → c.Opening × c.Opening)

def report : c.Client := fun u => do
  let y ← f.setup ms
  let v ← t
  return (← e (u,y) v).map (pick v)

theorem lower (acc : ∀ h v, (f.game ms).accepts h (p h v))
    (different : ∀ h v w, (f.game ms).valid h (p h v) w → c.conflict h.1 (pick v w)) :
    1 ≤ (f.game ms).miss t p e + c.advantage (report ms t e pick) := by
  let g := f.game ms
  let run : Law (g.Public × T × Option g.Witness) := do
    let h ← g.draw
    let v ← t
    return (h,v,← e h v)
  let showPair := fun z : g.Public × T × Option g.Witness =>
    (z.1.1,z.2.2.map (pick z.2.1))
  let showGame := fun z : g.Public × T × Option g.Witness =>
    (z.1,p z.1 z.2.1,z.2.2)
  have law : (do let u ← c.setup; return (u,← report ms t e pick u)) =
      showPair <$> run := by
    simp only [showPair,run,g,Family.game,report,bind_assoc,pure_bind,map_bind]
    apply OracleComp.bind_congr_of_forall_mem_support
    intro u _
    apply OracleComp.bind_congr_of_forall_mem_support
    intro y _
    apply OracleComp.bind_congr_of_forall_mem_support
    intro a _
    erw [bind_assoc,map_bind]
    apply OracleComp.bind_congr_of_forall_mem_support
    intro w _
    erw [pure_bind,map_pure]
  have trial : (f.game ms).run t p e = showGame <$> run := by
    simp only [Challenge.run,run,showGame,g,map_bind,map_pure]
  unfold Challenge.miss Commitment.advantage probability
  rw [law,trial,prEvent_map,prEvent_map]
  refine le_trans ?_ (prEvent_or_le _ _ _)
  apply le_of_eq
  symm
  apply (prEvent_eq_one_iff _ _).mpr
  intro z hz
  simp only [run,mem_support_bind_iff,mem_support_pure_iff] at hz
  obtain ⟨h,_,v,_,x,_,rfl⟩ := hz
  by_cases ok : succeeds (g.valid h (p h v)) x
  · obtain ⟨w,rfl,good⟩ := ok
    exact .inr ⟨_,rfl,different h v w good⟩
  · exact .inl ⟨acc h v,ok⟩

end Lower

namespace Plan
variable (s : Plan r G)

/-- Explicit opening tape. No oracle programming or search is used. -/
abbrev Tape := (Fin 2 → ZMod r) × s.span.Tape × s.limit.Tape

def tape : Law s.Tape := do
  return (← s.c.tape 2, ← s.span.coins, ← s.limit.coins)

def values (a b : ZMod r) : Fin 2 → ZMod r := ![a,b]

def points (u : G × G) (a b : ZMod r) (ρ : Fin 2 → ZMod r) : Fin 2 → G :=
  fun i => ped u (values a b i) (ρ i)

def submit (x : Provider s) (nonce : ℕ) (a b : ZMod r)
    (body : x.plus.Parameters → s.Tape → Option x.core.Proof) : x.plus.Writer s.Tape :=
  fun h v =>
    let C := points h.1 a b v.1
    let k : s.limit.Seed := h.2.2 (0 : Fin 2)
    let j : s.span.Seed := h.2.2 (1 : Fin 2)
    (((),s.request nonce),C,body h v,
      Fin.cases (motive := fun i => Option (x.plus.members i).Proof)
        (some (s.limit.send k h.1 C nonce (C 1) b (v.1 1) v.2.2))
        (fun _ => some (s.span.send j h.1 C nonce (C 1 - C 0) (b-a) (v.1 1 - v.1 0) v.2.1)))

/-- The order failure is semantic. Both exact openings are known, even to
a reader with the original prover tape. -/
theorem known (u : G × G) (ρ : Fin 2 → ZMod r) :
    (∀ i, points u (-1) 0 ρ i = s.c.commit u (values (-1) 0 i) (ρ i)) ∧
    ¬ (values (-1 : ZMod r) 0 0).val ≤ (values (-1 : ZMod r) 0 1).val :=
  ⟨fun _ => rfl,(wrapped s.span.pos s.span.fits).2⟩

def take (ρ : Fin 2 → ZMod r) (v σ : Fin 2 → ZMod r) : s.c.Opening × s.c.Opening :=
  if v 0 = -1 then ((0,ρ 1),(v 1,σ 1)) else ((-1,ρ 0),(v 0,σ 0))

theorem take_ok (u : G × G) (ρ v σ : Fin 2 → ZMod r)
    (ord : (v 0).val ≤ (v 1).val)
    (same : ∀ i, points u (-1) 0 ρ i = s.c.commit u (v i) (σ i)) :
    s.c.conflict u (s.take ρ v σ) := by
  unfold take
  split
  next h =>
    refine ⟨?_,same 1⟩
    change (0 : ZMod r) ≠ v 1
    intro he
    rw [h,← he] at ord
    exact (wrapped s.span.pos s.span.fits).2 ord
  next h => exact ⟨Ne.symm h,same 0⟩

end Plan
end
end CredProofs.DateDomain
