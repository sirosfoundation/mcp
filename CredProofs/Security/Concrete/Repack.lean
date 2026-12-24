import CredProofs.Schemes.Installation

/-! App. D.E. A controller is specified before the first-phase law and provider score are attached. Neither attachment changes the service program. -/
namespace CredProofs.Security.Concrete.Repack
open OracleComp ENNReal Schemes Primitives

open Model
noncomputable section
variable {A W : Type} {o : Oracle A W} {r : Replay A W o} (x : Installation r)
  (pre : Law (Phase A W r.Issuer r.State r.Row))
  (fees : Law (Receipt x.Key r.Row x.Out))
  (p : Profile) (b : Counts)

def pack : Installation ({r with first := pre} : Replay A W o) :=
  ⟨x.Key,x.Aux,x.Bare,x.Out,x.keys,x.base,x.registration,x.admission,x.showAt,x.row,
    x.depth,x.plan,x.port,x.controller,x.judge,x.halted,x.nonce,x.strip,x.released,
    x.request,x.notice,x.count,x.report,fees⟩

theorem single (k : x.Key) (sim : Option (x.service k).Simulation) (n : Nat)
    (j : (x.service k).Journal) (a : (x.service k).Strategy r.State n) :
    (pack x pre fees).single p b k sim n j a = x.single p b k sim n j a := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    conv_lhs => erw [Installation.single.eq_def (pack x pre fees) p b k sim (n+1) j a]
    conv_rhs => rw [Installation.single.eq_def x p b k sim (n+1) j a]
    have eq : (pack x pre fees).single p b k sim n = x.single p b k sim n :=
      funext fun _ => funext fun _ => ih _ _
    dsimp only
    simp only [eq]
    apply OracleComp.bind_congr_of_forall_mem_support
    rintro (v|⟨u,next⟩) _
    · rfl
    · cases u <;> rfl

theorem run (k : x.Key) (a : Option x.Aux) :
    (pack x pre fees).run p b k a = x.run p b k a := by
  unfold Installation.run
  by_cases h : p = Profile.multiple
  · rw [ite_eq_left h,ite_eq_left h]
    rfl
  · rw [ite_eq_right h,ite_eq_right h]
    erw [single x pre fees p b k (a.map (x.simulation k)) x.depth (x.service k).start (x.plan (x.publish k))]
    rfl

theorem prior :
    Prod.fst <$> (pack x pre fees).prior p b = Prod.fst <$> x.prior p b := by
  simp only [Installation.prior,Installation.eager,map_bind]
  apply OracleComp.bind_congr_of_forall_mem_support
  intro k _
  erw [run x pre fees p b k none]
  rfl

theorem provider (sh : W → Law (List W)) :
    ({x with provider := fees} : Installation r).switched p b sh = x.switched p b sh := by
  unfold Installation.switched
  apply OracleComp.bind_congr_of_forall_mem_support
  intro k _
  apply OracleComp.bind_congr_of_forall_mem_support
  rintro (_|⟨old,a⟩) _
  · rfl
  · have eq : ({x with provider := fees} : Installation r).run p b k (some a) =
        x.run p b k (some a) := run x r.first fees p b k (some a)
    dsimp only
    rw [eq]
    rfl

end

end CredProofs.Security.Concrete.Repack
