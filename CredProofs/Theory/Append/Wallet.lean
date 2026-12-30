import CredProofs.Theory.Append.Projection

/-! §IV.C,E. The projected wallet inserts one independent parameter only at
termination. Its cap, calls, refusals, hidden state and successful log survive. -/
namespace CredProofs.Theory.Append.Wallet
open OracleComp Model Model.Installation Primitives

theorem carry_law {Q R T X S : Type} (x : X) (step : S → Q → Law (R × S))
    (n : Nat) (st : S) (p : Law (Client Q R T n)) :
    interact step n st (Addition.carry x n <$> p) =
      (fun z => ((x,z.1),z.2)) <$> interact step n st p := by
  induction n generalizing st with
  | zero =>
    change Law T at p
    change ((fun a => (a,st)) <$> ((fun a : T => (x,a)) <$> (p : Law T))) =
      (fun z => ((x,z.1),z.2)) <$> ((fun a => (a,st)) <$> (p : Law T))
    simp only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
  | succ n ih =>
    rw [interact,interact]
    simp only [bind_map_left,map_bind]
    congr 1
    funext y
    rcases y with t | ⟨q,k⟩
    · simp only [Addition.carry,map_pure]
    · simp only [Addition.carry,map_bind,ih]

variable {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
  {a : Authentication c.Message I L} {s : Installation f a}
  (d : Addition f) (g : Early s)
  {T : Type} {cap : Nat} (w : (d.issued g).Wallet T cap)

theorem start_law :
    g.earlyRun (d.projectWallet g w) =ᵈ (do
      let x ← d.system.setup
      let y ← (d.issued g).earlyRun w
      return ((y.1.1,(x,y.1.2.1),y.1.2.2),y.2)) := by
  have act (i : I) (st : g.Secret) :
      interact (g.step i) cap st ((d.projectWallet g w).beginAt i) =
      (do let x ← d.system.setup
          let y ← interact ((d.issued g).step i) cap st (w.beginAt i)
          return ((x,y.1),y.2)) := by
    have distrib {Q R V S U : Type} (step : S → Q → Law (R × S)) (n : Nat) (u : S)
        (v : Law U) (k : U → Law (Client Q R V n)) :
        interact step n u (v >>= k) = (v >>= fun x => interact step n u (k x)) := by
      cases n with
      | zero =>
        change ((fun a => (a,u)) <$> (v >>= (k : U → Law V))) =
          v >>= (fun x => (fun a => (a,u)) <$> (k x : Law V))
        rw [map_bind]
      | succ n => simp only [interact,bind_assoc]
    unfold Addition.projectWallet
    rw [distrib]
    congr 1
    funext x
    have hh := carry_law x (g.step i) cap st (w.beginAt i)
    simp only [map_eq_bind_pure_comp,Function.comp_def] at hh
    exact hh
  simp only [Early.earlyRun,act,bind_assoc,pure_bind]
  exact EvalDistEq.bind_bind_swap a.generate d.system.setup (fun y x => do
    let r ← interact (g.step y.1) cap (y.2,[]) (w.beginAt y.1)
    return ((y.1,(x,r.1),← g.fresh),r.2.2))

theorem projectWalletLaw : Paper.Append.projectWalletLaw := by
  intro c I L N f a s d g T cap w e
  unfold sameLaw Addition.projectedRun
  refine EvalDistEq.trans ((Projection.old_first d s).bind_left _) ?_
  simp only [Early.run,map_bind,map_pure,bind_assoc,pure_bind]
  refine EvalDistEq.bind_right s.setup fun h => ?_
  refine EvalDistEq.trans ?_ ((start_law d g w).bind_left _).symm
  simp only [bind_assoc,pure_bind]
  exact EvalDistEq.rfl

end CredProofs.Theory.Append.Wallet
