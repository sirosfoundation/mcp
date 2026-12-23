import CredProofs.Security.Holders.Charge

/-! §VII.D. When release is funded, the latent holder roster can be drawn first. The post-release cache replaces that roster. -/
namespace CredProofs.Security.Holders.Unseal
open OracleComp ENNReal Schemes Primitives

open Model Schemes.Multiple Schemes.Roster
open Lemmas.Probability.Expectation Lemmas.Probability.Distance
noncomputable section
variable {A W Q X : Type} {o : Oracle A W}
  (s : Service o) (p : Port s Q) (live : Access s) (b : Counts)
  (judge : Q → (Fin 4 → W) → Bool) (sim : s.Simulation)
open Batch Funding Pending
variable {Z : Type} (d : Draw s live) (δ : Cost) (F G : Kernel s p Z)
    (ih : Pending.next s p live b d δ F G) (z : State s p) (log : List s.Request) (k : Nat)
    (ok : clean s p live z) (run : z.journal.stopped = false)
open Update
variable (u : Fin p.holders) (h : s.Secret)
    (keyed : (z.accounts u).key = some h) (unused : (z.accounts u).cached = none)
    (room : (roster s (z.accounts u)).length ≤ b.corrupt - z.journal.corrupt)

def waiting (ys : List (Signed s)) :=
  pad s p live d z.accounts >>= fun v =>
    F (settle s p (stamp s p z log k v) u h (stamp s p z log k v).journal ys)

def via (xs : List (Item s)) :=
  pad s p live d z.accounts >>= fun v =>
    fill s live (stamp s p z log k v).journal xs >>= fun res =>
      F (finish s p (stamp s p z log k v) u h res)

theorem ready (ys : List (Signed s)) :
    via s p live d F z log k u h (saved s ys) = waiting s p live d F z log k u h ys := by
  simp only [via,filled,pure_bind,waiting]; rfl

include ok keyed unused room in
theorem commute :
    (pad s p live d z.accounts >>= fun v =>
        step s p (Middle.hybrid s live sim) b judge none (stamp s p z log k v) (.corrupt u) >>= F) =ᵈ
      (Sequence.sample s live d (roster s (z.accounts u)) >>= waiting s p live d F z log k u h) := by
  refine (Pending.pull s p live d z.accounts u _).trans ?_
  have E := Sequence.all s live d (z.accounts u) (ok u) (via s p live d F z log k u h)
  simp only [ready] at E
  refine EvalDistEq.trans ?_ E
  apply EvalDistEq.bind_congr_of_support
  intro t ht
  obtain ⟨ys,ro,len⟩ := Sequence.supported s live d _ (ok u) t ht
  rw [ro,ready]
  refine EvalDistEq.bind_right _ fun v => ?_
  let y := stamp s p z log k (Function.update v u {z.accounts u with live := t})
  have here : y.accounts u = {z.accounts u with live := t} := by
    simp [y,stamp]
  have okKey : (y.accounts u).key = some h := by rw [here]; exact keyed
  have empty : (y.accounts u).cached = none := by rw [here]; exact unused
  have available : (roster s (y.accounts u)).length ≤ b.corrupt - y.journal.corrupt := by
    rw [here,ro,saved,List.length_map,len]; exact room
  change (release s p (Middle.hybrid s live sim) b y u >>= F) =ᵈ _
  rw [Middle.same,granted s p live b y u h okKey empty available,here,ro,filled,map_pure,pure_bind]
  simp only [finish,settle,y,stamp,Function.update_idem]
  exact EvalDistEq.rfl

theorem closed (ys : List (Signed s)) (f : Banks s p → Law Z) :
    (pad s p live d (Function.update z.accounts u (sealed s h ys)) >>= f) =ᵈ
      (pad s p live d z.accounts >>= fun v => f (Function.update v u (sealed s h ys))) := by
  refine (Pending.update s p live d _ _ _ _).trans ?_
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const (load s live d (sealed s h ys).live) _)
  apply EvalDistEq.bind_congr_of_support
  intro t ht
  rw [Pending.empty s live d _ (fun _ => rfl) ht]
  exact EvalDistEq.rfl

include ih ok run in
theorem later (ys : List (Signed s)) :
    distance (waiting s p live d F z log k u h ys)
      (G (settle s p z u h (Charge.posted s z.journal ys) ys)) ≤
      ((b.corrupt - (z.journal.corrupt+ys.length) : Nat) : Cost)*δ := by
  let z' := (settle s p z u h (Charge.posted s z.journal ys) ys).2
  have safe : clean s p live z' :=
    Pending.put s p live ok u (a:=sealed s h ys) (by simp [inactive,sealed])
  have E := closed s p live d z u h ys (fun v =>
    F (.released h ys.reverse,stamp s p z' log k v))
  exact (distance_congr E.symm EvalDistEq.rfl).trans_le
    (ih (.released h ys.reverse) z' safe run log k)

end

end CredProofs.Security.Holders.Unseal
