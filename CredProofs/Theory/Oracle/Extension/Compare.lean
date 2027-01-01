import CredProofs.Theory.Oracle.Extension.Law

/-! Unconditional comparison. No matching of replay searches on a rejected extended centre. -/
namespace CredProofs.ReplayExtension
open OracleComp ENNReal Primitives Model
open scoped Classical
noncomputable section

variable {A W I R S T N P Q E F : Type} {q m : Nat}

variable (f : Protocol A W I R N P E (m+1)) (g : Protocol A W I R N Q F m) (π : P → Q)
  (d : Program A W I S T N P q) (pre : Law (Phase A W I S R)) (nonce : Law N)
  (o : Oracle A W)
local notation "big" => (game f d pre nonce o)
local notation "small" => (game g (project π d) pre nonce o)

open Lemmas.Probability.Expectation Lemmas.Probability.Bind

theorem means {X Y : Type} (p : Law X) (r : Law Y) (u : X → Y) (eq : u <$> p =ᵈ r)
    (a : X → Cost) (b : Y → Cost) (le : ∀ x, a x ≤ b (u x)) :
    mean p a ≤ mean r b := by
  have t : mean (u <$> p) b = mean r b := by
    unfold mean probability
    exact tsum_congr fun y => congrArg (· * b y) (eq.prEvent_eq (· = y))
  rw [← t,under_map]
  exact monotone _ _ _ fun x _ => le x

variable (sh : W → Law (List W))

/-- The earlier test may see the entire original private phase for scoring.
The algorithm supplying the opening has no such argument. -/
def projectedBad (bad : (small).Context → Q → (Fin m → Option Q) → Prop)
    (z : (big).Trial) : Prop :=
  (big).accepts z.1.1 z.1.2 ∧ bad z.1.1 (π z.1.2.1) (earlier f π d pre nonce o z)

def originalBad (bad : (small).Context → Q → (Fin m → Option Q) → Prop)
    (z : (small).Trial) : Prop :=
  (small).accepts z.1.1 z.1.2 ∧
    bad z.1.1 z.1.2.1 (peers g (project π d) pre nonce o z.1.2 z.2)

theorem comparison (h : Retains f g π)
    (bad : (small).Context → Q → (Fin m → Option Q) → Prop) :
    probability ((big).trials sh) (projectedBad f g π d pre nonce o bad) ≤
      probability ((small).trials sh) (originalBad g π d pre nonce o bad) := by
  unfold Replay.trials
  rw [bind_probability,bind_probability]
  refine monotone _ _ _ fun x _ => ?_
  rw [bind_probability,bind_probability]
  refine means _ _ cut (replies_prefix (q+m) o.fresh) _ _ fun w => ?_
  simp only [probability,bind_pure_comp,prEvent_map]
  by_cases a : (big).accepts x ((big).run x w)
  · have l := run f g π d pre nonce o h x w
    have t := accepts f g π d pre nonce o h x l a
    have eq := (peerLaw f g π d pre nonce o h sh x w a).prEvent_eq (bad x (π ((big).run x w).1))
    erw [prEvent_map,prEvent_map] at eq
    refine le_trans ?_ (le_trans eq.le ?_)
    · exact prob_mono _ fun _ _ yes => yes.2
    · refine prob_mono _ fun z _ yes => ⟨t,?_⟩
      change bad x ((small).run x (cut w)).1 _
      erw [l.1]
      exact yes
  · refine le_trans (le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ ?_)) zero_le
    intro z _ fail
    exact a fail.1

def logged (x : (small).Context) (p : Q) (v : Fin m → Option Q) : Prop :=
  succeeds (fun r => ∃ m ∈ x.1.entitled, g.explains x.1.issuer m p r) (assemble g p v)

def retained (z : (big).Trial) : Prop :=
  logged g π d pre nonce o z.1.1 (π z.1.2.1) (earlier f π d pre nonce o z)

theorem earlierMiss (h : Retains f g π) (iss loc : I → List R → Q → F → Prop) :
    probability ((big).trials sh) (fun z => (big).accepts z.1.1 z.1.2 ∧ ¬retained f g π d pre nonce o z) ≤
    (small).miss (reader g (project π d) pre nonce o iss loc) sh :=
  comparison f g π d pre nonce o sh h (fun x p v => ¬logged g π d pre nonce o x p v)

end
end CredProofs.ReplayExtension
