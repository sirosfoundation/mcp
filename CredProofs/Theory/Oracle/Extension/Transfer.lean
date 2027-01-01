import CredProofs.Theory.Oracle.Extension.Compare

/-! Lift the earlier return on exactly the same record. The local attachment
condition is pointwise and does not mention a probability, log or simulator. -/
namespace CredProofs.ReplayExtension
open OracleComp ENNReal Primitives Model
open scoped Classical
noncomputable section
variable {A W I R S T N P Q E F : Type} {q m : Nat}

open Lemmas.Probability.Bind

/-- Require agreement of the *actual* extracted evidence. A link event
must be testable on the extended packet and returned evidence. -/
def Attaches (f : Protocol A W I R N P E (m+1)) (g : Protocol A W I R N Q F m)
    (π : P → Q) (link : P → E → Prop) : Prop :=
  ∀ k p (v : Fin (m+1) → P) row,
    g.explains k row (π p) (g.extract (π p) (fun i => π (v i.castSucc))) →
    beside f k p (Fin.last m) (v (Fin.last m)) →
    f.explains k row p (f.extract p v) ∨ link p (f.extract p v)

def score (f : Protocol A W I R N P E m) (gate : R → Prop) (k : I) (p : P)
    (v : Fin m → Option P) : Prop :=
  succeeds (fun r => ∃ a, gate a ∧ f.explains k a p r) (assemble f p v)

def failure (f : Protocol A W I R N P E m) (d : Program A W I S T N P q)
    (pre : Law (Phase A W I S R)) (nonce : Law N) (o : Oracle A W)
    (gate : I → List R → R → Prop) (z : (game f d pre nonce o).Trial) : Prop :=
  (game f d pre nonce o).accepts z.1.1 z.1.2 ∧
  ¬ score f (gate z.1.1.1.issuer z.1.1.1.entitled) z.1.1.1.issuer z.1.2.1
    (peers f d pre nonce o z.1.2 z.2)

variable (f : Protocol A W I R N P E (m+1)) (g : Protocol A W I R N Q F m) (π : P → Q)
  (d : Program A W I S T N P q) (pre : Law (Phase A W I S R)) (nonce : Law N)
  (o : Oracle A W)
local notation "big" => (game f d pre nonce o)
local notation "small" => (game g (project π d) pre nonce o)


variable (link : P → E → Prop)

def lost (z : (big).Trial) : Prop :=
  (big).accepts z.1.1 z.1.2 ∧
  ¬ succeeds ((big).partner z.1.1 z.1.2 (Fin.last m)) (z.2 (Fin.last m)).1

def clash (z : (big).Trial) : Prop :=
  (big).accepts z.1.1 z.1.2 ∧ succeeds (link z.1.2.1) (compute f d pre nonce o z.1.2 z.2)

theorem promote (join : Attaches f g π link) (gate : R → Prop) (k : I) (p : P)
    (v : Fin (m+1) → Option P)
    (old : score g gate k (π p) (fun i => (v i.castSucc).map π))
    (ok : ∃ t, v (Fin.last m) = some t ∧ beside f k p (Fin.last m) t) :
    score f gate k p v ∨ succeeds (link p) (assemble f p v) := by
  obtain ⟨t,tv,good⟩ := ok
  obtain ⟨r,old,l,hl,earlier⟩ := old
  have avail : ∀ i : Fin m, ((v i.castSucc).map π).isSome := by
    unfold assemble at old
    split at old
    · assumption
    · contradiction
  have has : ∀ i, (v i).isSome := by
    intro i
    cases i using Fin.lastCases with
    | last => exact Option.isSome_iff_exists.mpr ⟨t,tv⟩
    | cast j => simpa only [Option.isSome_map] using avail j
  let a := fun i => (v i).get (has i)
  have va : v = fun i => some (a i) := funext fun i => (Option.some_get (has i)).symm
  have atLast := Option.some.inj ((congrFun va (Fin.last m)).symm.trans tv)
  have project : (fun i : Fin m => (v i.castSucc).map π) =
      fun i => some (π (a i.castSucc)) := by rw [va]; rfl
  rw [project,all] at old
  cases old
  rw [← atLast] at good
  unfold score
  rw [va,all]
  rcases join k p a l earlier good with yes|bad
  · exact Or.inl ⟨_,rfl,l,hl,yes⟩
  · exact Or.inr ⟨_,rfl,bad⟩

variable (sh : W → Law (List W))

/-- The gate can require membership in the pre-existing private log or
ignore that log entirely. Both probabilities are unconditional. -/
theorem transfer (h : Retains f g π) (join : Attaches f g π link)
    (gate : I → List R → R → Prop) :
    probability ((big).trials sh) (failure f d pre nonce o gate) ≤
      probability ((small).trials sh) (failure g (project π d) pre nonce o gate) +
      probability ((big).trials sh) (lost f d pre nonce o) +
      probability ((big).trials sh) (clash f d pre nonce o link) := by
  let test := fun (x : (small).Context) p v =>
    ¬ score g (gate x.1.issuer x.1.entitled) x.1.issuer p v
  have incl (z : (big).Trial) (miss : failure f d pre nonce o gate z) :
      (projectedBad f g π d pre nonce o test z ∨ lost f d pre nonce o z) ∨
      clash f d pre nonce o link z := by
    by_cases ok : succeeds ((big).partner z.1.1 z.1.2 (Fin.last m)) (z.2 (Fin.last m)).1
    · by_cases bad : test z.1.1 (π z.1.2.1) (earlier f π d pre nonce o z)
      · exact Or.inl (Or.inl ⟨miss.1,bad⟩)
      have found := picked f d pre nonce o z _ ok
      exact Or.inr ⟨miss.1,(promote f g π link join _ _ _ _ (not_not.mp bad) found).resolve_left miss.2⟩
    · exact Or.inl (Or.inr ⟨miss.1,ok⟩)
  refine (prob_mono _ (fun z _ fail => incl z fail)).trans ?_
  refine (prEvent_or_le _ _ _).trans (add_le_add ?_ le_rfl)
  exact (prEvent_or_le _ _ _).trans
    (add_le_add (comparison f g π d pre nonce o sh h test) le_rfl)

/-- The only prior term is the miss of the projected prover on the same log. -/
theorem loggedTransfer (h : Retains f g π) (join : Attaches f g π link)
    (a b : I → List R → P → E → Prop) (c l : I → List R → Q → F → Prop) :
    (big).miss (reader f d pre nonce o a b) sh ≤
      (small).miss (reader g (project π d) pre nonce o c l) sh +
      probability ((big).trials sh) (lost f d pre nonce o) +
      probability ((big).trials sh) (clash f d pre nonce o link) :=
  transfer f g π d pre nonce o link sh h join (fun _ log row => row ∈ log)

/-- Direct reuse of earlier opening recovery. Neither side scores membership. -/
theorem openingTransfer (h : Retains f g π) (join : Attaches f g π link) :
    probability ((big).trials sh) (failure f d pre nonce o (fun _ _ _ => True)) ≤
      probability ((small).trials sh) (failure g (project π d) pre nonce o (fun _ _ _ => True)) +
      probability ((big).trials sh) (lost f d pre nonce o) +
      probability ((big).trials sh) (clash f d pre nonce o link) :=
  transfer f g π d pre nonce o link sh h join (fun _ _ _ => True)

/-- Apply a class theorem to the projected client at its actual q positions.
Eligibility is independent of the structural and probabilistic comparison. -/
theorem atBudget (h : Retains f g π) (join : Attaches f g π link)
    (gate : I → List R → R → Prop) (permit : Program A W I S T N Q q → Prop)
    (bound : Program A W I S T N Q q → Cost)
    (admitted : permit (project π d))
    (prior : ∀ e, permit e →
      probability ((game g e pre nonce o).trials sh) (failure g e pre nonce o gate) ≤ bound e) :
    probability ((big).trials sh) (failure f d pre nonce o gate) ≤
      bound (project π d) + probability ((big).trials sh) (lost f d pre nonce o) +
      probability ((big).trials sh) (clash f d pre nonce o link) :=
  (transfer f g π d pre nonce o link sh h join gate).trans
    (add_le_add (add_le_add (prior _ admitted) le_rfl) le_rfl)

end
end CredProofs.ReplayExtension
