import CredProofs.Theory.Oracle.Extension.Transfer
import CredProofs.Theory.Reuse.Coins

/-! A zero-query client with one recorded unit and uniform Boolean replies.
The retained role checks just false in the extension. The old role accepts
both words. All address, nonce, scoring and compatibility data agree. -/
namespace CredProofs.ReplayExtension.Example
open OracleComp ENNReal Primitives Model
open scoped Classical
noncomputable section

abbrev A := Fin 2
def o : Oracle A Bool := ⟨inferInstance,Model.Examples.fair⟩
def init : Phase A Bool Unit Unit Unit := ⟨(),(),fun _ => none,[()]⟩
def d : Program A Bool Unit Unit Unit Unit Unit 0 :=
  ⟨fun _ _ _ => pure (), fun _ _ _ _ i => Fin.elim0 i,fun _ _ _ _ _ => ()⟩
def f : Protocol A Bool Unit Unit Unit Unit Unit 2 :=
  ⟨fun _ _ => True, fun _ => id,fun _ => (),fun _ _ _ => True,
    fun _ _ i w => i = 0 → w = false,fun _ u v => u ≠ v,fun _ _ _ _ => True,fun _ _ => ()⟩
def g : Protocol A Bool Unit Unit Unit Unit Unit 1 :=
  ⟨fun _ _ => True, fun _ i => i.castSucc,fun _ => (),fun _ _ _ => True,
    fun _ _ _ _ => True,fun _ u v => u ≠ v,fun _ _ _ _ => True,fun _ _ => ()⟩

/-- Transparent spelling for the finite calculations. Checked by reflexivity. -/
abbrev fixed {m : ℕ} (f : Protocol A Bool Unit Unit Unit Unit Unit m)
    (d : Program A Bool Unit Unit Unit Unit Unit 0) : Replay A Bool o where
  Issuer := Unit
  Row := Unit
  State := Unit
  Nonce := Unit
  Tape := Unit
  Packet := Unit
  Local := A ⊕ Unit
  Evidence := Unit
  M := m
  q := 0
  first := pure init
  issued := f.issued
  fresh := pure ()
  coins := d.coins
  ask := d.query
  submit := d.send
  address := f.key
  announced p i := .inl (f.key p i)
  transcript p _ := .inr p
  binds n p _ := f.session p = n
  structureOK := f.mandatory
  verify := f.check
  compatible := f.compatible
  explains := f.explains


abbrev X := fixed f d
abbrev Y := fixed g (project id d)
theorem same : X = game f d (pure init) (pure ()) o ∧
    Y = game g (project id d) (pure init) (pure ()) o := ⟨rfl,rfl⟩
abbrev x : X.Context := (init,(),())
def sh (b : Bool) : Law (List Bool) := pure [!b]
def link (_ _ : Unit) : Prop := False
def logGate (_ : Unit) (rs : List Unit) (r : Unit) : Prop := r ∈ rs

theorem uniform : o.Uniform := by
  constructor
  · simp
  intro b
  rw [Fintype.card_bool,Nat.cast_ofNat]
  exact Theory.Reuse.Coins.fair_at b

theorem order : Replay.randomOrder sh := by
  intro w
  have eq (b : Bool) : b ≠ w ↔ b = !w := by cases b <;> cases w <;> decide
  simp only [sh,possible,mem_support_pure_iff]
  constructor
  · intro l
    constructor
    · rintro rfl
      simp [eq]
    · rintro ⟨nd,h⟩
      have sub : ∀ b ∈ l, b = !w := fun b m => (eq b).mp ((h b).mp m)
      cases l with
      | nil => simpa using (h (!w)).mpr (by simp)
      | cons a t =>
        have e := sub a (by simp)
        subst a
        cases t with
        | nil => rfl
        | cons b t =>
          have e := sub b (by simp)
          subst b
          simp at nd
  · rintro _ _ rfl rfl
    rfl

theorem changed :
    (∀ p (i : Fin 1), g.key (id p) i = f.key p i.castSucc) ∧
    (∀ p, g.session (id p) = f.session p) ∧
    (∀ k n p, f.mandatory k n p → g.mandatory k n (id p)) ∧
    (∀ (i : Fin 1) w v, f.compatible i.castSucc w v ↔ g.compatible i w v) ∧
    (∀ k p (i : Fin 1) w, f.check k p i.castSucc w → g.check k (id p) i w) ∧
    Attaches f g id link ∧ ¬ Retains f g id := by
  refine ⟨fun _ _ => rfl,fun _ => rfl,fun _ _ _ => id,fun _ _ _ => Iff.rfl,
    fun _ _ _ _ _ => trivial,fun _ _ _ _ _ _ => Or.inl trivial,?_⟩
  intro h
  have t := (h.test () () 0 true).mp trivial
  exact Bool.noConfusion (t rfl)

theorem atX (w : Fin 2 → Bool) (i : Fin 2) : (X.run x w).2.2 i = some (w i) := by
  fin_cases i <;> rfl
theorem atY (w : Fin 1 → Bool) : (Y.run x w).2.2 0 = some (w 0) := by rfl

theorem locX (w : Fin 2 → Bool) (i : Fin 2) : X.location (X.run x w) i = some i := by
  have h (j : Fin 2) : (X.run x w).2.1 j = some j := by fin_cases j <;> rfl
  have eq : X.address (X.run x w).1 i = i := rfl
  have ls : List.finRange (X.q+X.M) = [(0:Fin 2),(1:Fin 2)] := rfl
  unfold Replay.location
  rw [ls]
  rw [eq]
  fin_cases i <;> simp [h]

theorem locY (w : Fin 1 → Bool) : Y.location (Y.run x w) (0 : Fin 1) = some (0 : Fin 1) := by
  have ls : List.finRange (Y.q+Y.M) = [(0:Fin 1)] := rfl
  have h : (Y.run x w).2.1 (0:Fin 1) = some (Y.address (Y.run x w).1 (0:Fin 1)) := rfl
  unfold Replay.location
  rw [ls]
  simp [h]

theorem checked (w : Fin 2 → Bool) (i : Fin 2) :
    X.checked x (X.run x w) i ↔ (i = 0 → w i = false) := by
  change (() = () ∧ succeeds (fun b => i = 0 → b = false) ((X.run x w).2.2 i)) ↔ _
  simp [atX,succeeds]

theorem accepts (w : Fin 2 → Bool) : X.accepts x (X.run x w) ↔ w 0 = false :=
  ⟨fun h => (checked w 0).mp (h.2 (0 : Fin 2)) rfl,fun h => ⟨trivial,fun i =>
    (checked w i).mpr (fun e => e.symm ▸ h)⟩⟩
theorem prior (w : Fin 1 → Bool) : Y.accepts x (Y.run x w) := by
  refine ⟨trivial,?_⟩
  intro i
  change Fin 1 at i
  have e : i = (0 : Fin 1) := Subsingleton.elim _ _
  subst i
  exact ⟨rfl,w 0,atY w,trivial⟩

theorem projection (w : Fin 2 → Bool) :
    X.accepts x (X.run x w) → Y.accepts x (Y.run x (cut w)) := fun _ => prior _

theorem empty (a : A) : init.table a = none := rfl

theorem first (w : Fin 2 → Bool) (hw : w 0 = false) :
    X.find sh x w (0 : Fin 2) = pure (none,1) := by
  have bad : ¬ X.checked x (X.run x (Function.update w (0 : Fin 2) (!w 0))) (0:Fin 2) := by
    rw [checked,Function.update_self,hw]
    simp
  unfold Replay.find
  simp only [accepts,hw,not_true_eq_false,↓reduceIte,empty,ne_eq,locX,sh,pure_bind]
  erw [Replay.search, ite_eq_right (fun h => bad (by simpa only [hw] using h.2)),Replay.search]

theorem another (w : Fin 2 → Bool) (hw : w 0 = false) :
    X.find sh x w (1:Fin 2) =
      pure (some (X.run x (Function.update w (1:Fin 2) (!w 1))),1) := by
  have ok : X.checked x (X.run x (Function.update w (1:Fin 2) (!w 1))) (1:Fin 2) := by
    rw [checked]
    simp
  have alt : X.compatible (1:Fin 2) (w 1) (!w 1) := by change w 1 ≠ !w 1; simp
  unfold Replay.find
  simp only [accepts,hw,not_true_eq_false,↓reduceIte,empty,ne_eq,locX,sh,pure_bind]
  erw [Replay.search, ite_eq_left ⟨locX _ _,ok⟩, ite_eq_left alt]

theorem early (w : Fin 1 → Bool) :
    Y.find sh x w (0:Fin 1) =
      pure (some (Y.run x (Function.update w (0:Fin 1) (!w 0))),1) := by
  have alt : Y.compatible (0:Fin 1) (w 0) (!w 0) := by change w 0 ≠ !w 0; simp
  unfold Replay.find
  simp only [prior,not_true_eq_false,↓reduceIte,empty,ne_eq,locY,sh,pure_bind]
  erw [Replay.search, ite_eq_left ⟨locY _,(prior _).2 _⟩, ite_eq_left alt]

end
end CredProofs.ReplayExtension.Example
