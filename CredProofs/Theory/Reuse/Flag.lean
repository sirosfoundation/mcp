import CredProofs.Theory.Reuse.Coins

/-! §VI.D. Privacy of a prior presentation can rely on a restriction of the authentication relation at every key. -/
namespace CredProofs.Theory.Reuse.Flag
open OracleComp ENNReal Model Model.Installation Primitives

open Model.Examples Lemmas.Probability.Distance Lemmas.Probability.Separated
abbrev f := singleton xorCommit (fun _ => True)
def q := question xorCommit (fun _ => True)
def stmt : Statement f Bool := (false,q)
def auth (b : Bool) := authentication xorCommit (fun _ v => b = true ∨ v = true)
def w (b : Bool) := witness xorCommit (fun _ => True) (fun _ v => true = true ∨ v = true) b
def previous := witness xorCommit (fun _ => True) (fun _ v => false = true ∨ v = true) true

theorem flip_law (b : Bool) (A : Type) (k : Bool → Law A) :
    (fair >>= fun x => k (b ^^ x)) =ᵈ (fair >>= k) := by
  intro event
  change probability _ event = probability _ event
  rw [Coins.average,Coins.average]
  cases b
  · rfl
  · rw [add_comm]
    rfl

theorem public_hiding : xorCommit.PublicHiding := by
  intro a b
  refine EvalDistEq.bind_right fair fun u => ?_
  exact (flip_law a _ (fun v => pure (u,v))).trans (flip_law b _ (fun v => pure (u,v))).symm

theorem fixed_private (b : Bool) : (flag b).corePrivate (fixedCore b) 0 :=
  fun _ _ _ _ _ _ _ => le_of_eq (distance_self _)

theorem required (k : Bool) (x : Statement f Bool) (v : Witness f (auth false))
    (ok : (flag false).eligible k x v) : v.messages 0 = true := by
  exact Or.resolve_left ok.2.1 (by decide)

def outcome (b u r : Bool) : (flag true).View :=
  ((u,(),fun _ => ()),(fun _ => r),some (),fun _ => some b)

def sample (b : Bool) : Law (flag true).View := do
  let u ← fair
  return outcome b u (← fair)

theorem honest (changed : Bool) (x : Statement f Bool) (v : Witness f (auth changed)) :
    (flag changed).real x v =ᵈ sample (v.messages 0) := by
  let row := fun ρ : Bool => Fin.cases (motive := fun _ : Fin 1 => Bool) ρ (fun i => Fin.elim0 i)
  let ans := Fin.cases (motive := fun _ : Fin 1 => Option Bool)
    (some (v.messages (f.selected x.2 (0 : Fin 1) (0 : Fin 1)))) (fun i => Fin.elim0 i)
  let C := fun (ρ : Bool) (i : Fin 1) => v.messages (x.2.positions i) ^^ row ρ i
  have he : ans = fun _ => some (v.messages 0) := by
    unfold ans
    rw (config := {transparency := .default}) [Coins.answer,show f.selected x.2 (0 : Fin 1) (0 : Fin 1) = 0 from Subsingleton.elim _ _]
    rfl
  have hc : C = fun ρ _ => v.messages 0 ^^ ρ := by
    funext ρ i
    fin_cases i
    unfold C
    rw (config := {transparency := .default}) [show x.2.positions 0 = 0 from Subsingleton.elim _ _]
    rfl
  change (fair >>= fun u => fair >>= fun ρ => pure
     ((u,(),fun _ => ()),C ρ,some (),ans) : Law (flag true).View) =ᵈ _
  rw [he,hc]
  exact EvalDistEq.bind_right fair fun u =>
    flip_law (v.messages 0) _ (fun r => pure (outcome (v.messages 0) u r))

theorem dummy_law (x : Statement f Bool) : (flag false).simulated oldSim x =ᵈ sample true := by
  let row := fun ρ : Bool => Fin.cases (motive := fun _ : Fin 1 => Bool) ρ (fun i => Fin.elim0 i)
  have he : row = fun ρ _ => ρ := by
    funext ρ i
    fin_cases i
    rfl
  change (fair >>= fun u => fair >>= fun ρ => pure
    ((u,(),fun _ => ()),(fun i => false ^^ row ρ i),some (),fun _ => some true)
      : Law (flag true).View) =ᵈ _
  rw [he]
  exact EvalDistEq.bind_right fair fun u => flip_law false _ (fun r => pure (outcome true u r))

theorem prior : (flag false).Accurate oldSim 0 := by
  intro k x v ok
  have h := honest false x v
  rw [required k x v ok] at h
  rw (config := {transparency := .default}) [distance_congr h (dummy_law x),distance_self]

theorem visible (b : Bool) (test : (flag true).View → Prop)
    (h : ∀ u r, test (outcome b u r) ↔ b = false) :
    probability (sample b) test = if b = false then 1 else 0 := by
  classical
  unfold sample
  rw [Coins.average,Coins.average,Coins.average]
  simp only [probability, prEvent_pure,h, ENNReal.add_div, ENNReal.add_halves]

theorem gap : distance ((flag true).real stmt (w false)) ((flag true).real stmt (w true)) = 1 := by
  rw [distance_congr (honest true stmt (w false)) (honest true stmt (w true))]
  have test (b u r : Bool) : (outcome b u r).2.2.2 (0 : Fin 1) = some false ↔ b = false :=
    ⟨fun h => Option.some.inj h,fun h => congrArg some h⟩
  exact extreme (sample false) (sample true) (fun z => z.2.2.2 (0 : Fin 1) = some false)
    (visible false _ (test false)) (visible true _ (test true))

theorem retained (k i : Bool) (v : Witness f (auth false)) (ok : (flag false).eligible k (i,q) v) :
    distance ((flag true).retain <$> (flag true).real stmt (w false))
      ((flag false).retain <$> (flag false).real (i,q) v) = 1 := by
  have before := honest false (i,q) v
  rw [required k _ v ok] at before
  rw (config := {transparency := .default}) [distance_congr ((honest true stmt (w false)).map (flag true).retain)
    (before.map (flag false).retain)]
  apply extreme _ _ (fun z => z.2.2.2 (0 : Fin 1) = some false)
  · unfold probability
    rw [prEvent_map]
    exact visible false _ (fun _ _ => iff_of_true rfl rfl)
  · unfold probability
    rw (config := {transparency := .default}) [prEvent_map]
    exact visible true _ (fun _ _ => ⟨fun h => Option.some.inj h,fun h => congrArg some h⟩)

theorem separation : Paper.«Prop».flag := by
  refine ⟨public_hiding,prior,fixed_private false,fixed_private true,fun k i v => required k (i,q) v,
    ⟨previous,?_⟩,?_,gap,retained,?_⟩
  · exact ⟨⟨rfl,Coins.wellformed _,trivial⟩,Or.inr rfl,by simp [question],fun _ => trivial⟩
  · exact fun b => ⟨⟨rfl,Coins.wellformed _,trivial⟩,Or.inl rfl,by simp [question],fun _ => trivial⟩
  · exact fun b => worst (fun v => (flag true).real stmt (w v)) gap
      ((flag true).simulated b stmt)

end CredProofs.Theory.Reuse.Flag
