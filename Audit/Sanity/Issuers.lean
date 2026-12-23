import Mathlib.Algebra.Field.ZMod
import Audit.Sanity.Support
open CredProofs CredProofs.Paper CredProofs.Schemes OracleComp
noncomputable section
namespace Sanity.Draw
set_option maxHeartbeats 1500000

instance threePrime : Fact (Nat.Prime 3) := ⟨by decide⟩
abbrev K := ZMod 3
def fieldDraw : Law K := ProbComp.uniformFin 2
theorem equalAtoms : uniform fieldDraw := by
  intro i
  let j : Fin 3 := i
  change probability (ProbComp.uniformFin 2) (· = j) = (↑(3:Nat) : Cost)⁻¹
  unfold probability
  rw [ProbComp.prEvent_uniformFin]
  simp [Finset.filter_eq']
  norm_num

def m (v : K) : Fin 6 → K := ![0,1,1,v,0,0]
def aux : BBS.Auxiliary K K where
  vector := m <$> fieldDraw
  admitted z := z 1 = 1 ∧ z 2 = 1
  numerator _ := 1
  sign z := BBS.draw fieldDraw (fun _ => 1) 1 z

theorem two (z : Fin 6 → K) : probability (aux.sign z) (· = none) = 2/3 := by
  change probability ((fun e : Fin 3 => BBS.response (fun _ => (1 : K)) (1 : K) e z)
      <$> ProbComp.uniformFin 2) (· = none) = _
  unfold probability
  rw [prEvent_map,ProbComp.prEvent_uniformFin]
  have E : (fun e : Fin 3 => BBS.response (fun _ => (1 : K)) (1 : K) (e : K) z = none)
      = (fun e => e = 0 ∨ e = 2) := by
    funext e
    apply propext
    change BBS.response (F := K) (fun _ => (1 : K)) 1 (e : K) (m 0) = none ↔ _
    fin_cases e <;> decide
  simp only [E]
  have hc : ((Finset.univ : Finset (Fin 3)).filter (fun e => e = 0 ∨ e = 2)).card = 2 := by decide
  norm_num [hc]

theorem ok : aux.eligible 3 := by
  refine ⟨?_,fun z _ => le_of_eq (two z),?_⟩
  · intro z hz
    change z ∈ support (m <$> fieldDraw) at hz
    rw [support_map] at hz
    obtain ⟨u,_,rfl⟩ := hz
    exact ⟨⟨rfl,rfl⟩,one_ne_zero⟩
  · intro z
    change probability (m <$> fieldDraw) (· = z) ≤ _
    unfold probability
    rw [prEvent_map]
    have h := equalAtoms (z 3)
    change probability fieldDraw (· = z 3) = (↑(3:Nat) : Cost)⁻¹ at h
    rw [← h]
    apply prEvent_mono
    intro i hi
    exact congrFun hi (3 : Fin 6)

-- POS Issuers.auxiliary
example : premises% (fun h : Issuers.auxiliary => h 3 aux (pure (some (m 2)))) :=
  ⟨by decide,ok,trivial⟩

-- POS Issuers.bbsRefusal
example : instance% (fun h : Issuers.bbsRefusal => h fieldDraw (fun _ => (1 : K)) 1 (m 1)) :=
  ⟨equalAtoms,one_ne_zero,one_ne_zero,two _⟩

-- POS Issuers.keyedRefusal
example : premises% (fun h : Issuers.keyedRefusal =>
    h fieldDraw (0 : K) (fun _ => 0) 1 1 (m 1)) := by
  refine ⟨equalAtoms,one_ne_zero,one_ne_zero,?_,trivial⟩
  simp [Keyed.numerator]

-- POS Issuers.roster
example : instance% (fun h : Issuers.roster =>
    h (Roster.Account.mk (n := 0) (some true) (Sig := Unit) none Fin.elim0) 0 true) := by
  simp [Roster.drain]

example : (Roster.drain (Roster.Account.mk (n := 1) (some true) none
    (fun _ => some ())) 0).1 = none := by decide

theorem existsUniform {X : Type} [Fintype X] [Nonempty X] : ∃ p : Law X, uniform p := by
  obtain ⟨n,h⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := X))
  let e := Fintype.equivFinOfCardEq h
  refine ⟨e.symm <$> ProbComp.uniformFin n,fun x => ?_⟩
  unfold probability
  rw [prEvent_map]
  have sub : (fun i => e.symm i = x) = (fun i => i = e x) := by
    funext i
    exact propext e.symm_apply_eq
  rw [sub,ProbComp.prEvent_uniformFin,h]
  simp [Finset.filter_eq']

-- POS Issuers.changeLaw
example : ∃ u : Law Kˣ, (premises% (fun h : Issuers.changeLaw =>
    h fieldDraw u (fun _ => pure ()))) := by
  obtain ⟨p,hp⟩ := existsUniform (X := Kˣ)
  exact ⟨p,equalAtoms,hp,trivial⟩
-- POS Issuers.sampler
example : premises% (fun h : Issuers.sampler =>
    h fieldDraw (1 : K) 0 (fun _ => 1) 0 1) :=
  ⟨equalAtoms,one_ne_zero,one_ne_zero,trivial⟩

example : (BBS.selected (fun m : Fin 6 → K => m 0) 2) 0 = 1 ∧
    (BBS.selected (fun m : Fin 6 → K => m 0) 2) 3 = 2 := by decide
-- POS Issuers.linkedSample
example : premises% (fun h : Issuers.linkedSample =>
    h fieldDraw (1 : K) 0 (fun _ => 1) id (fun _ => some 0) 1) :=
  ⟨equalAtoms,one_ne_zero,one_ne_zero,fun _ _ => rfl,trivial⟩

-- POS Issuers.registeredCoin
example : premises% (fun h : Issuers.registeredCoin =>
    h fieldDraw (pure 1) (1 : K) 0 (fun _ => 0) 1 (m 1) ((1,m 1),1)) := by
  refine ⟨equalAtoms,one_ne_zero,one_ne_zero,?_,trivial⟩
  simp [Keyed.enroll,possible]

end Sanity.Draw
