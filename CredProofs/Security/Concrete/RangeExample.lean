import CredProofs.Security.Concrete.RangeRun

/-! App. D.A. The issuer accepts the full four-value interval. The two requests use the same signing process, including the same successful row. The displayed bases have known relations. -/
namespace CredProofs.Security.Concrete.RangeExample
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.RangeFrame Concrete.RangeWallet Concrete.RangePort
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]

def raw (i : Bool) : Values := if i then ![1,2,4,2,8] else ![1,2,3,1,7]
def secret (i : Bool) : Frˣ := if i then Units.mk0 2 (by decide) else 1
def admitRow (m : Values) := (m 3).val ≤ 3
def request (b : G) (hash : G → N → Nat → Nat → Pair → (Fin 2 → G) → D)
    (q : Bool) : Config G N D 0 :=
  ⟨(4:Fr) • b,b,(2:Fr) • b,fun i => (![5,6,7,8,9] i : Fr) • b,(2:Fr) • b,b,
    if q then 2 else 0,if q then 3 else 1,hash⟩

theorem coordinates : List.ofFn pos = [2,3] ∧ pos 1 = 3 ∧
    disclose (raw false) = disclose (raw true) ∧ (raw false 3).val = 1 ∧
    (raw true 3).val = 2 ∧ ∀ i, admitRow (raw i) := by
  refine ⟨rfl,rfl,?_,rfl,rfl,?_⟩
  · funext i; fin_cases i <;> rfl
  · intro i; unfold admitRow; cases i <;> decide

variable (b : G) (hash : G → N → Nat → Nat → Pair → (Fin 2 → G) → D) (q i : Bool)
local notation "s" => request b hash q

def entry (b : G) (i : Bool) : Row G := ((secret i).val • b,raw i)

theorem table : allowed (s) (raw i) ↔ q = i := by
  simp only [allowed,request]
  cases q <;> cases i <;> decide

theorem excluded (issuer : G) (p : Packet G N D 0) (r : RangeCore.Return G)
    (bad : q ≠ i) : ¬ (port (s)).explains issuer (entry b i) p r := by
  intro h
  exact bad ((table b hash q i).mp (eligible (s) _ _ _ _ h))

theorem point : numerator (s) (entry b i).1 (raw i) = (if i then (137:Fr) else 112) • b := by
  unfold numerator
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change (2:Fr) • b + (secret i).val • b +
    (raw i 0 • ((5:Fr) • b) + (raw i 1 • ((6:Fr) • b) +
      (raw i 2 • ((7:Fr) • b) + (raw i 3 • ((8:Fr) • b) + raw i 4 • ((9:Fr) • b))))) = _
  cases i <;> simp [raw,secret] <;> module

theorem profile (nz : b ≠ 0) (gen : ∀ a : G, ∃ z : Fr, z • b = a) : Good (s) := by
  have four : (4 : Fr) ≠ 0 := by decide
  refine ⟨?_,smul_ne_zero four nz,nz,?_,nz,gen,?_⟩
  · simp only [Valid,request]; cases q <;> decide
  · intro h
    have e : (4:Fr) = 1 := sub_eq_zero.mp ((smul_eq_zero.mp
      (show ((4:Fr)-1) • b = 0 by rw [sub_smul,one_smul]; exact sub_eq_zero.mpr h)).resolve_right nz)
    exact (by decide : (4:Fr) ≠ 1) e
  · intro a
    obtain ⟨x,rfl⟩ := gen a
    exact ⟨x / 4,by change (x/4) • (4:Fr) • b = _; rw [← mul_smul,div_mul_cancel₀ _ four]⟩

variable [DecidableEq G] (k : Frˣ)

def authorize (row : Row G) :=
  if decide ((row.2 3).val ≤ 3) then issue (s) k.val row else pure none

theorem fixed : authorize b hash false k = authorize b hash true k := rfl

theorem available (nz : b ≠ 0) : ∃ sig,
    possible (authorize b hash q k (entry b i)) (some sig) := by
  have h : numerator (s) (entry b i).1 (entry b i).2 ≠ 0 :=
    (point b hash q i).trans_ne (smul_ne_zero (by cases i <;> decide) nz)
  have ok : (entry b i).2 = raw i := rfl
  unfold authorize
  rw [ok,ite_eq_left (decide_eq_true (show (raw i 3).val ≤ 3 from coordinates.2.2.2.2.2 i))]
  simp only [issue,possible,mem_support_bind_iff]
  refine ⟨((k.val+0)⁻¹ • numerator (s) (entry b i).1 (entry b i).2,0),0,full 0,?_⟩
  rw [ite_eq_right (not_or.mpr ⟨h,by rw [add_zero]; exact k.ne_zero⟩)]
  simp only [mem_support_pure_iff]

theorem fresh (nz : b ≠ 0) (gen : ∀ a : G, ∃ z : Fr, z • b = a)
    (sig : G × Fr) (hs : possible (authorize b hash false k (entry b q)) (some sig))
    (n : N) (t : Prior G N D 0) :
    let run := RangeRun.program (s) k (raw q) (secret q) sig n t
    let pass := RangeRun.accepts (s) k n
    probability run pass = (1 - (scalarOrder : Cost)⁻¹)^3 ∧
    ∃ r ∈ support (draw (Tape 0)), ∃ z ∈ support (RangeRun.read (s) k (raw q) (secret q) sig n t r),
      pass z ∧ (∀ a w, t a = some w → z.2.2 a = some w) ∧
      z.1.1.commitments 1 = raw q 3 • (Config.g (s)) + r.2.2.1 1 • (Config.h (s)) := by
  intro run pass
  have ok := (table b hash q q).mpr rfl
  have good := profile b hash q nz gen
  have sign : possible (issue (s) k.val (entry b q)) (some sig) := by
    have e : authorize b hash false k = authorize b hash q k := rfl
    rw [e,authorize,ite_eq_left (decide_eq_true (show ((entry b q).2 3).val ≤ 3 from
      coordinates.2.2.2.2.2 q))] at hs
    exact hs
  have law := RangeRun.chance (s) k (raw q) (secret q) sig n t good ok sign
  have pos' := Security.Honest.Guards.positive HonestRates.size 3
  rw [order,← law] at pos'
  obtain ⟨z,hz,hp⟩ := (prEvent_pos_iff _ _).mp (pos_of_ne_zero pos')
  rw [RangeRun.program,mem_support_bind_iff] at hz
  obtain ⟨r,hr,hz⟩ := hz
  have keep := RangeRun.on_tape (s) k (raw q) (secret q) sig n t r good ok sign z hz
  refine ⟨law,r,hr,z,hz,hp,keep.1,?_⟩
  rw [keep.2.2]
  rfl
end

end CredProofs.Security.Concrete.RangeExample
