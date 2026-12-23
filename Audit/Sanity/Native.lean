import Audit.Sanity.Issuers
open CredProofs CredProofs.Paper CredProofs.Schemes OracleComp
noncomputable section
namespace Sanity.NativeTest
open Sanity.Draw (K fieldDraw equalAtoms)
set_option maxHeartbeats 1400000

def resp (c : K) : Date.Transcript K K 0 :=
  Date.make 1 1 0 1 1 0 (fun _ => 0) 0 c

-- POS Native.date
example : premises% (fun h : Native.date => h 0 1 1 1 1 (resp 0) (resp 1)) := by
  refine ⟨⟨?_,?_,?_,by change (0 : K) ≠ 1; decide⟩,trivial⟩
  · exact ⟨by decide,by decide,by decide,by rw [Fin.sum_univ_one]; simp [resp, Date.make, Date.weights, Date.digits, Date.openings, Date.answer, Fin.snoc, Fin.last, smul_eq_mul]⟩
  · exact ⟨by decide,by decide,by decide,by rw [Fin.sum_univ_one]; simp [resp, Date.make, Date.weights, Date.digits, Date.openings, Date.answer, Fin.snoc, Fin.last, smul_eq_mul]⟩
  · refine Prod.ext rfl (Prod.ext (funext ?_) (funext ?_)) <;>
      intro i <;> fin_cases i <;> simp [resp, Date.make, Date.weights, Date.digits, Date.openings, Date.answer, Date.first, Fin.snoc, Fin.last, smul_eq_mul]

-- POS Native.dateAccepted
example : premises% (fun h : Native.dateAccepted =>
    h (id : K → K) 1 0 1 1 (1:K) 1 0 (fun _ : Fin 0 => 0) 0) :=
  ⟨by decide,by decide,by decide,by decide,by decide,
    by simp [Date.weights,Fin.snoc,Fin.last],trivial⟩

-- POS Native.dateView
example : premises% (fun h : Native.dateView =>
    h () () () 0 1 1 1 1 0 (fun _ => 0) 0 1 (resp 1) (resp 1)) :=
  ⟨rfl,rfl,trivial⟩

def pm (c : K) : K × Pseudonym.Open K :=
  Pseudonym.respond ![(1,0),(0,0)] ![(1,0),(1,0)] c

-- POS Native.pm
example : premises% (fun h : Native.pm =>
    h (1:K) 1 1 1 ![1,1] 2 (pm 0) (pm 1)) := by
  refine ⟨Prod.ext (funext ?_) rfl,by change (0 : K) ≠ 1; decide,trivial⟩
  intro i; fin_cases i <;> rfl

-- NEG Native.pm
example : drop% 2 (fun h : Native.pm =>
    h (1:K) 1 1 1 ![1,1] 2 (pm 0) (pm 0)) := by
  refine ⟨rfl,fun hn => hn rfl,?_⟩
  intro hh
  have he := congrArg Prod.snd hh
  exact (by decide : (0 : K) ≠ 2) he

def vector : Fin 6 → Nat := ![0,7,1,2,0,0]
def grid (n : Nat) := independent n (X := fun _ => K) (fun _ => fieldDraw)

def showAt (n : Nat) : Showing where
  A := Unit
  W := Unit
  N := Unit
  Sig := Fin n → K
  P := Unit
  start _ := none
  sign _ := some <$> grid n
  valid _ _ := True
  wallet _ t _ u := pure (if ∀ i, t i ≠ 0 then some () else none,u)
  verify _ _ u := pure (true,u)

def play (n : Nat) (t : Fin n → K) : Law (showAt n).Observation := pure
  ⟨[(vector,t)],some (),if ∀ i, t i ≠ 0 then some () else none,
    if ∀ i, t i ≠ 0 then some true else none, fun _ => none, fun _ => none⟩

theorem ok (n : Nat) :
    (showAt n).guards vector (pure ()) fieldDraw (fun _ : Fin n => 0) (play n) := by
  constructor
  · unfold Showing.run Wallet.one
    simp only [showAt,bind_map_left,pure_bind]
    apply EvalDistEq.bind_right
    intro t
    unfold play
    split <;> exact law _
  · intro t z hz
    unfold play at hz
    cases (OracleComp.eq_of_mem_support_pure _ (y := z) hz)
    by_cases h : ∀ i, t i ≠ 0 <;> simp [h, Wallet.success, showAt]

-- POS Native.psRate
example : premises% (fun h : Native.psRate =>
    h fieldDraw (showAt 1) vector (pure ()) true (fun _ => 0) (play 1)) :=
  ⟨by change 1 < 3; decide,equalAtoms,ok 1,trivial⟩

-- POS Native.sharpRate
example : premises% (fun h : Native.sharpRate =>
    h fieldDraw (showAt 6) vector (pure ()) true 3 (fun _ => 0) (play 6)) :=
  ⟨by change 1 < 3; decide,equalAtoms,ok 6,trivial⟩

def good : (showAt 0).Observation :=
  ⟨[(vector,fun i => Fin.elim0 i)],some (),some (),some true,fun _ => none,fun _ => none⟩

-- POS Native.bbsRate
example : premises% (fun h : Native.bbsRate =>
    h (showAt 0) vector (pure ()) true (pure ()) (fun _ => good)
      (fun _ _ => False) (fun _ => False)) := by
  refine ⟨⟨?_,?_,?_,?_⟩,trivial⟩
  · simp [good, Showing.run, Wallet.one, showAt, grid, independent]
  · exact fun _ _ h => False.elim (h ⟨⟨fun i => Fin.elim0 i,rfl,trivial⟩,rfl,rfl,rfl⟩)
  · intro i; rw [never _ _ (fun _ => id)]; exact bot_le
  · rw [never _ _ (fun _ => id)]; exact bot_le
end Sanity.NativeTest
