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
    h () () () 0 1 1 (1:K) 1 0 (fun _ : Fin 0 => 0) 0 id (1:K) 2 true false) :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,
    by simp [Date.weights,Fin.snoc,Fin.last],trivial⟩

def pm (c : K) : K × Pseudonym.Open K :=
  Pseudonym.respond ![(1,0),(0,0)] ![(1,0),(1,0)] c

-- POS Native.pm
example : premises% (fun h : Native.pm =>
    h (1:K) 1 1 1 ![1,1] 2 (pm 0) (pm 1)) := by
  refine ⟨Prod.ext (funext ?_) rfl,by change (0 : K) ≠ 1; decide,trivial⟩
  intro i; fin_cases i <;> rfl

-- POS Native.joint
example : premises% (fun h : Native.joint =>
    h overlap ![1,1] 0 1 (1:K) 1 1 1 2 (resp 0) (resp 1) (pm 0) (pm 1)) := by
  refine ⟨⟨?_,?_,?_,by change (0 : K) ≠ 1; decide⟩,Prod.ext (funext ?_) rfl,
    by change (0 : K) ≠ 1; decide,trivial⟩
  · exact ⟨by decide,by decide,by decide,by rw [Fin.sum_univ_one]; change _ = (1:K) - _; simp [resp, Date.make, Date.weights, Date.digits, Date.openings, Date.answer, Fin.snoc, Fin.last, smul_eq_mul]⟩
  · exact ⟨by decide,by decide,by decide,by rw [Fin.sum_univ_one]; change _ = (1:K) - _; simp [resp, Date.make, Date.weights, Date.digits, Date.openings, Date.answer, Fin.snoc, Fin.last, smul_eq_mul]⟩
  · refine Prod.ext rfl (Prod.ext (funext ?_) (funext ?_)) <;>
      intro i <;> fin_cases i <;> simp [resp, Date.make, Date.weights, Date.digits, Date.openings, Date.answer, Date.first, Fin.snoc, Fin.last, smul_eq_mul]
  · intro i; fin_cases i <;> rfl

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

-- POS Native.psGuardRate
example : premises% (fun h : Native.psGuardRate =>
    h fieldDraw (showAt 1) vector (pure ()) true (fun _ => 0) (play 1)) :=
  ⟨by change 1 < 3; decide,equalAtoms,ok 1,trivial⟩

-- POS Native.sharpGuardRate
example : premises% (fun h : Native.sharpGuardRate =>
    h fieldDraw (showAt 6) vector (pure ()) true 3 (fun _ => 0) (play 6)) :=
  ⟨by change 1 < 3; decide,equalAtoms,ok 6,trivial⟩

def good : (showAt 0).Observation :=
  ⟨[(vector,fun i => Fin.elim0 i)],some (),some (),some true,fun _ => none,fun _ => none⟩

-- POS Native.bbsGuardRate
example : premises% (fun h : Native.bbsGuardRate =>
    h (showAt 0) vector (pure ()) true (pure ()) (fun _ => good)
      (fun _ _ => False) (fun _ => False)) := by
  refine ⟨⟨?_,?_,?_,?_⟩,trivial⟩
  · simp [good, Showing.run, Wallet.one, showAt, grid, independent]
  · exact fun _ _ h => False.elim (h ⟨⟨fun i => Fin.elim0 i,rfl,trivial⟩,rfl,rfl,rfl⟩)
  · intro i; rw [never _ _ (fun _ => id)]; exact bot_le
  · rw [never _ _ (fun _ => id)]; exact bot_le
open CredProofs.Schemes.Honest
def unitDraw : Law Kˣ :=
  (fun i : Fin 2 => if i = 0 then (1:Kˣ) else -1) <$> ProbComp.uniformFin 1

theorem unitMass : uniform unitDraw := by
  intro i
  have two : Fintype.card Kˣ = 2 := by rw [Fintype.card_units]; rfl
  have both : ∀ a : Kˣ, a = 1 ∨ a = -1 := by decide
  unfold unitDraw probability
  rw [prEvent_map,ProbComp.prEvent_uniformFin,two]
  rcases both i with rfl | rfl <;>
    norm_num [show (Finset.univ : Finset (Fin 2)) = {0,1} by decide,
      Finset.filter_insert, show (-1:Kˣ) ≠ 1 by decide, show (1:Kˣ) ≠ -1 by decide]
  · rw [show (Finset.filter (fun x : Fin 2 => x=0) {1}).card = 0 by decide]
    simp
  · rw [show (Finset.filter (fun x : Fin 2 => ¬x=0) {1}).card = 1 by decide]
    simp

def liveCoins : Coins K Unit := ⟨fieldDraw,unitDraw,pure ()⟩
def request (b : Bool) : Request K K Unit Unit b :=
  ⟨1,1,1,2,0,0,40176,15,fun _ _ _ => ()⟩

def rangeVec : Fin 6 → Nat := ![0,1,2,0,0,0]
def msg (b : Bool) := if b then vector else rangeVec
theorem eligible (b : Bool) : (request b).eligible (msg b) := by
  unfold Request.eligible
  cases b <;> refine ⟨?_,one_ne_zero,one_ne_zero,fun x => ⟨x,?_⟩,?_,?_,?_,?_,?_,?_⟩
  all_goals first | exact mul_one _ | decide | simp only [separateInput,rangeInput,Pseudonym.valid,Bool.false_eq_true, ite_false, ite_true]; decide

theorem lin : bilinear (F := K) (fun x y : K => x*y) := by
  exact ⟨mul_add,fun _ _ _ => by simp [smul_eq_mul,mul_assoc,mul_left_comm]⟩

-- POS Native.psRate
example (b : Bool) : premises% (fun h : Native.psRate =>
    h (request b) liveCoins (msg b) (fun x y : K => x*y) 1 1 (1,fun _ => 1)) :=
  ⟨by change 1 < 3; decide,eligible b,equalAtoms,unitMass,one_ne_zero,one_ne_zero,lin,trivial⟩

-- POS Native.bbsRate
example (b : Bool) : premises% (fun h : Native.bbsRate =>
    h (request b) liveCoins (msg b) (fun x y : K => x*y) 1 1 1 0 (fun _ => 0) 0) := by
  exact ⟨by change 1 < 3; decide,by change CharP K 3; infer_instance,
    by change 3 ≤ 2^192 * 2^192; decide,eligible b,equalAtoms,unitMass,one_ne_zero,lin,
    by simp [Relations.messageBase],trivial⟩

-- POS Native.sharpRate
example (b : Bool) : premises% (fun h : Native.sharpRate =>
    h (request b) liveCoins (msg b) 2 1 1 (fun _ => 0) 1 1) := by
  exact ⟨by change 1 < 3; decide,eligible b,equalAtoms,unitMass,by unfold Relations.sharpBases; decide,
    by decide,one_ne_zero,by simp [Keyed.numerator]; decide,trivial⟩

-- POS Native.preparedRate
example : premises% (fun h : Native.preparedRate =>
    h fieldDraw (1:K) 1 1 1 ![(1:K),2]) :=
  ⟨by change 1 < 3; decide,equalAtoms,one_ne_zero,one_ne_zero,fun x => ⟨x,mul_one _⟩,trivial⟩

-- POS Native.matched
example : premises% (fun h : Native.matched =>
    h (fun _ => True) (1 : K) 2 (1:K) (fun _ => 1)) :=
  ⟨trivial,trivial,by decide,trivial⟩

-- POS Native.keyedReturn
example : premises% (fun h : Native.keyedReturn =>
    h (0:K) 1 1 1 (fun _ => 0) 1 (0:K) 1 (fun _ => 1)
      1 1 0 (fun _ => 1) 0 0 id (0:K) 1 1 2) :=
  ⟨by unfold Readers.compatible; decide,by unfold Readers.compatible; decide,trivial⟩

def row : Residuals.Candidate K K := ⟨1,0,1,fun _ => 1,fun _ => (1,1)⟩

-- POS Native.loggedHolder
example : premises% (fun h : Native.loggedHolder =>
    h (2:K) 1 0 1 1 (fun _ => 0) 1 ⟨some (.inl row),[],none⟩ row
      id (fun _ => True) [(1,fun _ => 1)] (fun _ => 1)) := by
  refine ⟨rfl,one_ne_zero,by decide,?_,rfl,fun _ => trivial,fun _ _ _ => trivial,?_,trivial⟩
  · simp [row, Keyed.numerator]
  · rintro ⟨v,hv,_,_,_,hn⟩
    cases hv
    exact hn (by simp [row]; rfl)

-- POS Native.collection
example : premises% (fun h : Native.collection =>
    h ⟨inferInstance,pure true⟩ (fun a : Fin 4 => if a = 1 then some false else none) 0 1 2 3) :=
  ⟨Set.toFinite _,trivial⟩

end Sanity.NativeTest
