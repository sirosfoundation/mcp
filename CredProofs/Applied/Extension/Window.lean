import CredProofs.Applied.Extension.Applications

/-! A second native DATE on the same signed birth-date commitment.
The verifier fixes l, the first included date. The last included date is
the original cutoff. Padding the second interval at the upper end lets
both proofs use the same registered digit count. The interval is public
in the existing DATE address. No new oracle tag is introduced. -/
namespace CredProofs.BirthWindow
open Security.Concrete Applied
open OracleComp ENNReal Schemes Primitives Model Schemes.Honest
open Scalars Registration NativePair Triad PublicScore Wiring
open ReplayApplications
noncomputable section
variable {G K N D B F Sig X S T : Type} [AddCommGroup G] [Module Fr G]
  (s : Inputs K N D G B F Sig X) (l : Nat) {q : Nat}
local notation "Addr" => Query K N D G F
local notation "Old" => AnswerPacket.Packet (PublicDate.Request K N D G B) 2
local notation "Out" => PublicDate.Evidence Sig X × DateOnly.Output

abbrev Show (K N D G B : Type) :=
  AnswerPacket.Packet (PublicDate.Request K N D G B) 2 × DateOnly.Transcript G × Word
local notation "New" => Show K N D G B

def addr (p : New) : DateKey K N D G :=
  Date.payload p.1.1.1.context p.1.1.1.digest p.1.1.1.nonce l (l+40176)
    (p.1.1.1.commitments 0) s.g s.h p.2.1

def matchesDate (a : Pair) (r : DateOnly.Output) : Prop :=
  ∃ v, r = .inl (v,a.2) ∧ l ≤ v ∧ v ≤ l+40176 ∧ (v : Fr) = a.1

def full : Slots.Protocol Addr K Vector6 N New Out 3 where
  issued := (RouteB.date s).issued
  key p := ![(RouteB.date s).key p.1 0,(RouteB.date s).key p.1 1,.date (addr s l p)]
  session p := (RouteB.date s).session p.1
  mandatory k n p := (RouteB.date s).mandatory k n p.1
  check k p := ![(RouteB.date s).check k p.1 0,(RouteB.date s).check k p.1 1,
    fun w => p.2.2 = w ∧ Date.accepts l (l+40176) (p.1.1.1.commitments 0) s.g decode w p.2.1]
  extract p v := ((RouteB.date s).extract p.1 (fun i => (v i.castSucc).1),
    Date.read l (l+40176) p.2.1 (v 2).2.1)
  explains k m p r := ∃ a ρ, r.1.1 = .inl (m,a,ρ) ∧ s.authentic k m a ∧
    m 0 = p.1.1.1.disclosed ∧ commits s.toSetup m ρ = p.1.1.1.commitments ∧
    DateOnly.same (m 1,ρ 0) r.1.2 ∧ matchesDate l (m 1,ρ 0) r.2

def conflict (_ : New) (r : Out) : Prop :=
  ∃ m a ρ, r.1.1 = .inl (m,a,ρ) ∧ DateOnly.relation s.toSetup (m 1,ρ 0) r.2

theorem retains : ReplayExtension.Retains (adapt (full s l)) (adapt (RouteB.date s)) Prod.fst := by
  refine ⟨?_,fun _ => rfl,fun _ _ _ a => a,?_,fun _ _ _ => Iff.rfl⟩
  · intro p i
    fin_cases i <;> rfl
  · intro k p i w
    fin_cases i <;> rfl

def index : Addr → Fin 3
  | .credential .. => 0
  | .date t => if t.2.2.2.1 = 0 then 1 else 2
  | .pm .. => 2

theorem tags (pos : 0 < l) (p : New) (i : Fin 3) :
    Triad.owner ((full s l).key p i) = (full s l).session p ∧
    index ((full s l).key p i) = i := by
  fin_cases i
  · exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
  · refine ⟨rfl,?_⟩
    change (if l = 0 then (1 : Fin 3) else 2) = 2
    exact ite_eq_right pos.ne'

theorem reconcile (a : Pair) (r : DateOnly.Output) (d : G) (op : point s.toSetup a = d)
    (ok : Date.explains s.g s.h d l (l+40176) r) :
    matchesDate l a r ∨ DateOnly.relation s.toSetup a r := by
  rcases r with ⟨v,u⟩|⟨x,y⟩
  · by_cases eq : a = ((v : Fr),u)
    · subst a
      exact .inl ⟨v,rfl,ok.1,ok.2.1,rfl⟩
    refine .inr ⟨a - ((v : Fr),u),by simp [Date.compareOpening,eq],sub_ne_zero.mpr eq,?_⟩
    change a.1 • s.g + a.2 • s.h = d at op
    change (a.1 - (v : Fr)) • s.g + (a.2-u) • s.h = 0
    rw [sub_smul,sub_smul,sub_add_sub_comm,op,ok.2.2,sub_self]
  · exact .inr ⟨(x,y),rfl,fun h => ok.1 (congrArg Prod.fst h),ok.2⟩

theorem attaches : ReplayExtension.Attaches (adapt (full s l)) (adapt (RouteB.date s))
    Prod.fst (conflict s) := by
  intro k p v m previous extra
  obtain ⟨a,ρ,base,sig,dis,op,old⟩ := previous
  obtain ⟨eq,u,w,⟨_,ac⟩,⟨_,ad⟩,diff⟩ := extra
  have ea := congrArg (fun z : DateKey K N D G => z.2.2.2.2.2) (Query.date.inj eq)
  change (p.1.1.1.commitments 0,Date.first s.g s.h p.2.1) =
    ((v 2).1.1.1.commitments 0,Date.first s.g s.h (v 2).2.1) at ea
  obtain ⟨same,h⟩ := Prod.mk.inj ea
  have ac' : Date.accepts l (l+40176) (p.1.1.1.commitments 0) s.g decode u p.2.1 := ac
  have ad' : Date.accepts l (l+40176) ((v 2).1.1.1.commitments 0) s.g decode w (v 2).2.1 := ad
  have rd : Date.explains s.g s.h (p.1.1.1.commitments 0) l (l+40176)
      (Date.read l (l+40176) p.2.1 (v 2).2.1) :=
    Security.Predicates.Digits.read _ _ _ _ _ _ _
      ⟨ac'.1,by rw [same]; exact ad'.1,h,by rw [ac'.2,ad'.2]; exact diff⟩
  rcases reconcile s l (m 1,ρ 0) _ _ (congrFun op 0) rd with part|bad
  · exact .inl ⟨a,ρ,base,sig,dis,op,old,part⟩
  · exact .inr ⟨m,a,ρ,base,bad⟩

theorem window (bound : l ≤ 40176) (k : K) (m : Vector6) (p : New) (r : Out)
    (ok : (full s l).explains k m p r) : l ≤ (m 1).val ∧ (m 1).val ≤ 40176 := by
  obtain ⟨_,_,_,_,_,_,⟨a,_,ha,ea⟩,⟨b,_,hb,ub,eb⟩⟩ := ok
  have large : 80352 < scalarOrder := by decide
  change (a : Fr) = m 1 at ea
  change (b : Fr) = m 1 at eb
  constructor
  · rw [← eb,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
    exact hb
  · rw [← ea,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
    exact ha

theorem inRange (bound : l ≤ 40176) (d : Nat) (left : l ≤ d) (right : d ≤ 40176)
    (ρ : Fr) (u : Fin 15 → Fr) (mask : Date.Responses Fr 15) (w : Word) :
    let play := Date.make s.g s.h l (l+40176) d ρ u mask
    Date.accepts l (l+40176) ((d : Fr) • s.g + ρ • s.h) s.g decode w (play (decode w)) ∧
    Date.first s.g s.h (play (decode w)) = Date.first s.g s.h (play 0) := by
  have width : l + 40176 - l = 40176 := by omega
  exact Security.Predicates.Interval.verify decode w l (l+40176) d s.g s.h ρ u mask
    (by omega) (by omega) left (by omega) (by rw [width]; decide) (by rw [width]; decide)

theorem strict (pos : 0 < l) (bound : l ≤ 40176) :
    (∃ d : Nat, d ≤ 40176 ∧ ¬ l ≤ d) ∧ (∃ d : Nat, l ≤ d ∧ d ≤ 40176) :=
  ⟨⟨0,by decide,not_le_of_gt pos⟩,⟨l,le_rfl,bound⟩⟩

end
end CredProofs.BirthWindow
