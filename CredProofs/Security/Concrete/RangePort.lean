import CredProofs.Security.Concrete.RangeCore

/-! App. D.A. Match one authenticated row or return a tested alternative. An explaining row must pass the requested range at signed position 3. -/
namespace CredProofs.Security.Concrete.RangePort
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G] {d : Nat}
open Concrete.RangeFrame
variable (s : Config G N D d)
open Concrete.RangeCore
local notation "P" => Packet G N D d
local notation "A" => Query G N D d

def agrees (a : Piece G) (z : DateOnly.Output) : Prop :=
  ∃ v, z = .inl (v,a.rho 1) ∧ s.lo ≤ v ∧ v ≤ s.hi ∧ v < 2^32 ∧ (v : Fr) = a.values 3

def row (x : Fr) (l : Row G) (p : P) (r : Return G) : Prop :=
  ∃ a : Piece G, r.1 = .inl a ∧ l = (a.holder • s.H,a.values) ∧
    authenticated s x p a ∧ agrees s a r.2

def relation (a : Piece G) (z : DateOnly.Output) :=
  ∃ e, Date.compareOpening (a.values 3,a.rho 1) z = some e ∧ e ≠ 0 ∧ e.1 • s.g + e.2 • s.h = 0

def tests (x : Fr) (log : List (Row G)) (r : Return G) : Fin 4 → Prop :=
  ![∃ a : Piece G, r.1 = .inl a ∧ a.tag ≠ 0 ∧ x+a.exponent ≠ 0 ∧
      (x+a.exponent) • a.tag = numerator s (a.holder • s.H) a.values ∧
      (a.holder • s.H,a.values) ∉ log,
    ∃ y, r.1 = .inr (.inl y) ∧ y • s.U = x • s.U,
    ∃ h m, r.1 = .inr (.inr (h,m)) ∧ numerator s (h • s.H) m = 0,
    ∃ a, r.1 = .inl a ∧ relation s a r.2]

def score (k : G) (log : List (Row G)) (_ : P) (r : Return G) :=
  ∃ x : Fr, s.U ≠ 0 ∧ k = x • s.U ∧ ∃ i, tests s x log r i

def port : Slots.Protocol (A) G (Row G) N (P) (Return G) 3 where
  issued k r := ∃ x : Frˣ, k = x.val • s.U ∧ ∃ a : G × Fr,
    a.1 ≠ 0 ∧ x.val + a.2 ≠ 0 ∧ (x.val + a.2) • a.1 = numerator s r.1 r.2
  session p := p.header.nonce
  key := address s
  mandatory k n p := p.header = header s k n p.header.disclosed p.header.commitments ∧ s.U ≠ s.H ∧
    ∃ x : Fr, Relations.sharpCheck s.U k p.body.a p.body.b x
  check _ p := ![fun w => p.body.blinded ≠ 0 ∧ p.holder.1 = decode w,
    fun w => p.body.a ≠ 0 ∧ p.body.d ≠ 0 ∧ (∀ i, p.header.commitments i ≠ 0) ∧
      p.validity.1 = decode w,
    fun w => Date.accepts s.lo s.hi (p.header.commitments 1) s.g decode w p.date]
  explains k l p r := ∃ x : Fr, k = x • s.U ∧ row s x l p r
  extract p v := (recover p (v 0) (v 1), Date.read s.lo s.hi p.date (v 2).date)

theorem eligible (k : G) (l : Row G) (p : P) (r : Return G)
    (ok : (port s).explains k l p r) : allowed s l.2 := by
  obtain ⟨_,_,a,_,rfl,_,v,_,lo,hi,lt,eq⟩ := ok
  have sm : v < scalarOrder := lt.trans (by decide)
  change s.lo ≤ (a.values 3).val ∧ (a.values 3).val ≤ s.hi
  rw [← eq,ZMod.val_natCast,Nat.mod_eq_of_lt sm]
  exact ⟨lo,hi⟩

theorem resolve (x : Fr) (log : List (Row G)) (p : P) (r : Return G)
    (auth : holds s x p r.1) (bound : s.hi < 2^32)
    (date : Date.explains s.g s.h (p.header.commitments 1) s.lo s.hi r.2) :
    (∃ l ∈ log, row s x l p r) ∨ ∃ i, tests s x log r i := by
  rcases r with ⟨a|(y|⟨h,m⟩),z⟩
  · have eq : authenticated s x p a := auth
    by_cases mem : (a.holder • s.H,a.values) ∈ log
    · have h : a.values 3 • s.g + a.rho 1 • s.h = p.header.commitments 1 := congrFun eq.2.2.2.2 1
      rcases z with ⟨v,u⟩|⟨x,y⟩
      · by_cases eo : (a.values 3,a.rho 1) = ((v : Fr),u)
        · obtain ⟨ev,er⟩ := Prod.mk.inj eo
          exact .inl ⟨_,mem,a,rfl,rfl,eq,v,by rw [er],date.1,date.2.1,
            date.2.1.trans_lt bound,ev.symm⟩
        refine .inr ⟨3,a,rfl,_,by exact (show Date.compareOpening (a.values 3,a.rho 1)
          (.inl (v,u)) = some ((a.values 3,a.rho 1) - ((v : Fr),u)) from ite_eq_right eo),
          sub_ne_zero.mpr eo,?_⟩
        change (a.values 3 - (v : Fr)) • s.g + (a.rho 1-u) • s.h = 0
        rw [sub_smul,sub_smul,sub_add_sub_comm,h,date.2.2,sub_self]
      · exact .inr ⟨3,a,rfl,(x,y),rfl,fun e => date.1 (congrArg Prod.fst e),date.2⟩
    · exact .inr ⟨0,a,rfl,eq.1,eq.2.1,eq.2.2.1,mem⟩
  · exact .inr ⟨1,y,rfl,auth⟩
  · exact .inr ⟨2,h,m,rfl,auth⟩

def owner : A → N
  | .holder f .. | .validity f .. => f.nonce
  | .date z => z.2.2.1

def index : A → Fin 3
  | .holder .. => 0
  | .validity .. => 1
  | .date .. => 2

def install : ReplayKit.Ready (A) G (Row G) N (P) (Return G) 3 where
  port := port s
  owner := owner
  index := index
  aligned _ i := by fin_cases i <;> exact ⟨rfl,rfl⟩
  issuer := score s
  localTest _ _ _ _ := False
  result := by
    intro k n p ok v pairs log
    obtain ⟨_,_,x,hu,_,pub,eq⟩ := ok
    obtain ⟨h,u,u',h₀,h₀',nu⟩ := pairs 0
    obtain ⟨j,w,w',h₁,h₁',nw⟩ := pairs 1
    change _ ∧ p.holder.1 = decode u at h₀
    change _ ∧ (v 0).holder.1 = decode u' at h₀'
    change _ ∧ _ ∧ _ ∧ p.validity.1 = decode w at h₁
    change _ ∧ _ ∧ _ ∧ (v 1).validity.1 = decode w' at h₁'
    have hc := sound s x p (v 0) (v 1) h₁.1 h₁.2.1 eq h j
      (by rw [h₀.2,h₀'.2]; exact nu)
      (by rw [h₁.2.2.2,h₁'.2.2.2]; exact nw)
    obtain ⟨ed,a,b,ac,ad,nd⟩ := pairs 2
    have parts := congrArg (fun z => z.2.2.2.2.2) (Query.date.inj ed)
    have ec : p.header.commitments 1 = (v 2).header.commitments 1 := congrArg Prod.fst parts
    change Date.accepts s.lo s.hi (p.header.commitments 1) s.g decode a p.date at ac
    change Date.accepts s.lo s.hi ((v 2).header.commitments 1) s.g decode b (v 2).date at ad
    have hr := Predicates.Digits.read s.lo s.hi (p.header.commitments 1) s.g s.h p.date
      (v 2).date ⟨ac.1,by rw [ec]; exact ad.1,congrArg Prod.snd parts,by rw [ac.2,ad.2]; exact nd⟩
    rcases resolve s x log p ((port s).extract p v) hc ac.1.2.1 hr with ⟨l,mem,good⟩|bad
    · exact .inl ⟨_,mem,x,pub,good⟩
    · exact .inr (.inl ⟨x,hu,pub,bad⟩)
end

end CredProofs.Security.Concrete.RangePort
