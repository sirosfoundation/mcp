import CredProofs.Security.Concrete.DateOnly

/-! App. D.C. Independent holder, validity and DATE replies with the keyed decision on the original. The four alternatives are tested on the same extracted data. -/
namespace CredProofs.Security.Concrete.KeyedDate
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Concrete.Wiring
open Model Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.SharpFrame Concrete.SharpCore Concrete.SharpAudit
variable (s : Config G N D)

structure Input (G N D : Type) where
  header : Header G N D G
  body : Body G
  holder : Fr × Fr
  validity : Fr × Keyed.Response Fr 2
  date : DateOnly.Transcript G

local notation "P" => Input G N D
local notation "A" => Query G N D
abbrev Return (G : Type) := Residuals.Core Fr G × DateOnly.Output

/-- Only the first two locations of this adapter enter the credential calculation. -/
def view (p : P) : Packet G N D :=
  ⟨p.header,p.body,p.holder,p.validity,⟨p.date,0,0⟩⟩

def row (x : Fr) (l : Row G) (p : P) (r : Return G) : Prop :=
  ∃ a : Piece G, r.1 = .inl a ∧ l = (a.holder • s.H,a.values) ∧
    authenticated s x (view p) a ∧ DateOnly.same (a.openings 0) r.2

def tests (x : Fr) (log : List (Row G)) (r : Return G) : Fin 4 → Prop :=
  ![∃ a : Piece G, r.1 = .inl a ∧ a.tag ≠ 0 ∧ x+a.exponent ≠ 0 ∧
      (x+a.exponent) • a.tag = Keyed.numerator s.B s.Y (a.holder • s.H) a.values ∧
      (a.holder • s.H,a.values) ∉ log,
    ∃ y, r.1 = .inr (.inl y) ∧ y • s.U = x • s.U,
    ∃ h m, r.1 = .inr (.inr (h,m)) ∧ Keyed.numerator s.B s.Y (h • s.H) m = 0,
    ∃ a, r.1 = .inl a ∧ DateOnly.relation s.toSetup (a.openings 0) r.2]

def score (k : G) (log : List (Row G)) (_ : P) (r : Return G) :=
  ∃ x : Fr, s.U ≠ 0 ∧ k = x • s.U ∧ ∃ i, tests s x log r i

def port : Slots.Protocol (A) G (Row G) N (P) (Return G) 3 where
  issued k r := ∃ x : Frˣ, k = x.val • s.U ∧ ∃ a : G × Fr,
    a.1 ≠ 0 ∧ x.val + a.2 ≠ 0 ∧ (x.val + a.2) • a.1 = Keyed.numerator s.B s.Y r.1 r.2
  session p := p.header.nonce
  key p := ![address s (view p) 0,address s (view p) 1,
    .date (DateOnly.ask s.toSetup p.header p.date)]
  mandatory k n p := SharpSlots.initial s k n (view p)
  check _ p := ![fun w => p.body.blinded ≠ 0 ∧ p.holder.1 = decode w,
    fun w => p.body.a ≠ 0 ∧ p.body.d ≠ 0 ∧ (∀ i, p.header.commitments i ≠ 0) ∧
      p.validity.1 = decode w,
    DateOnly.valid s.toSetup p.header p.date]
  explains k l p r := ∃ x : Fr, k = x • s.U ∧ row s x l p r
  extract p v := (recover (view p) (view (v 0)) (view (v 1)),
    DateOnly.read p.date (v 2).date)

/-- The two credential checks agree definitionally with the corresponding
    entries of the four-role verifier. This comparison is separate from replay. -/
theorem same_checks (k : G) (p : P) :
    (port s).check k p 0 = SharpSlots.verifyAt s k (view p) 0 ∧
    (port s).check k p 1 = SharpSlots.verifyAt s k (view p) 1 ∧
    (port s).issued = (SharpSlots.protocol s).issued := ⟨rfl,rfl,rfl⟩

def index : A → Fin 3
  | .holder .. => 0
  | .validity .. => 1
  | .date .. | .pm .. => 2

theorem resolve (x : Fr) (log : List (Row G)) (p : P) (r : Return G)
    (auth : holds s x (view p) r.1)
    (date : Date.explains s.g s.h (p.header.commitments 0) 0 40176 r.2) :
    (∃ l ∈ log, row s x l p r) ∨ ∃ i, tests s x log r i := by
  rcases r with ⟨a|(y|⟨h,m⟩),d⟩
  · have eq : authenticated s x (view p) a := auth
    by_cases mem : (a.holder • s.H,a.values) ∈ log
    · obtain ⟨ρ,op,hc⟩ := eq.2.2.2.2
      have open0 : point s.toSetup (a.openings 0) = p.header.commitments 0 := by
        rw [op]
        exact congrFun hc 0
      rcases DateOnly.join s.toSetup _ d _ open0 date with same|bad
      · exact .inl ⟨_,mem,a,rfl,rfl,eq,same⟩
      · exact .inr ⟨3,a,rfl,bad⟩
    · exact .inr ⟨0,a,rfl,eq.1,eq.2.1,eq.2.2.1,mem⟩
  · exact .inr ⟨1,y,rfl,auth⟩
  · exact .inr ⟨2,h,m,rfl,auth⟩

def install : ReplayKit.Ready (A) G (Row G) N (P) (Return G) 3 where
  port := port s
  owner := TagLayout.owner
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
    change p.body.a ≠ 0 ∧ p.body.d ≠ 0 ∧ _ ∧ p.validity.1 = decode w at h₁
    change _ ∧ _ ∧ _ ∧ (v 1).validity.1 = decode w' at h₁'
    have hc := sound s x (view p) (view (v 0)) (view (v 1)) h₁.1 h₁.2.1 eq h j
      (by change p.holder.1 ≠ (v 0).holder.1; rw [h₀.2,h₀'.2]; exact nu)
      (by change p.validity.1 ≠ (v 1).validity.1; rw [h₁.2.2.2,h₁'.2.2.2]; exact nw)
    obtain ⟨ed,a,b,ac,ad,nd⟩ := pairs 2
    have hr := DateOnly.qualified s.toSetup p.header (v 2).header p.date (v 2).date
      a b (Query.date.inj ed) ac ad nd
    rcases resolve s x log p ((port s).extract p v) hc hr with ⟨l,mem,good⟩|bad
    · exact .inl ⟨_,mem,x,pub,good⟩
    · exact .inr (.inl ⟨x,hu,pub,bad⟩)
end

end CredProofs.Security.Concrete.KeyedDate
