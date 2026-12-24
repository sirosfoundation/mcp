import CredProofs.Security.Concrete.SharpFrame

/-! App. D.E. The two credential responses use a common signed point, holder and opening vector. The native predicate address equations remain unchanged. -/
namespace CredProofs.Security.Concrete.SharpReply
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.SharpFrame
variable (s : Config G N D)

abbrev Tape := (Frˣ × Frˣ) × Fr × Opening × Fr × Keyed.Response Fr 2 × NativePair.Tape

def gate (m : Vector6) (secret : Fr) (t : Tape) : Prop :=
  (secret + t.2.1) • s.H ≠ 0 ∧ ∀ j, commits s.toSetup m t.2.2.1 j ≠ 0

def play (issuer : G) (m : Vector6) (secret : Fr) (sig : G × Fr) (n : N)
    (t : Tape) (a : Fin 4 → Fr) : Packet G N D :=
  let (i,j) := t.1
  let (shift,ρ,u,v,coins) := t.2
  let z := Keyed.numerator s.B s.Y (secret • s.H) m
  let (p,q,d) := Randomization.points z sig i j
  ⟨makeFront s.hash issuer n (m 0) (commits s.toSetup m ρ),
    ⟨p,q,d,(secret+shift) • s.H⟩,
    ScalarMask.response u (secret+shift) (a 0),
    ScalarMask.response v (sig.2,i.val,j.val⁻¹,shift,m,ρ) (a 1),
    answer s.toSetup m ρ coins (a 2) (a 3)⟩

theorem aligned (issuer : G) (m : Vector6) (secret : Fr) (sig : G × Fr)
    (n : N) (t : Tape) (w : Words) (ok : Owners.usable s.scope s.base s.z m) :
    let build := play s issuer m secret sig n t
    address s (build (decode ∘ w)) = address s (build 0) := by
  let f := makeFront s.hash issuer n (m 0) (commits s.toSetup m t.2.2.1)
  let i := t.1.1
  let j := t.1.2
  let shift := t.2.1
  let ρ := t.2.2.1
  let u := t.2.2.2.1
  let v := t.2.2.2.2.1
  let coins := t.2.2.2.2.2
  have ha := Security.Honest.Points.first s.H (secret+shift) u (decode (w 0))
  have hb := Security.Honest.Points.second s.B s.H s.g s.h s.Y secret m overlap.positions
    sig i j shift ρ v (decode (w 1))
  obtain ⟨hc,hd⟩ := (correct s.toSetup m ρ coins (w 2) (w 3) ok).1 f rfl
  change _ = _
  funext k
  fin_cases k
  · exact congrArg (Query.holder f (play s issuer m secret sig n t 0).body) ha
  · exact congrArg (Query.validity f (play s issuer m secret sig n t 0).body) hb
  · exact congrArg Query.date hc
  · exact congrArg Query.pm hd

theorem valid [DecidableEq G] (k : Frˣ) (m : Vector6) (secret : Fr) (sig : G × Fr)
    (n : N) (t : Tape) (w : Words) (ok : Owners.usable s.scope s.base s.z m)
    (hu : s.U ≠ 0) (distinct : s.U ≠ s.H)
    (nz : Keyed.numerator s.B s.Y (secret • s.H) m ≠ 0)
    (signed : possible (Keyed.issue (draw Fr) s.B s.Y k.val (secret • s.H) m) (some sig))
    (early : gate s m secret t) (late : ready s.toSetup t.2.2.2.2.2) :
    accepts s k.val n (play s (k.val • s.U) m secret sig n t (decode ∘ w)) w := by
  have eq := (Security.Honest.KeyedRate.issued _ _ _ _ _ _ _ signed).2
  obtain ⟨_,ha,_,hd,hb⟩ := Security.Honest.Points.correct k _ sig t.1.1 t.1.2 nz eq
  refine ⟨⟨rfl,rfl,rfl⟩,⟨distinct,⟨hu,smul_ne_zero k.ne_zero hu,rfl,hb⟩,ha,hd,
    early.1,early.2,rfl,rfl⟩,?_⟩
  exact (correct (K:=G) (N:=N) (D:=D) s.toSetup m t.2.2.1 t.2.2.2.2.2
    (w 2) (w 3) ok).2 late

end

end CredProofs.Security.Concrete.SharpReply
