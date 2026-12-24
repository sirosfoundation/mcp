import CredProofs.Security.Concrete.AnswerPacket
import CredProofs.Security.Concrete.PsRead
import CredProofs.Security.Concrete.BbsScoring
import CredProofs.Security.Concrete.SharpSlots
import CredProofs.Security.Honest.KeyedRate

/-! App. D.C–D. The policy tests the actual signed coordinates before the signing draw. Success gives an authentication for the same issuer, point where applicable, and vector. -/
namespace CredProofs.Security.Concrete.SignedPrefix
open OracleComp ENNReal Schemes Primitives

open Model Concrete.ReplayKit Schemes.Honest
noncomputable section
variable {A I R S T N P E K C : Type} {q m : Nat}

open IssuePrefix Concrete.Registration Concrete.Scalars

def guarded (src : Source K I R C) (ok : I → R → Bool) : Source K I R C :=
  { src with sign := fun k r => if ok (src.publish k) r then src.sign k r else pure none }

theorem accept (src : Source K I R C) (ok : I → R → Bool) (k : K) (r : R) (a : C)
    (out : possible ((guarded src ok).sign k r) (some a)) :
    ok (src.publish k) r = true ∧ possible (src.sign k r) (some a) := by
  by_cases yes : ok (src.publish k) r = true
  · exact ⟨yes,by simpa only [guarded,yes,ite_true] using out⟩
  · simp [guarded,possible,yes] at out

def seedsAt (m : Vector6) := m 2 ≠ 0 ∧ m 3 ≠ 0
def publicRule (pm : Bool) (ok : I → Vector6 → Bool) (k : I) (m : Vector6) :=
  ok k m && (!pm || decide (m 2 ≠ 0 ∧ m 3 ≠ 0))

theorem seeds (ok : I → Vector6 → Bool) (k : I) (m : Vector6)
    (yes : publicRule true ok k m = true) : seedsAt m := by
  simp [publicRule] at yes
  exact yes.2

section
variable {G H V D : Type} [AddCommGroup G] [Module Fr G]
  [AddCommGroup H] [Module Fr H] [AddCommGroup V] [Module Fr V]
variable (p : PsPort.Config G H V N D) (b : BbsPort.Config G H V N D)

def ps : Source PSKeys (PsPort.Key H) Vector6 (G × G) :=
  ⟨IssuerKeys.psKeys,(PsPort.reg p).publish,(PsPort.reg p).sign⟩
theorem psValid (base : p.signBase ≠ 0) (k : PSKeys) (m : Vector6) (a : G × G)
    (out : possible ((ps p).sign k m) (some a)) :
    ∃ z, Relations.psCheck (PsPort.pairing p) p.bp ((ps p).publish k) m z :=
  ⟨a,(PsPort.issued p k m a base out).1⟩

variable [DecidableEq G]
def bbs : Source Frˣ H Vector6 (G × Fr) :=
  ⟨draw Frˣ,(BbsScoring.registration b).publish,(BbsScoring.registration b).sign⟩

theorem bbsValid (k : Frˣ) (m : Vector6) (a : G × Fr)
    (out : possible ((bbs b).sign k m) (some a)) :
    ∃ z, Relations.bbsCheck (BbsPort.pairing b) b.bp ((bbs b).publish k)
      (BbsPort.num b ((bbs b).publish k)) m z :=
  ⟨a,BbsScoring.signed b k m a out⟩
end

variable {G D : Type} [AddCommGroup G] [Module Fr G] [DecidableEq G]
  (h : SharpFrame.Config G N D)

def keyed (keys : Law Frˣ) : Source Frˣ G (G × Vector6) (G × Fr) :=
  ⟨keys,fun k => k.val • h.U,fun k r => Keyed.issue (draw Fr) h.B h.Y k.val r.1 r.2⟩

def policy (pm : Bool) (ok : G → G × Vector6 → Bool) (k : G) (r : G × Vector6) :=
  publicRule pm (fun i m => ok i (r.1,m)) k r.2

theorem keyedValid (keys : Law Frˣ) (k : Frˣ) (r : G × Vector6) (a : G × Fr)
    (out : possible ((keyed h keys).sign k r) (some a)) :
    ∃ x : Frˣ, (keyed h keys).publish k = x.val • h.U ∧ ∃ tag : G × Fr,
      tag.1 ≠ 0 ∧ x.val + tag.2 ≠ 0 ∧
        (x.val + tag.2) • tag.1 = Keyed.numerator h.B h.Y r.1 r.2 := by
  change possible (Keyed.issue (draw Fr) h.B h.Y k.val r.1 r.2) (some a) at out
  obtain ⟨den,good⟩ := Security.Honest.KeyedRate.issued _ _ _ _ _ _ _ out
  refine ⟨k,rfl,a,?_,den,good⟩
  intro zero
  rw [zero,smul_zero] at good
  simp [possible,Keyed.issue,← good] at out

end

end CredProofs.Security.Concrete.SignedPrefix
