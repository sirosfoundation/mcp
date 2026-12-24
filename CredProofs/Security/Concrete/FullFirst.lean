import CredProofs.Security.Concrete.FullFrame
import CredProofs.Security.Concrete.ChosenAnswers

/-! App. E.C. The three-role component retains its public preparation on refusal. Earlier answers override the independent reply draws. -/
namespace CredProofs.Security.Concrete.FullFirst
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.SharpFrame
variable (s : Config G N D)
open Concrete.FullFrame
variable (k : Frˣ) (m : Vector6) (secret : Fr) (sig : G × Fr) (n : N)
  (t : Cache G N D)
local notation "pk₀" => k.val • s.U
local notation "nym₀" => Pseudonym.nym s.z s.scope m

def response (v : SharpReply.Tape) (w : Triple) : Stem G N D :=
  head3 (SharpReply.play s pk₀ m secret sig n v (decode ∘ extend w 0))

def publicResponse (issuer : G) (d : Fr) (y : G) (n : N)
    (v : SharpReply.Tape) (w : Triple) : Stem G N D :=
  head3 (SharpTape.build s issuer d y n (decode ∘ extend w 0) v)

def allowed (f : Front3 G N D) := f.2.blinded ≠ 0 ∧ ∀ j, f.1.commitments j ≠ 0

def route (w : Triple) (p : Stem G N D) := Lookup.lookup true t (addr3 s p) w

open scoped Classical in
def record (p : Stem G N D) (w : Triple) : FirstPart G N D :=
  if allowed p.front then (p.front,some p,Lookup.store (oracle G N D).equal true t (addr3 s p) w)
  else (p.front,none,t)

open scoped Classical in
def read (v : SharpReply.Tape) : Law (FirstPart G N D) :=
  let make := response s k m secret sig n v
  let f := (make 0).front
  if allowed f then (do
    let (a,t') ← Lookup.read (oracle G N D).equal true t (addr3 s (make 0))
    return (f,some (make a),t'))
  else pure (f,none,t)

def program := draw SharpReply.Tape >>= read s k m secret sig n t

def simulator (issuer : G) (d : Fr) (y : G) (n : N) (t : Cache G N D) := do
  let w ← Kept.words
  let v ← draw SharpReply.Tape
  return record s t (publicResponse s issuer d y n v w) w

variable (v : SharpReply.Tape)
local notation "make₃" => response s k m secret sig n v
def resolved (w : Triple) := make₃ (route s t w (make₃ 0))
def output (w : Triple) (p : Stem G N D) := record s t p (route s t w p)

theorem aligned (w y : Triple) (ok : Owners.usable s.scope s.base s.z m) :
    addr3 s (make₃ w) = addr3 s (make₃ y) := by
  simp only [response,agree,SharpReply.aligned s pk₀ m secret sig n v _ ok]

theorem lookup (w : Triple) (ok : Owners.usable s.scope s.base s.z m) :
    route s t w (resolved s k m secret sig n t v w) = route s t w (make₃ 0) := by
  unfold route resolved
  rw [aligned s k m secret sig n v _ 0 ok]

theorem actual (ok : Owners.usable s.scope s.base s.z m) :
    read s k m secret sig n t v =ᵈ (do let w ← Kept.words; return output s t w (resolved s k m secret sig n t v w)) := by
  let p := make₃ 0
  by_cases h : allowed p.front
  · rw [read,ite_eq_left h]
    refine ((Lookup.supplied (oracle G N D).equal true t _ (FullFrame.distinct s p)).bind_left _).trans ?_
    simp only [bind_assoc,pure_bind]
    apply EvalDistEq.bind_right
    intro w
    have enabled : allowed (resolved s k m secret sig n t v w).front := h
    rw [output,lookup s k m secret sig n t v w ok,record,ite_eq_left enabled]
    unfold resolved
    rw [aligned s k m secret sig n v (route s t w (make₃ 0)) 0 ok]
    rfl
  · rw [read,ite_eq_right h]
    refine EvalDistEq.trans (EvalDistEq.bind_const Kept.words _).symm ?_
    apply EvalDistEq.bind_right
    intro w
    have disabled : ¬ allowed (resolved s k m secret sig n t v w).front := h
    rw [output,record,ite_eq_right disabled]
    exact EvalDistEq.rfl
end

end CredProofs.Security.Concrete.FullFirst
