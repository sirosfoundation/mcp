import CredProofs.Security.Concrete.Restore
import CredProofs.Security.Concrete.SharpTape
import CredProofs.Security.Concrete.SharpTrace
import CredProofs.Security.Concrete.TagLayout

/-! §VII.C. Compute the public notice from one draw. Keep the table and all four words. The public program never uses the private issuer test. -/
namespace CredProofs.Security.Concrete.SharpSample
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.SharpFrame
variable (s : Config G N D)
open Concrete.SharpTrace Concrete.SharpTape
abbrev View (G N D : Type) := Notice G N D × Cache G N D

def board (issuer : G) (d : Fr) (nym : G) (n : N) : Law (Packet G N D × Words) := do
  let w ← Writes.words (oracle G N D)
  let t ← draw SharpReply.Tape
  return (build s issuer d nym n (decode ∘ w) t,w)

open scoped Classical in
def record (t : Cache G N D) (p : Packet G N D) (w : Words) :
    Option (Packet G N D × Words) × Cache G N D :=
  if good p then
    Restore.resume (oracle G N D) t (address s p) w (if keep s p then some (p,w) else none)
  else (none,t)

def report (t : Cache G N D) (p : Packet G N D) (w : Words) : View G N D :=
  let (out,v) := record s t p w
  ((out,out.map (fun _ => true)),v)

def notice (issuer : G) (d : Fr) (nym : G) (n : N) (t : Cache G N D) : Law (View G N D) := do
  let (p,w) ← board s issuer d nym n
  return report s t p w

theorem distinct (p : Packet G N D) : Function.Injective (address s p) :=
  Function.LeftInverse.injective (g := TagLayout.index) (fun i => (TagLayout.tags s p i).2)

theorem returned (t u : Cache G N D) (p r : Packet G N D) (w y : Words)
    (h : record s t p w = (some (r,y),u)) :
    r = p ∧ y = w ∧ good p ∧ keep s p ∧ ∀ i, u (address s p i) = some (w i) := by
  unfold record at h
  split at h
  · rename_i ok
    obtain ⟨eq,rfl⟩ := Restore.released _ _ _ _ _ _ _ h
    split at eq
    · rename_i late
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      exact ⟨rfl,rfl,ok,late,Writes.stored _ _ _ (distinct s p) w⟩
    · cases eq
  · cases h

def shadow (k : Frˣ) (m : Vector6) (secret : Fr) (sig : G × Fr)
    (n : N) (t : Cache G N D) (v : SharpReply.Tape) : Law (View G N D) := do
  let w ← Writes.words (oracle G N D)
  return report s t (SharpReply.play s (k.val • s.U) m secret sig n v (decode ∘ w)) w

variable [DecidableEq G] (k : Frˣ) (m : Vector6) (secret : Fr) (sig : G × Fr)

structure Ready : Prop where
  ok : Owners.usable s.scope s.base s.z m
  base : s.U ≠ 0
  diff : s.U ≠ s.H
  nz : Keyed.numerator s.B s.Y (secret • s.H) m ≠ 0
  signed : possible (Keyed.issue (draw Fr) s.B s.Y k.val (secret • s.H) m) (some sig)
  gen : ∀ y : G, ∃ d : Fr, d • s.U = y
  cyc : ∀ y : G, ∃ d : Fr, d • s.h = y

private theorem observe {A B C : Type} (src : Law A) (f g : A → B) (h : B → C)
    (law : f <$> src =ᵈ g <$> src) :
    (src >>= fun a => pure (h (f a))) =ᵈ (src >>= fun a => pure (h (g a))) := by
  have E := law.map h
  rw [← comp_map,← comp_map,map_eq_bind_pure_comp,map_eq_bind_pure_comp] at E
  exact E

theorem comparison (n : N) (t : Cache G N D) (h : Ready s k m secret sig) :
    (draw SharpReply.Tape >>= shadow s k m secret sig n t) =ᵈ
      notice s (k.val • s.U) (m 0) (Pseudonym.nym s.z s.scope m) n t := by
  let make := fun v w => SharpReply.play s (k.val • s.U) m secret sig n v (decode ∘ w)
  refine (EvalDistEq.bind_bind_swap (draw SharpReply.Tape) (Writes.words (oracle G N D))
    (fun v w => pure (report s t (make v w) w))).trans ?_
  simp only [notice,board,bind_assoc,pure_bind]
  refine EvalDistEq.bind_right _ fun w => ?_
  have auth := (Security.Honest.KeyedRate.issued _ _ _ _ _ _ _ h.signed).2
  exact observe _ (fun v => make v w)
    (build s (k.val • s.U) (m 0) (Pseudonym.nym s.z s.scope m) n (decode ∘ w))
    (fun p => report s t p w)
    (public_law s m secret sig n (decode ∘ w) k h.gen h.cyc auth h.nz h.ok.2.1)

end

end CredProofs.Security.Concrete.SharpSample
