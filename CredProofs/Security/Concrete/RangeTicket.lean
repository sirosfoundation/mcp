import CredProofs.Security.Concrete.RangeTables

/-! App. E.C. Guess one old reply or a fresh read per tag. The cover counts distinct words. Each actual preparation has exactly one winning ticket. -/
namespace CredProofs.Security.Concrete.RangeTicket
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G] {d : Nat}
open Concrete.RangeFrame
variable (s : Config G N D d)
open Concrete.RangeWallet
variable (k : Frˣ) (m : Values) (v : Frˣ) (sig : G × Fr) (n : N)
  (t : Prior G N D d)
local notation "pk" => k.val • s.U
local notation "makeR" => play s (pk) m v sig n
local notation "eqA" => Classical.typeDecidableEq (Query G N D d)
open Concrete.RangeTables
variable (book : Finset Word)
abbrev Ticket (b : Finset Word) := Fin 3 → Option ↥b
def blank : Ticket book := fun _ => none
def covered := ∀ a w, t a = some w → w ∈ book

def code (w : Option Word) : Option ↥book :=
  w.bind fun x => if h : x ∈ book then some ⟨x,h⟩ else none

def ticket (p : Packet G N D d) : Ticket book :=
  fun i => code book (t (address s p i))

def choose (w : Words) (j : Ticket book) : Words :=
  fun i => ((j i).map Subtype.val).getD (w i)

theorem correct (p : Packet G N D d) (w : Words) (h : covered t book) :
    choose book w (ticket s t book p) = route s t w p := by
  have eq (a : Query G N D d) :
      (code book (t a)).map Subtype.val = t a := by
    cases hw : t a with
    | none => rfl
    | some x => simp [code,h a x hw]
  funext i
  simp only [choose,ticket,eq]
  fin_cases i <;> rfl

open scoped Classical in
def check (w : Words) (j : Ticket book) (p : Packet G N D d) :=
  if j = ticket s t book p then some (output s t w p) else none

def attempt (issuer : G) (disc : Pair) (n : N) : Law (Option (Report G N D d)) := do
  let w ← Kept.words
  let j ← draw (Ticket book)
  let r ← draw (Tape d)
  return check s t book w j (RangePublic.build s issuer disc n (choose book w j) r)

open scoped Classical in
def flag {X : Type} (x : X) (j : Ticket book) := if j = blank book then some x else none

theorem one_draw (r : Tape d) (w : Words) (good : Good s) (ok : allowed s m)
    (h : covered t book) :
    (fun j => check s t book w j ((makeR) r (choose book w j))) <$> draw (Ticket book) =ᵈ
      flag book (output s t w (resolved s k m v sig n t r w)) <$> draw (Ticket book) := by
  classical
  let a := ticket s t book ((makeR) r 0)
  let perm := Equiv.swap a (blank book)
  have he := (Uniform.permute perm perm.injective).map
    (flag book (output s t w (resolved s k m v sig n t r w)))
  rw [← comp_map] at he
  refine EvalDistEq.trans ?_ he
  suffices hh : (fun j => check s t book w j ((makeR) r (choose book w j))) =
      flag book (output s t w (resolved s k m v sig n t r w)) ∘ perm from by rw [hh]
  funext j
  have ta : ticket s t book ((makeR) r (choose book w j)) = a := by
    unfold ticket a
    rw [aligned s k m v sig n r _ 0 good.range ok]
    rfl
  have same : perm j = blank book ↔ j = a := by
    have ha : perm a = blank book := Equiv.swap_apply_left _ _
    exact ⟨fun e => perm.injective (e.trans ha.symm),fun e => e.symm ▸ ha⟩
  simp only [check,ta,Function.comp_apply,flag,same]
  split
  next e =>
    rw [e]
    unfold a
    rw [correct s t book _ w h]
    rfl
  · rfl

theorem once [DecidableEq G] (good : Good s) (ok : allowed s m)
    (hs : possible (issue s k.val (v.val • s.H,m)) (some sig))
    (h : covered t book) :
    attempt s t book (pk) (disclose m) n =ᵈ (do
      let x ← RangeRun.program s k m v sig n t
      flag book x <$> draw (Ticket book)) := by
  refine EvalDistEq.trans ?_ ((rolled s k m v sig n t good.range ok).symm.bind_left
    (fun x => flag book x <$> draw (Ticket book)))
  simp only [attempt,bind_assoc,pure_bind]
  apply EvalDistEq.bind_right
  intro w
  let middle := (do
    let j ← draw (Ticket book)
    let r ← draw (Tape d)
    return check s t book w j ((makeR) r (choose book w j)))
  refine EvalDistEq.trans (show _ =ᵈ middle from ?_) ?_
  · apply EvalDistEq.bind_right
    intro j
    have eq := (RangePublic.fixed s k m v sig n (choose book w j) good ok hs).symm.map
      (check s t book w j)
    rw [← comp_map,← comp_map,map_eq_bind_pure_comp,map_eq_bind_pure_comp] at eq
    exact eq
  · refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
    apply EvalDistEq.bind_right
    intro r
    have eq := one_draw s k m v sig n t book r w good ok h
    rw [map_eq_bind_pure_comp] at eq
    exact eq
end

end CredProofs.Security.Concrete.RangeTicket
