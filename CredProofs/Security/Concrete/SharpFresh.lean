import CredProofs.Security.Concrete.SharpSample

/-! §VII.C. Compare the scored live packet to a draw with four prospective replies. Recompute the digest from the fresh commitments. No conditional success assumption. -/
namespace CredProofs.Security.Concrete.SharpFresh
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.SharpFrame
variable (s : Config G N D)
open Concrete.SharpTrace Concrete.SharpTape Concrete.SharpSample
variable [DecidableEq G] (k : Frˣ) (m : Vector6) (secret : Fr) (sig : G × Fr)
  (n : N) (t : Cache G N D)
variable (v : SharpReply.Tape)
local notation "playV" => SharpReply.play s (k.val • s.U) m secret sig n v
local notation "firstQ" => address s (playV 0)
local notation "cache" => oracle G N D
local notation "early" => SharpReply.gate s m secret v


omit [DecidableEq G] in
theorem released (ok : Owners.usable s.scope s.base s.z m)
    (clear : ∀ i, t (firstQ i) = none) (pre : early) (post : NativePair.ready s.toSetup v.2.2.2.2.2) (w : Words) :
    report s t (playV (decode ∘ w)) w =
      ((some (playV (decode ∘ w),w),some true), Writes.all cache t firstQ w) := by
  have goodV : good (playV (decode ∘ w)) := pre
  have lateV : keep s (playV (decode ∘ w)) :=
    (FamilyTape.gate s.toSetup m v.2.2.1 _ _ v.2.2.2.2.2).mpr post
  simp only [report,record,ite_eq_left goodV,ite_eq_left lateV,
    SharpReply.aligned s _ m secret sig n v w ok,
    Restore.on_release _ _ _ _ _ (distinct s (playV 0)) clear]
  rfl

omit [DecidableEq G] in
theorem refused (ok : Owners.usable s.scope s.base s.z m)
    (clear : ∀ i, t (firstQ i) = none) (pre : early) (post : ¬ NativePair.ready s.toSetup v.2.2.2.2.2) (w : Words) :
    report s t (playV (decode ∘ w)) w =
      ((none,none), Writes.prep cache t firstQ (w 0) (w 1) (w 2)) := by
  have goodV : good (playV (decode ∘ w)) := pre
  have lateV : ¬ keep s (playV (decode ∘ w)) :=
    mt (FamilyTape.gate s.toSetup m v.2.2.1 _ _ v.2.2.2.2.2).mp post
  simp only [report,record,ite_eq_left goodV,ite_eq_right lateV,
    SharpReply.aligned s _ m secret sig n v w ok,Restore.late _ _ _ _ clear]
  rfl

omit [DecidableEq G] in
theorem denied (pre : ¬ early) (w : Words) :
    report s t (playV (decode ∘ w)) w = ((none,none),t) := by
  have no : ¬ good (playV (decode ∘ w)) := pre
  simp only [report,record,ite_eq_right no]
  rfl

def real : Law (View G N D) :=
  SharpDisplay.run s (k.val • s.U) m secret sig n t v >>= finish s k.val n

theorem clear_trial (h : Ready s k m secret sig) (clear : ∀ i, t (firstQ i) = none) :
    real s k m secret sig n t v =ᵈ shadow s k m secret sig n t v := by
  have inj := distinct s (playV 0)
  by_cases pre : early
  · by_cases post : NativePair.ready s.toSetup v.2.2.2.2.2
    · simp only [real,SharpDisplay.run,ite_eq_left pre,ite_eq_left post,
        Writes.read_all _ _ _ inj clear,bind_assoc,pure_bind,shadow]
      refine EvalDistEq.bind_right _ fun w => ?_
      have hit : ∀ i, Writes.all cache t firstQ w (address s (playV (decode ∘ w)) i) =
          some (w i) := by
        rw [SharpReply.aligned s _ m secret sig n v w h.ok]
        exact Writes.stored _ _ _ inj w
      have yes := SharpReply.valid s k m secret sig n v w h.ok h.base h.diff h.nz h.signed pre post
      rw [reads s _ _ _ _ w yes hit,released s k m secret sig n t v h.ok clear pre post w]
    · simp only [real,SharpDisplay.run,ite_eq_left pre,ite_eq_right post,
        bind_assoc,pure_bind,shadow]
      refine ((Writes.read_three cache t _ inj clear).bind_left
        (fun u => finish s k.val n (none,u))).trans ?_
      rw [bind_assoc]
      refine EvalDistEq.bind_right _ fun w => ?_
      rw [pure_bind,refused s k m secret sig n t v h.ok clear pre post w]
      exact EvalDistEq.rfl
  · simp only [real,SharpDisplay.run,ite_eq_right pre,pure_bind,shadow,
      denied s k m secret sig n t v pre]
    exact (EvalDistEq.bind_const _ _).symm
end

end CredProofs.Security.Concrete.SharpFresh
