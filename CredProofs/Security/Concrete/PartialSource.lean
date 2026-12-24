import CredProofs.Security.Concrete.SourceLaw

/-! App. E.B. A returned BBS packet projects into the corresponding unsuppressed law. A genuine mask refusal stays inside the latter. -/
namespace CredProofs.Security.Concrete.PartialSource
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Concrete.NativeRead Schemes.Honest
noncomputable section
variable {G H T N D : Type} [AddCommGroup G] [Module Fr G]
  [AddCommGroup H] [Module Fr H] [AddCommGroup T] [Module Fr T]
open Concrete.Triad Concrete.ThreeMarked Concrete.BbsPort Concrete.BbsReply
open Concrete.Kept Concrete.HeldView Model
open Lemmas.Probability.Rate Lemmas.Probability.Events
variable (s : Config G H T N D) (pm : Bool)

open Concrete.BbsEmpty Concrete.BbsMissing Concrete.SourceLaw Lemmas.Probability
variable (k : Frˣ) (m : Vector6) (n : N)
local notation "pk₀" => k.val • s.bp
local notation "nym₀" => Pseudonym.nym s.z s.scope m

def project (v : BbsReply.Coins) : Opening × Tape := (v.1,v.2.2.2)

theorem projection : project <$> draw BbsReply.Coins =ᵈ draw (Opening × Tape) := by
  let swap : BbsReply.Coins × (Opening × Tape) → BbsReply.Coins × (Opening × Tape) :=
    fun z => ((z.2.1,z.1.2.1,z.1.2.2.1,z.2.2),project z.1)
  have h : Function.Involutive swap := fun _ => rfl
  exact Uniform.swap project swap h.injective (fun _ => rfl)

omit [AddCommGroup G] [Module Fr G] in
theorem dominate {Y : Type} (x : Words → BbsReply.Coins → Y)
    (f : Opening → Tape → Words → Option (Retained G pm))
    (E : Option (Retained G pm) → Prop) (pass : Y → Prop)
    (h : ∀ w v, pass (x w v) → E (f v.1 v.2.2.2 w)) :
    probability (do let w ← words; let v ← draw BbsReply.Coins; pure (x w v)) pass ≤
      probability (frontLaw f) E := by
  let src : Law (Words × BbsReply.Coins) := do return (← words,← draw BbsReply.Coins)
  let F (z : Words × BbsReply.Coins) := f z.2.1 z.2.2.2.2 z.1
  have eq : F <$> src =ᵈ frontLaw f := by
    simp only [src,map_bind,map_pure,frontLaw]
    apply EvalDistEq.bind_right
    intro w
    have H := projection.bind_left (fun v => (pure (f v.1 v.2 w) : Law _))
    rw [bind_map_left] at H
    exact H
  have law : (fun z => x z.1 z.2) <$> src =
      (do let w ← words; let v ← draw BbsReply.Coins; pure (x w v)) := by
    simp only [src,map_bind,map_pure]
  unfold probability
  rw [← law,← eq.prEvent_eq,prEvent_map,prEvent_map]
  exact Bind.prob_mono src (fun z _ => h z.1 z.2)

variable [DecidableEq G]
def experiment (pair : G × G) : Source (View G H N D) (Option (Retained G pm)) where
  actual := issued s pm k m n
  simulated := publicView s pm (pk₀) pair (m 0) (nym₀) n
  cut := cut pm
  retained := frontLaw (Kept.actual s.toSetup pm m)
  error := 0
  missing := ((2 : Cost)^250)⁻¹

theorem supports (pair : G × G) (link : Visible.linked k.val pair)
    (nz : num s (pk₀) m ≠ 0) (hh : s.h ≠ 0) (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y)
    (ok : Owners.usable s.scope s.base s.z m) :
    (experiment s pm k m n pair).supports
      (frontLaw (dummy s.toSetup pm (hide pm (nym₀)))) := by
  refine ⟨?_,missing s pm k m n ok.2.2.1 hh cyc nz,?_,?_⟩
  · have eq := privacy s pm k m n pair link nz cyc ok.2.1
    exact (Distance.distance_congr eq EvalDistEq.rfl).le.trans (Distance.distance_self _).le
  · intro E
    apply Bind.prob_bind_le
    rintro (_|sig) _
    · simp [experiment,BbsEmpty.whole,probability,succeeds,cut,refusal]
    · exact dominate pm (presented s pm (pk₀) m sig n)
        (Kept.actual s.toSetup pm m) E (fun v => succeeds E (cut pm v))
        (fun w v => keeps s pm _ n w _ E)
  · intro E
    apply Bind.prob_bind_le
    rintro (_|_) _
    · simp [experiment,probability,succeeds,cut,refusal]
    · exact dominate pm (fun w v => emit s pm (pk₀) n w
        (BbsTape.build s (pk₀) pair (m 0) (hide pm (nym₀)) n w v).packet)
        (dummy s.toSetup pm (hide pm (nym₀))) E (fun v => succeeds E (cut pm v))
        (fun w v => keeps s pm _ n w _ E)
end

end CredProofs.Security.Concrete.PartialSource
