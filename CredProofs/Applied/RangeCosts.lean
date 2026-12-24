import CredProofs.Applied.SignedDate
import CredProofs.Applied.ReportCost

/-! App. D.C. Four tests of the returned DATE report, with the signing history used by the scorer alone. The limited event is a projection of the same tape. -/
namespace CredProofs.Applied.RangeCosts
open OracleComp ENNReal Schemes Primitives

open Security.Concrete Security.Concrete.WideWords Security.Concrete.ReplayKit
open Model Schemes.Honest Security.Concrete.Scalars Security.Concrete.IssuePrefix
open Security.Concrete.SignedPrefix
noncomputable section
variable {G N D S T : Type} [AddCommGroup G] [Module Fr G]
  [enum : Fintype N] [Nonempty N] {q : Nat}
  (cfg : SharpFrame.Config G N D)
  (d : Slots.Client (SharpFrame.Query G N D) G S T N (KeyedDate.Input G N D) q)
  (pre : Law (Phase (SharpFrame.Query G N D) Word G S (G × Registration.Vector6)))
local notation "f" => KeyedDate.install cfg
local notation "cl" => Collected.complete d (Slots.Protocol.key (KeyedDate.port cfg))
local notation "g" => issued (f) (cl) pre
local notation "e" => ReplayKit.read (f) (cl) pre
local notation "sh" => ReplayOrder.shuffle
local notation "pub" => PublicTrial.free (g)

def event (i : Fin 4) (z : (g).Trial) :=
  ∃ x : Fr, cfg.U ≠ 0 ∧ z.1.1.1.issuer = x • cfg.U ∧
  succeeds (fun r => KeyedDate.tests cfg x z.1.1.1.entitled r i)
    (Readers.originalReport (g) (e) z).2.2.2

def terms (keep : (g).Trial → Prop) : Cost :=
  ∑ i : Fin 4, probability ((pub).trials sh) (fun z => keep z ∧ event cfg d pre i z)

theorem split (keep : (g).Trial → Prop) :
    probability ((g).trials sh) (fun z => keep z ∧ (e).issuerEvent z) +
    probability ((g).trials sh) (fun z => keep z ∧ (e).localEvent z) ≤ terms cfg d pre keep := by
  have zero : probability ((g).trials sh) (fun z => keep z ∧ (e).localEvent z) = 0 := by
    have eq : (fun z => keep z ∧ (e).localEvent z) = fun _ => False := by
      funext z
      exact propext ⟨fun ⟨_,_,_,h⟩ => h,False.elim⟩
    rw [eq]
    simp [probability]
  rw [zero,add_zero]
  refine (ReportCost.price (f) (cl) pre (by decide) keep).trans ?_
  let hit := fun i z => keep z ∧ event cfg d pre i z
  refine le_trans ?_ (prEvent_exists_le ((pub).trials sh) hit)
  apply Lemmas.Probability.Bind.prob_mono
  rintro z _ ⟨h,a,ha,x,unit,key,i,test⟩
  exact ⟨i,h,x,unit,key,a,ha,test⟩

theorem four (u : Nat) (base : ReplayKit.prior (f) pre u) :
    (g).unsupported ≤ (g).miss (e) sh ∧
    (g).miss (e) sh ≤ (u : Cost)/Fintype.card N +
      ((q+6 : Nat) : Cost)*((ell : Cost)/Fintype.card Word) +
      terms cfg d pre (fun _ => True) ∧
    mean ((pub).trials sh) (pub).executions ≤ ((q+7 : Nat) : Cost) := by
  obtain ⟨_,_,sub,price,_⟩ := DateEntries.keyed cfg d pre u base
  have hi := split cfg d pre (fun _ => True)
  simp only [true_and] at hi
  rw [mul_one,add_assoc] at price
  refine ⟨sub,price.trans ?_,?_⟩
  · exact add_le_add le_rfl hi
  · exact ReportCost.spent (f) (cl) pre u base

theorem stopped (u : Nat) (base : ReplayKit.prior (f) pre u) (t : Nat) :
    let ran := fun z : (g).Trial => decide ((List.ofFn fun i => (z.2 i).2).sum ≤ t)
    let miss := probability ((g).trials sh) fun z =>
      (g).accepts z.1.1 z.1.2 ∧ ¬ (ran z ∧ (g).recovered (e) z)
    (g).unsupported ≤ miss ∧
    miss ≤ (u : Cost)/Fintype.card N +
      ((q+6 : Nat) : Cost)*((ell : Cost)/Fintype.card Word) +
      terms cfg d pre (fun z => ran z) + ((q+7 : Nat) : Cost)/((t+1 : Nat) : Cost) := by
  intro ran miss
  obtain ⟨_,_,sub,bound⟩ := DateEntries.capped cfg d pre u base t
  refine ⟨sub,bound.trans (add_le_add ?_ le_rfl)⟩
  rw [add_assoc]
  exact add_le_add le_rfl (split cfg d pre (fun z => ran z))

end

end CredProofs.Applied.RangeCosts
