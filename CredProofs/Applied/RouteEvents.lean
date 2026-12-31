import CredProofs.Applied.RouteJoin

/-! One reader and one opening relation for both scores. The earlier success supplies the row, not just its existence without evidence. -/
namespace CredProofs.Applied.RouteB
open Security.Concrete
open OracleComp ENNReal Schemes Primitives Model Schemes.Honest
open Scalars Registration NativePair Triad PublicScore Wiring
noncomputable section
variable {G K N D B F Sig X S T : Type} [AddCommGroup G] [Module Fr G]
  (s : Inputs K N D G B F Sig X) {q : Nat}
local notation "Addr" => Query K N D G F
local notation "New" => Submitted K N D G B
local notation "Old" => AnswerPacket.Packet (PublicDate.Request K N D G B) 2

/-- The gate on the vector is a scoring rule, supplied after extraction. -/
def passes {m : Nat} {U V : Type} (f : Slots.Protocol (Addr) K Vector6 N U V m)
    (gate : Vector6 → Prop) (k : K) (p : U) (v : Fin m → Option U) : Prop :=
  succeeds (fun r => ∃ a, gate a ∧ f.explains k a p r) (Slots.assemble f p v)

def restrictPeers (v : Fin 3 → Option (New)) (i : Fin 2) := (v i.castSucc).map dropPM

theorem promote (gate : Vector6 → Prop) (k : K) (p : New) (v : Fin 3 → Option (New))
    (old : passes (date s) gate k (dropPM p) (restrictPeers v))
    (pm : ∃ t, v 2 = some t ∧ Slots.beside (full s) k p 2 t) :
    passes (full s) gate k p v ∨ succeeds (disagreement s p) (Slots.assemble (full s) p v) := by
  obtain ⟨t,tv,localOK⟩ := pm
  obtain ⟨r,old,m,hm,good⟩ := old
  have avail : ∀ i, (restrictPeers v i).isSome := by
    unfold Slots.assemble at old
    split at old
    · assumption
    · contradiction
  have all : ∀ i, (v i).isSome := by
    simp only [restrictPeers,Option.isSome_map] at avail
    intro i
    fin_cases i
    · exact avail 0
    · exact avail 1
    · exact Option.isSome_iff_exists.mpr ⟨t,tv⟩
  let a := fun i => (v i).get (all i)
  have va : v = fun i => some (a i) := funext fun _ => (Option.some_get _).symm
  have at2 : a 2 = t := Option.some.inj ((congrFun va 2).symm.trans tv)
  have project : restrictPeers v = fun i => some (dropPM (a i.castSucc)) := by
    funext i
    unfold restrictPeers
    rw [congrFun va i.castSucc]
    rfl
  rw [project, Slots.all] at old
  cases old
  rw [← at2] at localOK
  unfold passes
  rw [va,Slots.all]
  rcases attach s k p a m good localOK with joined|clash
  · exact Or.inl ⟨_,rfl,m,hm,joined⟩
  · exact Or.inr ⟨_,rfl,clash⟩

variable (d : Slots.Client (Query K N D G F) K S T N (Submitted K N D G B) q)
  (pre : Law (Phase (Query K N D G F) Word K S Vector6)) (nonce : Law N) (o : Oracle (Query K N D G F) Word)
local notation "extG" => (Slots.game (full s) d pre nonce o)
local notation "dateG" => (Slots.game (date s) (Route.project dropPM d) pre nonce o)

def reader := Slots.reader (full s) d pre nonce o
  (fun k l p => PublicSlots.issuer s k l p.1) (fun k l p => localTest s k l p.1)

def badPM (z : (extG).Trial) : Prop :=
  (extG).accepts z.1.1 z.1.2 ∧
  ¬ succeeds ((extG).partner z.1.1 z.1.2 (2 : Fin 3)) (z.2 (2 : Fin 3)).1

def badLink (z : (extG).Trial) : Prop :=
  (extG).accepts z.1.1 z.1.2 ∧
  succeeds (disagreement s z.1.2.1) (Slots.compute (full s) d pre nonce o z.1.2 z.2)

theorem localEvent (z : (extG).Trial) (h : badLink s d pre nonce o z) :
    (reader s d pre nonce o).localEvent z := by
  obtain ⟨r,v,conflict⟩ := h.2
  exact ⟨r,v,reported s _ _ conflict _ _⟩

variable (gate : K → List Vector6 → Vector6 → Prop)

def failure (z : (extG).Trial) : Prop :=
  (extG).accepts z.1.1 z.1.2 ∧ ¬ passes (full s)
    (gate z.1.1.1.issuer z.1.1.1.entitled) z.1.1.1.issuer z.1.2.1
    (Slots.peers (full s) d pre nonce o z.1.2 z.2)

def test (x : (dateG).Context) (p : Old) (v : Fin 2 → Option (Old)) : Prop :=
  ¬ passes (date s) (gate x.1.issuer x.1.entitled) x.1.issuer p v

theorem inclusion (z : (extG).Trial) (miss : failure s d pre nonce o gate z) :
    (Route.projectedBad (full s) (date s) dropPM d pre nonce o (test s d pre nonce o gate) z ∨
      badPM s d pre nonce o z) ∨ badLink s d pre nonce o z := by
  by_cases pm : succeeds ((extG).partner z.1.1 z.1.2 (2 : Fin 3)) (z.2 (2 : Fin 3)).1
  · by_cases earlier : test s d pre nonce o gate z.1.1 (dropPM z.1.2.1)
        (Route.earlier (full s) dropPM d pre nonce o z)
    · exact Or.inl (Or.inl ⟨miss.1,earlier⟩)
    have h := Sibling.picked (full s) d pre nonce o z 2 pm
    exact Or.inr ⟨miss.1,(promote s _ _ _ _ (not_not.mp earlier) h).resolve_left miss.2⟩
  · exact Or.inl (Or.inr ⟨miss.1,pm⟩)

open Lemmas.Probability.Bind
variable (sh : Word → Law (List Word))

/-- The extra charge refers to one PM sibling on the actual three-role replay. -/
theorem transfer :
    probability ((extG).trials sh) (failure s d pre nonce o gate) ≤
      probability ((dateG).trials sh) (Route.originalBad (date s) dropPM d pre nonce o
        (test s d pre nonce o gate)) +
      probability ((extG).trials sh) (badPM s d pre nonce o) +
      probability ((extG).trials sh) (badLink s d pre nonce o) := by
  refine (prob_mono _ (fun z _ fail => inclusion s d pre nonce o gate z fail)).trans ?_
  refine (prEvent_or_le _ _ _).trans (add_le_add ?_ le_rfl)
  exact (prEvent_or_le _ _ _).trans
    (add_le_add (Route.comparison _ _ _ d pre nonce o sh (projection s) _) le_rfl)

theorem loggedTransfer (e l : K → List Vector6 → Old → PublicDate.Evidence Sig X → Prop) :
    (extG).miss (reader s d pre nonce o) sh ≤
      (dateG).miss (Slots.reader (date s) (Route.project dropPM d) pre nonce o e l) sh +
      probability ((extG).trials sh) (badPM s d pre nonce o) +
      probability ((extG).trials sh) (badLink s d pre nonce o) :=
  transfer s d pre nonce o (fun _ log m => m ∈ log) sh

/-- Drop membership, but still recover the full authenticated vector,
authenticator, commitment openings and predicate witnesses. -/
theorem openingTransfer :
    probability ((extG).trials sh) (failure s d pre nonce o (fun _ _ _ => True)) ≤
      probability ((dateG).trials sh) (Route.originalBad (date s) dropPM d pre nonce o
        (test s d pre nonce o (fun _ _ _ => True))) +
      probability ((extG).trials sh) (badPM s d pre nonce o) +
      probability ((extG).trials sh) (badLink s d pre nonce o) :=
  transfer s d pre nonce o _ sh

end
end CredProofs.Applied.RouteB
