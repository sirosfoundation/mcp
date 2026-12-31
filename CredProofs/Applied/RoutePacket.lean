import CredProofs.Applied.RouteTransfer
import CredProofs.Security.Concrete.PublicDate
import CredProofs.Security.Concrete.SignedPrefix

/-! The public client drops only the last answer and the pseudonym proof. Both roles keep the original header. -/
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

/- Projection of the native transcripts, adapted from the supplied five checks. -/
def keep (p : Packet K N D G B) : PublicDate.Request K N D G B :=
  (p.header,p.body,p.family.date)

def slot (i : Fin 2) : Fin 3 := i.castSucc

theorem retained_addresses (p : Packet K N D G B) (i : Fin 2) :
    (PublicDate.port s).key (keep p) i =
      (PublicSlots.protocol s).key p (slot i) := by
  fin_cases i <;> rfl

theorem retained_checks (k : K) (p : Packet K N D G B) (i : Fin 2) (w : Honest.Word) :
    (PublicDate.port s).check k (keep p) i w =
      (PublicSlots.protocol s).check k p (slot i) w := by
  fin_cases i <;> rfl

theorem retained_acceptance (k : K) (n : N) (p : Packet K N D G B) (w : Words)
    (a : Triad.accepts s k n p w) :
    (PublicDate.port s).mandatory k n (keep p) ∧
    (PublicDate.port s).session (keep p) = n ∧
    ∀ i, (PublicDate.port s).check k (keep p) i (w (slot i)) := by
  refine ⟨a.1, a.1.2.1, ?_⟩
  intro i
  fin_cases i
  · exact a.2.1
  · exact a.2.2.1

theorem retained_pairs (k : K) (p : Packet K N D G B) (v : Fin 3 → Packet K N D G B)
    (a : ∀ i, Slots.beside (PublicSlots.protocol s) k p i (v i)) :
    ∀ i, Slots.beside (PublicDate.port s) k (keep p) i (keep (v (slot i))) := by
  intro i
  unfold Slots.beside
  simp only [retained_addresses,retained_checks]
  exact a (slot i)

theorem retained_output (p : Packet K N D G B) (v : Fin 3 → Packet K N D G B) :
    (PublicDate.port s).extract (keep p) (fun i => keep (v (slot i))) =
      ((PublicSlots.extract s p v).core, (PublicSlots.extract s p v).parts.range) := by
  rfl


def dropPM (p : New) : Old := (keep p.1,Route.cut p.2)

/-- The same declared-word operation as AnswerPacket.port, before a correctness proof. -/
def submit {A I R P E : Type} {m : Nat} (f : Slots.Protocol A I R N P E m) :
    Slots.Protocol A I R N (AnswerPacket.Packet P m) E m where
  issued := f.issued
  key p := f.key p.1
  session p := f.session p.1
  mandatory k n p := f.mandatory k n p.1
  check k p i w := p.2 i = w ∧ f.check k p.1 i w
  explains k r p := f.explains k r p.1
  extract p ps := f.extract p.1 (fun i => (ps i).1)

def full := submit (PublicSlots.protocol s)
def date := submit (PublicDate.port s)

theorem samePort (auth : PublicSlots.credential s) :
    date s = (AnswerPacket.declared (PublicDate.install s auth)).port := rfl

theorem sameSlots :
    rangeOnly.positions = overlap.positions ∧ rangeOnly.date = overlap.date ∧
    overlap.positions ∘ overlap.coefficients = ![(2 : Fin 6),1] := by
  refine ⟨rfl,rfl,?_⟩
  funext i
  fin_cases i <;> rfl

def policy (ok : K → Vector6 → Bool) (k : K) (m : Vector6) :=
  ok k m && Registration.admits m

theorem permitted (ok : K → Vector6 → Bool) (k : K) (m : Vector6) :
    SignedPrefix.publicRule false (policy ok) k m = true ↔
      ok k m = true ∧ ∀ i, m (overlap.positions (overlap.coefficients i)) ≠ 0 := by
  simp only [SignedPrefix.publicRule,policy,Registration.admits,Bool.not_false,Bool.true_or,
    Bool.and_true,Bool.and_eq_true,decide_eq_true_eq]
  exact and_congr_right fun _ => ⟨fun a i => by fin_cases i; exact a.2; exact a.1,
    fun a => ⟨a 1,a 0⟩⟩

theorem projection : Route.Retains (full s) (date s) dropPM where
  key p i := retained_addresses s p.1 i
  nonce _ := rfl
  start _ _ _ a := a
  test k p i w := congrArg (fun x => p.2 i.castSucc = w ∧ x) (retained_checks s k p.1 i w)
  fresh p i ne := by
    have e : i.castSucc = (2 : Fin 3) := Triad.injective s p.1 ne
    exact (show i.val < 2 from i.isLt).ne (congrArg Fin.val e)

variable (d : Slots.Client (Query K N D G F) K S T N (Submitted K N D G B) q)
  (pre : Law (Phase (Query K N D G F) Word K S Vector6)) (nonce : Law N) (o : Oracle (Query K N D G F) Word)
local notation "extG" => (Slots.game (full s) d pre nonce o)
local notation "dateG" => (Slots.game (date s) (Route.project dropPM d) pre nonce o)

theorem submitted (x : (extG).Context) (w : (extG).Words) :
    (dateG).contexts = (extG).contexts ∧
    Route.related (full s) (date s) dropPM d pre nonce o
      ((extG).run x w) ((dateG).run x (Route.cut w)) ∧
    ((extG).accepts x ((extG).run x w) → (dateG).accepts x ((dateG).run x (Route.cut w))) := by
  have r := Route.run _ _ _ d pre nonce o (projection s) x w
  exact ⟨rfl,r,Route.accepts _ _ _ d pre nonce o (projection s) x r⟩

end
end CredProofs.Applied.RouteB
