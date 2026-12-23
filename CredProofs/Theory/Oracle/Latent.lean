import CredProofs.Theory.Oracle.Visits
import CredProofs.Lemmas.Probability.Refresh

/-! §V.D. Integrate the pending credentials independently. A slot can be refreshed without fixing which slot a client will request next. -/
namespace CredProofs.Theory.Oracle.Latent
open OracleComp ENNReal Model Primitives

open Model.Service
variable {A W X : Type} {o : Primitives.Oracle A W}
    (s : Service o) (b : Limits) (sim : s.Simulation)
open Lemmas.Probability.Distance LiveCells
noncomputable section

abbrev Factory := (q : s.Request) → s.admitted q = true → Law s.Credential
abbrev Cells := Fin s.slots → s.Slot
abbrev Kernel (Z : Type) := s.Reply × s.Journal → Law Z

variable (d : Factory s) {Z : Type} (δ : Cost)

def splitLaw : Prop := ∀ q h,
    sameLaw (s.issue q) (do
      if ← sim.ready q then return some (← d q h)
      else return none) ∧ distance (some <$> d q h) (s.issue q) ≤ δ

def unitLaw : s.Slot → Law s.Slot
  | .live q x pending =>
    if h : s.admitted q = true then (fun a => Slot.live q x (some a)) <$> d q h
    else pure (.live q x pending)
  | other => pure other

def fill (r : Cells s) : Law (Cells s) :=
  independent s.slots (X := fun _ => s.Slot) (fun i => unitLaw s d (r i))

theorem replace (r : Cells s) (i : Fin s.slots) (v : s.Slot) (f : Cells s → Law Z) :
    (fill s d (Function.update r i v) >>= f) =ᵈ
      (do let w ← unitLaw s d v
          let t ← fill s d r
          f (Function.update t i w)) := by
  have E := Lemmas.Probability.Refresh.replaceOne (fun a => unitLaw s d (r a)) i
    (unitLaw s d v) f
  have he : Function.update (fun a => unitLaw s d (r a)) i (unitLaw s d v) =
      fun a => unitLaw s d (Function.update r i v a) := by
    funext a
    by_cases h : a = i
    · simp [h]
    · simp [Function.update_of_ne h]
  rw [he] at E
  exact E.symm.trans (EvalDistEq.bind_bind_swap _ _ _)

theorem at_slot (r : Cells s) (i : Fin s.slots) {v : s.Slot} (hi : r i = v)
    (f : Cells s → Law Z) :
    (fill s d r >>= f) =ᵈ
      (do let w ← unitLaw s d v
          let t ← fill s d r
          f (Function.update t i w)) := by
  have h := replace s d r i v f
  rwa [show Function.update r i v = r by rw [← hi,Function.update_eq_self]] at h

def stamp (j : s.Journal) (log : List s.Request) (k : Nat) (v : Cells s) : s.Journal :=
  { j with cells := v, calls := k, successes := log }

def price (j : s.Journal) := ((b.corrupt - j.corrupt : Nat) : Cost) * δ

def clean (j : s.Journal) := ∀ i, Journal.delayed s (j.cells i)

theorem put {j : s.Journal} (ok : clean s j) (i : Fin s.slots) {v : s.Slot}
    (hv : Journal.delayed s v) : ∀ a, Journal.delayed s (Function.update j.cells i v a) := by
  intro a
  by_cases e : a = i
  · simpa [e] using hv
  · simpa [Function.update_of_ne e] using ok a

variable (F G : Kernel s Z)

def next : Prop := ∀ r j, clean s j → j.stopped = false → ∀ log k,
  distance (fill s d j.cells >>= fun v => F (r,stamp s j log k v)) (G (r,j)) ≤
    price s b δ j

def call (j : s.Journal) (log : List s.Request) (k : Nat) (a : s.Action) : Prop :=
  distance (fill s d j.cells >>= fun v => mixed s b sim (stamp s j log k v) a >>= F)
    (s.step b (some sim) j a >>= G) ≤ price s b δ j

theorem averaged {P Q : Type} (u : Law P) (r : Law Q)
    (f : P → Q → Law Z) (g : Q → Law Z) (fee : Cost)
    (ih : ∀ y, possible r y → distance (u >>= fun t => f t y) (g y) ≤ fee) :
    distance (u >>= fun t => r >>= f t) (r >>= g) ≤ fee := by
  rw [distance_congr (EvalDistEq.bind_bind_swap u r f) (EvalDistEq.refl _)]
  exact distance_bind_le_on_support _ _ _ ih

end

end CredProofs.Theory.Oracle.Latent
