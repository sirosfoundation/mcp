import CredProofs.Security.Holders.Middle

/-! §VII.D. Conditional product of all unreleased signatures, retaining keys, slot labels and cached releases. -/
namespace CredProofs.Security.Holders.Pending
open OracleComp ENNReal Schemes Primitives

open Model Schemes.Multiple Schemes.Roster
open Lemmas.Probability.Expectation Lemmas.Probability.Distance
noncomputable section
variable {A W Q X : Type} {o : Oracle A W}
  (s : Service o) (p : Port s Q) (live : Access s) (b : Counts)
  (judge : Q → (Fin 4 → W) → Bool) (sim : s.Simulation)
open Batch Funding
open Lemmas.Probability.Independent Lemmas.Probability.Refresh
abbrev Cell := Option (s.Request × Option s.Credential)
abbrev Slots := Fin s.slots → Cell s
abbrev Banks := Fin p.holders → Bank s
abbrev Draw := (q : s.Request) → live.allowed q = true → Law s.Credential
variable (d : Draw s live) (δ : Cost) {Z : Type}

def splitLaw : Prop := ∀ q h,
    sameLaw (live.sign q) (do
      if ← sim.ready q then return some (← d q h)
      else return none) ∧ distance (some <$> d q h) (live.sign q) ≤ δ

def slot : Cell s → Law (Cell s)
  | some (q,y) =>
    if h : live.allowed q = true then (fun w => some (q,some w)) <$> d q h
    else pure (some (q,y))
  | none => pure none

def load (v : Slots s) : Law (Slots s) :=
  independent s.slots (X := fun _ => Cell s) fun i => slot s live d (v i)

def build (a : Bank s) : Law (Bank s) :=
  (fun t => {a with live := t}) <$> load s live d a.live

def pad (v : Banks s p) : Law (Banks s p) :=
  independent p.holders (X := fun _ => Bank s) fun u => build s live d (v u)

theorem replace {n : Nat} {Y : Type} (g : Y → Law Y) (v : Fin n → Y) (i : Fin n) (y : Y)
    (f : (Fin n → Y) → Law Z) :
    (independent n (X := fun _ => Y) (fun u => g (Function.update v i y u)) >>= f) =ᵈ
      (do let w ← g y
          let t ← independent n (X := fun _ => Y) (fun u => g (v u))
          f (Function.update t i w)) := by
  have E := replaceOne (fun u => g (v u)) i (g y) f
  have he : Function.update (fun u => g (v u)) i (g y) =
      fun u => g (Function.update v i y u) := by
    funext a
    by_cases h : a = i
    · simp [h]
    · simp [Function.update_of_ne h]
  rw [he] at E
  exact E.symm.trans (EvalDistEq.bind_bind_swap _ _ _)

theorem change (v : Slots s) (i : Fin s.slots) (y : Cell s) (f : Slots s → Law Z) :
    (load s live d (Function.update v i y) >>= f) =ᵈ
      (do let w ← slot s live d y
          let t ← load s live d v
          f (Function.update t i w)) :=
  replace (slot s live d) v i y f

theorem update (v : Banks s p) (u : Fin p.holders) (a : Bank s) (f : Banks s p → Law Z) :
    (pad s p live d (Function.update v u a) >>= f) =ᵈ
      (do let t ← load s live d a.live
          let w ← pad s p live d v
          f (Function.update w u {a with live := t})) := by
  have E := replace (build s live d) v u a f
  simp only [build,bind_map_left] at E
  exact E

theorem pull (v : Banks s p) (u : Fin p.holders) (f : Banks s p → Law Z) :
    (pad s p live d v >>= f) =ᵈ
      (do let t ← load s live d (v u).live
          let w ← pad s p live d v
          f (Function.update w u {v u with live := t})) := by
  have E := update s p live d v u (v u) f
  rw [Function.update_eq_self] at E
  exact E

theorem empty (v : Slots s) (h : ∀ i, v i = none) {t : Slots s}
    (ht : possible (load s live d v) t) : t = v := by
  funext i
  have hi : possible (slot s live d (v i)) (t i) :=
    possible_coord_of_possible_independent (Y := fun _ => Cell s)
      (fun j => slot s live d (v j)) ht i
  simpa [possible,slot,h] using hi

theorem first {w : Banks s p} (hw : possible (pad s p live d (start s p).accounts) w) :
    w = (start s p).accounts := by
  funext u
  have hu : possible (build s live d ((start s p).accounts u)) (w u) :=
    possible_coord_of_possible_independent (Y := fun _ => Bank s)
      (fun j => build s live d ((start s p).accounts j)) hw u
  rw [possible,build,support_map] at hu
  obtain ⟨t,ht,eq⟩ := hu
  rw [← eq,empty s live d _ (fun _ => rfl) ht]
  rfl

theorem averaged {P R : Type} (u : Law P) (r : Law R)
    (f : P → R → Law Z) (g : R → Law Z) (fee : Cost)
    (ih : ∀ y, possible r y → distance (u >>= fun t => f t y) (g y) ≤ fee) :
    distance (u >>= fun t => r >>= f t) (r >>= g) ≤ fee := by
  rw [distance_congr (EvalDistEq.bind_bind_swap u r f) (EvalDistEq.refl _)]
  exact distance_bind_le_on_support _ _ _ ih

def stamp (z : State s p) (log : List s.Request) (k : Nat) (v : Banks s p) : State s p :=
  {z with journal := {z.journal with calls := k, successes := log}, accounts := v}
def price (z : State s p) := ((b.corrupt - z.journal.corrupt : Nat) : Cost) * δ
def clean (z : State s p) := ∀ u, inactive s live (z.accounts u)

abbrev Kernel (Z : Type) := Response s p → Law Z
variable (F G : Kernel s p Z)

def next : Prop := ∀ r z, clean s p live z → z.journal.stopped = false → ∀ log k,
  distance (pad s p live d z.accounts >>= fun v => F (r,stamp s p z log k v)) (G (r,z)) ≤
    price s p b δ z

def transition (z : State s p) (log : List s.Request) (k : Nat) (a : Move s p) : Prop :=
  distance (pad s p live d z.accounts >>= fun v =>
      step s p (Middle.hybrid s live sim) b judge none (stamp s p z log k v) a >>= F)
    (step s p live b judge (some sim) z a >>= G) ≤ price s p b δ z

theorem put {z : State s p} (ok : clean s p live z) (u : Fin p.holders) {a : Bank s}
    (ha : inactive s live a) : ∀ v, inactive s live (Function.update z.accounts u a v) := by
  intro v
  by_cases e : v = u
  · simpa [e] using ha
  · simpa [Function.update_of_ne e] using ok v

end

end CredProofs.Security.Holders.Pending
