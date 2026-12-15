-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.PublicAuxiliary

/-! # Local knowledge with auxiliary public parameters

There is one projected algorithm per slot and one allowed extractor
for that algorithm. Its public auxiliary input consists precisely of
the other parameters. No private setup draw enters the joint extractor,
and no reconstruction cost appears. The components can still depend
on the common public commitment parameters. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side

open Independent OracleComp OracleSpec ENNReal

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G PK A Context I T : Type} {L N P : ℕ}
    {S Z Y : Fin (P+1) → Type}
variable {k : Ceremony U S Z}
    (m : Protocol F R U G PK A Context I L N P S Z Y k)
    (c : Commitment F R U G) (b : Client U G PK I T N S Y)

local notation "Base" => U × Parameters S × T


variable [DecidableEq F]

def binding (e : Family m b) (u : U) : ProbComp (Option (OpeningPair F R)) := do
  let s ← packages (k.params u)
  let t ← b.coins
  let x := (u,s,t)
  compareOpenings (active m b x) <$> packages (fun i => e i x)

noncomputable def charge (e : Family m b) :=
  Pr{let z ← Session.Visible.showWith c.setup (binding m b e)}[Win c z.1 z.2]

theorem binding_eq (e : Family m b) :
    (fun z => (z.1.1, report m b z)) <$> actual m c b e =
      Session.Visible.showWith c.setup (binding m b e) := by
  simp only [Session.Visible.showWith,binding,actual,original,bind_assoc,pure_bind,map_bind,
    Functor.map_map]
  rfl

theorem aggregate (e : Family m b) (loss : Fin (P+1) → ℝ≥0∞)
    (bounds : ∀ i, Pr{let z ← localRun m c b i (e i)}[missed m c b i z] ≤ loss i) :
    Pr{let z ← actual m c b e}[accepts m b z.1 ∧ ¬ succeeds m c b z] ≤
      (∑ i, loss i) + charge m c b e := by
  rw [charge,← binding_eq m c b e,prEvent_map]
  refine (prEvent_mono _ _ _ (fun z h => cover m c b z h.1 h.2)).trans
    ((prEvent_or_le _ (anyMiss m c b) _).trans (add_le_add ?_ le_rfl))
  unfold anyMiss
  refine (prEvent_exists_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have H := bounds i
  rw [← (projection m c b e i).prEvent_eq,prEvent_map] at H
  exact H

variable {X W : Fin (P+1) → Type}
    {f : ∀ i, Individual.Task U (S i) (X i) (Y i) (W i)}
    (a : ∀ i, Adapter m c i (f i))
    (eligible : ∀ i, Individual.Admissible (U × Others S i) (S i) (X i) (Y i) (W i))

abbrev Extractors (U T : Type) (S W : Fin (P+1) → Type) :=
  ∀ i, Individual.Extractor (U × Others S i) (S i) T (W i)

def build (r : Extractors U T S W) : Family m b :=
  fun i => reader m c b (a i) (r i)

def Admitted (r : Extractors U T S W) : Prop :=
  ∀ i, (eligible i).reader _ (client m c b (a i)) (r i)

theorem knowledge (loss : Fin (P+1) → ℝ≥0∞)
    (know : ∀ i, (withOthers i (f i)).Knowledge (Independent.auxiliary c.setup k.params i)
      (eligible i) (loss i))
    (closed : ∀ i, (eligible i).prover _ (client m c b (a i))) :
    ∃ r : Extractors U T S W,
      let e := build m c b a r
      Admitted m c b a eligible r ∧
      ((fun z => (z.1,sent b z.1)) <$> actual m c b e =ᵈ
        (fun x => (x,sent b x)) <$> original k c b) ∧
      Pr{let z ← actual m c b e}[accepts m b z.1 ∧ ¬ succeeds m c b z] ≤
        (∑ i, loss i) + charge m c b e := by
  choose r ok using (fun i => know i T _ (closed i))
  refine ⟨r,fun i => (ok i).1,retained _ _ _ _,aggregate m c b _ loss ?_⟩
  intro i
  exact (transfer m c b (a i) (r i)).trans (ok i).2

/-- Resource preservation of the projected provers and the binding
client can be supplied as separate, explicit obligations. -/
theorem bounded (loss : Fin (P+1) → ℝ≥0∞) (β : ℝ≥0∞)
    (know : ∀ i, (withOthers i (f i)).Knowledge (Independent.auxiliary c.setup k.params i)
      (eligible i) (loss i))
    (closed : ∀ i, (eligible i).prover _ (client m c b (a i)))
    (secure : ∀ r, Admitted m c b a eligible r → charge m c b (build m c b a r) ≤ β) :
    ∃ r : Extractors U T S W,
      let e := build m c b a r
      Admitted m c b a eligible r ∧
      ((fun z => (z.1,sent b z.1)) <$> actual m c b e =ᵈ
        (fun x => (x,sent b x)) <$> original k c b) ∧
      Pr{let z ← actual m c b e}[accepts m b z.1 ∧ ¬ succeeds m c b z] ≤
        (∑ i, loss i) + β := by
  obtain ⟨r,ok,law,h⟩ := knowledge m c b a eligible loss know closed
  exact ⟨r,ok,law,h.trans (add_le_add le_rfl (secure r ok))⟩

end Socket.Credential.Disclosure.Abstract.Selected.Side
