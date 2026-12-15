-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.ProjectionTape

/-! # Using individual extractors that see their prover's setup coins

The local experiment gets the common public parameter and the single
challenged public setup. The projected prover uses coins for the other
public parameters and for the original prover. A local extractor can
inspect both. In the joint experiment the extractor has to use the real
public tuple, and has only the original prover's tape. The additional
randomness comes from the stated public reconstruction kernels. -/

namespace Socket.Credential.Disclosure.Abstract.Tape

open Independent OracleComp OracleSpec ENNReal

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G PK A Context T Z : Type} {L N P : ℕ}
    (X : Request F PK A Context L N P) (c : Commitment F R U G)
    {S Y : Fin (P+1) → Type}
    (d : System (R := R) (G := G) (U := U) X S Y)
    (b : Prover U G PK T N S Y) (i : Fin (P+1))
    (p : ProjectionTape d.params i Z)

/-- The reader gets the common public data, its own local public
parameter and the private tape of the projected prover. -/
abbrev OnTape (R U Z T : Type) (S : Fin (P+1) → Type) (i : Fin (P+1)) :=
  U → S i → Z → T → ProbComp (Option (Evidence X R i))

variable (r : OnTape X R U Z T S i)

def challenged : ProbComp (LocalView X R U G S Y i) := do
  let u ← c.setup
  let a ← d.params u i
  let v ← p.coins
  let t ← b.coins
  let o := b.prove u (p.install u a v) t
  let w ← r u a v t
  pure ⟨u,a,o.1,o.2.1,o.2.2 i,w⟩

/-- No setup tape is passed to the joint reader. -/
def lift : Reader X R U T S i := fun u s t => do
  let v ← p.recover u s
  r u (s i) v t

def render (u : U) (x : Parameters S × Z) : ProbComp (LocalView X R U G S Y i) := do
  let t ← b.coins
  let o := b.prove u x.1 t
  let w ← r u (x.1 i) x.2 t
  pure ⟨u,x.1 i,o.1,o.2.1,o.2.2 i,w⟩

theorem local_eq :
    challenged X c d b i p r =
      (do let u ← c.setup
          p.projected u >>= render X b i r u) := by
  simp only [challenged,ProjectionTape.projected,render,bind_assoc,pure_bind,p.given]

theorem trial_eq :
    observe X i <$> trial X c d b i (lift X d i p r) =ᵈ
      (do let u ← c.setup
          p.reconstructed u >>= render X b i r u) := by
  simp only [trial,lift,original,originalAt,render,ProjectionTape.reconstructed,
    bind_assoc,pure_bind,map_eq_bind_pure_comp,Function.comp_def]
  refine EvalDistEq.bind_right _ fun u => EvalDistEq.bind_right _ fun s => ?_
  exact EvalDistEq.bind_bind_swap b.coins (p.recover u s) (fun t v => do
    let o := b.prove u s t
    let w ← r u (s i) v t
    pure (⟨u,s i,o.1,o.2.1,o.2.2 i,w⟩ : LocalView X R U G S Y i))

theorem lifted (law : ∀ u, p.Exact u) :
    observe X i <$> trial X c d b i (lift X d i p r) =ᵈ challenged X c d b i p r := by
  rw [local_eq]
  exact (trial_eq X c d b i p r).trans
    (EvalDistEq.bind_right _ fun u => (law u).bind_left (render X b i r u))

noncomputable def localError : ℝ≥0∞ :=
  Pr{let v ← challenged X c d b i p r}[badView X c d i v]

theorem lift_error (law : ∀ u, p.Exact u) :
    error X c d b i (lift X d i p r) = localError X c d b i p r := by
  unfold localError error
  rw [← (lifted X c d b i p r law).prEvent_eq,prEvent_map]
  rfl

variable [DecidableEq F]

/-- Quantifiers range over local readers of the projected provers.
The joint reader runs them on reconstructed private inputs. The
binding client is the one built from those very joint readers. -/
theorem compose {W : Fin (P+1) → Type} (a : ∀ j, ProjectionTape d.params j (W j))
    (exactSetup : ∀ j u, (a j).Exact u)
    (loss : Fin (P+1) → ℝ≥0∞)
    (localProofs : ∀ j, ∃ E : OnTape X R U (W j) T S j,
      localError X c d b j (a j) E ≤ loss j) :
    ∃ E : ∀ j, OnTape X R U (W j) T S j,
      let e : Readers X R U T S := fun j => lift X d j (a j) (E j)
      (Prod.fst <$> joint X c d b e =ᵈ original X c d b) ∧
        Pr{let z ← joint X c d b e}[accepts X d z.1 ∧
          ¬ Returned X c z.1.common z.1.key z.1.vector z.2] ≤
          (∑ j, loss j) + bindingAdvantage X c d b e := by
  choose E ok using localProofs
  let e : Readers X R U T S := fun j => lift X d j (a j) (E j)
  obtain ⟨marginal,fail⟩ := knowledge X c d b e
  refine ⟨E,marginal,fail.trans (add_le_add (Finset.sum_le_sum ?_) le_rfl)⟩
  intro j _
  exact (lift_error X c d b j (a j) (E j) (exactSetup j)).trans_le (ok j)

end Socket.Credential.Disclosure.Abstract.Tape
