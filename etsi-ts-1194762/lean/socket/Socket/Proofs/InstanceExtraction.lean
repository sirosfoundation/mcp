-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Extraction
import Socket.Proofs.InstanceBasic
import StarSharp.Instance.Annex

/-!
# P1.9 The instance BBS plus date range: extraction

* `annexExtractorEq`: with slot 1 and the identity view, the socket extractor is Theorem A's
  extractor: a child is only ever drawn from the pool `Chal \ {c j}`, where compatibility holds
  (`collectChildren_congr`).
* `annexSocketExtraction`: (X′) at `d = m`, `ℓ = 1`.
* `annexSocketExtractionSharp`: under `RangeStmtEntryInj`, `d = 1` (star-sharp's `annexHashMult`)
  and `ℓ = 1`.
-/

open OracleComp OracleSpec Rewinding ENNReal

namespace Socket

open Star

/-- `collectChildren` depends on the child only on the pool. -/
theorem collectChildren_congr {C W : Type} {M : Type → Type} [Monad M]
    (sample : (n : ℕ) → M (Fin (n + 1))) (f g : C → M (Option W)) :
    ∀ (n r : ℕ) (pool : List C), pool.length = n → (∀ x ∈ pool, f x = g x) →
      collectChildren sample f r pool = collectChildren sample g r pool := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro r pool hn hfg
    match r, pool with
    | 0, _ => simp
    | _ + 1, [] => simp
    | r + 1, c :: cs =>
      rw [collectChildren, collectChildren]
      refine bind_congr fun i => ?_
      rw [hfg _ (List.getElem_mem _)]
      refine bind_congr fun w => ?_
      have hlen : ((c :: cs).eraseIdx i).length < n := by
        rw [List.length_eraseIdx_of_lt (by simpa using i.isLt)]
        simp only [List.length_cons] at hn ⊢
        omega
      have hsub : ∀ x ∈ (c :: cs).eraseIdx i, f x = g x := fun x hx =>
        hfg x (List.mem_of_mem_eraseIdx hx)
      cases w with
      | none => exact ih _ hlen _ _ rfl hsub
      | some w =>
        dsimp only
        rw [ih _ hlen _ _ rfl hsub]

variable {k : ℕ} {StmtB ProofB CommitB StmtR ProofR CommitR Chal Out : Type}
variable [DecidableEq StmtB] [DecidableEq CommitB] [DecidableEq StmtR] [DecidableEq CommitR]
  [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

omit [Fintype Chal] [Inhabited Chal] [SampleableType Chal] in
/-- A compatible pool round whose compatibility holds off the centre's value is Theorem A's. -/
theorem cpoolRound_eq_of_ne {P m' : ℕ} {α : Type} (idx : Fin m' → α → Option (Fin P))
    (ver : Fin m' → α → Chal → Bool) (compat : Fin m' → Chal → Chal → Bool) [Fintype Chal]
    (i : Fin m') (c : Fin P → Chal) (j : Fin P)
    (h : ∀ x, x ≠ c j → compat i (c j) x = true) :
    cpoolRound idx ver compat i c j = poolRound idx ver i c j := by
  unfold cpoolRound poolRound
  congr 1
  refine collectChildren_congr _ _ _ _ _ _ rfl fun x hx => ?_
  unfold cchild child
  refine bind_congr fun a => ?_
  simp only [h x (mem_pool.mp hx), and_true]

/-- **`annexExtractorEqStatement`**. -/
theorem annexExtractorEq (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) :
    annexExtractorEqStatement A := by
  intro P q
  have hround : ∀ (c : Fin (q + (k + 1)) → Chal) (b : RunOut (k + 1) q Out),
      croundAt (fun i r => r.idx i)
        (fun i r x => ((annexSetting A).fs i).accepts ((annexSetting A).stmt i r.out)
          ((annexSetting A).proof i r.out) x)
        (fun i => (annexSlots (Chal := Chal) i).compat) c b =
      roundAt (fun i r => r.idx i)
        (fun i r x => ((annexSetting A).fs i).accepts ((annexSetting A).stmt i r.out)
          ((annexSetting A).proof i r.out) x) c b := by
    intro c b
    funext i
    unfold croundAt roundAt
    congr 1
    funext j
    exact cpoolRound_eq_of_ne _ _ _ i c j fun x hx => by
      simp [annexSlots, slot1, Ne.symm hx]
  have halg : compatAlg (annexSetting A) (fun i => (annexSlots i).compat) q =
      starAlg (annexSetting A) q := by
    unfold compatAlg starAlg compatCore starCore
    simp only [hround]
  unfold socketExtractor starExtractor
  rw [halg]

/-- **`annexSocketExtractionStatement`**: (X′) at `d = m`, `ℓ = 1`. -/
theorem annexSocketExtraction
    (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) :
    annexSocketExtractionStatement A :=
  socketExtractionCard (annexSetting A) annexSlots 1

/-- **`annexSocketExtractionSharpStatement`**: `d = 1`, `ℓ = 1`. -/
theorem annexSocketExtractionSharp
    (A : AnnexData k StmtB ProofB CommitB StmtR ProofR CommitR Chal Out) :
    annexSocketExtractionSharpStatement A := by
  intro hinj P q hP
  have h := socketExtraction (annexSetting A) annexSlots 1 1 (annexHashMult A hinj)
    (fun i => ⟨annexSlotBound i, le_rfl⟩) P q (by convert hP using 3; rename_i x; cases x <;> rfl)
  have e : (annexSetting A).ok = A.ok := rfl
  simpa only [Nat.cast_one, one_mul, mul_one, Nat.cast_add, e] using h

end Socket
