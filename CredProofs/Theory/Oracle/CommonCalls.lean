import CredProofs.Theory.Oracle.Latent

/-! §V.D. Direct signatures, reads and display requests under the same adaptive continuation. -/
namespace CredProofs.Theory.Oracle.CommonCalls
open OracleComp ENNReal Model Primitives

open Model.Service
variable {A W X : Type} {o : Primitives.Oracle A W}
    (s : Service o) (b : Limits) (sim : s.Simulation)
open Lemmas.Probability.Distance LiveCells
noncomputable section

open Latent
variable {Z : Type} (d : Factory s) (δ : Cost) (F G : Kernel s Z)
    (ih : Latent.next s b d δ F G) (j : s.Journal) (log : List s.Request) (k : Nat)
    (ok : clean s j) (run : j.stopped = false)

theorem fixed {r v : Cells s} (hv : possible (fill s d r) v) (i : Fin s.slots)
    {cell : s.Slot} (hc : r i = cell) (he : unitLaw s d cell = pure cell) :
    v i = cell := by
  have x := Lemmas.Probability.Independent.possible_coord_of_possible_independent
    (Y := fun _ => s.Slot) (fun i => unitLaw s d (r i)) hv i
  rw [hc,he] at x
  exact eq_of_mem_support_pure _ x

include ok in
theorem live {v : Cells s} (hv : possible (fill s d j.cells) v) (i : Fin s.slots)
    {q : s.Request} {x : s.Secret} {a : Option s.Credential}
    (hc : j.cells i = .live q x a) : ∃ w, v i = .live q x (some w) := by
  have h := ok i
  rw [hc,Slot.live,Journal.delayed] at h
  have x' := Lemmas.Probability.Independent.possible_coord_of_possible_independent
    (Y := fun _ => s.Slot) (fun i => unitLaw s d (j.cells i)) hv i
  rw [hc,Slot.live,unitLaw,dite_eq_left h.1,support_map] at x'
  obtain ⟨w,_,e⟩ := x'
  exact ⟨w,e.symm⟩

include ih ok run

theorem direct (q : s.Request) : call s b sim d δ F G j log k (.direct q) := by
  unfold call
  by_cases cap : j.direct ≥ b.direct
  · simp only [mixed,stamp,step,cap,↓reduceIte,pure_bind]
    exact ih .unavailable j ok run log k
  let paid := {j with direct := j.direct + 1}
  by_cases admitQ : s.admitted q = true
  · simp only [mixed,stamp,step,cap,↓reduceIte,admitQ,Bool.not_true,Bool.false_eq_true,
      sign,bind_assoc,pure_bind]
    refine averaged (fill s d j.cells) (s.issue q) _ _ _ ?_
    intro a _
    exact ih (.signed a)
      {paid with
        calls := j.calls+1, successes := if a.isSome then j.successes ++ [q] else j.successes
        entitled := if a.isSome then j.entitled ++ [q] else j.entitled}
      ok run (if a.isSome then log ++ [q] else log) (k+1)
  · have ha : s.admitted q = false := Bool.eq_false_iff.mpr admitQ
    simp only [mixed,stamp,step,cap,↓reduceIte,ha,Bool.not_false,pure_bind]
    exact ih (.signed none) paid ok run log k

theorem read (a : A) : call s b sim d δ F G j log k (.read a) := by
  unfold call
  by_cases cap : j.reads ≥ b.reads
  · simp only [mixed,stamp,step,cap,↓reduceIte,pure_bind]
    exact ih .unavailable j ok run log k
  · simp only [mixed,stamp,step,cap,↓reduceIte,pure_bind,bind_assoc]
    refine averaged (fill s d j.cells) (o.step j.table a) _ _ _ ?_
    rintro ⟨w,t⟩ _
    exact ih (.answer w) {j with reads := j.reads+1, table := t} ok run log k

theorem notice (i : Fin s.slots) (u : s.Nonce) :
    call s b sim d δ F G j log k (.display i u) := by
  unfold call
  let saved := {j with trail := j.trail ++ [u]}
  let paid := {saved with displays := j.displays + 1}
  by_cases cap : j.displays ≥ b.displays
  · simp only [mixed,stamp,step,cap,↓reduceIte,pure_bind]
    exact ih .unavailable saved ok run log k
  rcases hc : j.cells i with f|⟨q,x,a⟩|⟨x,a⟩
  · refine (distance_congr ?_ ?_).trans_le (ih .unavailable paid ok run log k)
    · apply EvalDistEq.bind_congr_of_support
      intro v hv
      have eq := fixed s d hv i hc (by cases f <;> rfl)
      simp [mixed,stamp,step,cap,eq,paid,saved]
    · simp [step,cap,hc,paid,saved,sameLaw]
  · let applied := fun (z : s.Notice × Table A W) =>
      {paid with
        table := z.2,visits := j.visits ++ [(q,u,j.table)],shown := j.shown ++ [z.1]}
    let left := fun v => sim.notice q u j.table >>= fun z =>
      F (.shown z.1,stamp s (applied z) log k v)
    let right := fun z => G (.shown z.1,applied z)
    refine (distance_congr (p' := fill s d j.cells >>= left)
      (q' := sim.notice q u j.table >>= right) ?_ ?_).trans_le ?_
    · apply EvalDistEq.bind_congr_of_support
      intro v hv
      obtain ⟨w,he⟩ := live s d j ok hv i hc
      simp [mixed,stamp,step,cap,he,paid,saved,left,applied]
    · simp [step,cap,hc,right,paid,saved,applied,sameLaw]
    · refine averaged (fill s d j.cells) (sim.notice q u j.table) _ _ _ ?_
      intro z _
      exact ih (.shown z.1) (applied z) ok run log k
  · refine (distance_congr ?_ ?_).trans_le (ih .unavailable paid ok run log k)
    · apply EvalDistEq.bind_congr_of_support
      intro v hv
      have eq := fixed s d hv i hc rfl
      simp [mixed,stamp,step,cap,eq,paid,saved]
    · simp [step,cap,hc,paid,saved,sameLaw]

end

end CredProofs.Theory.Oracle.CommonCalls
