import CredProofs.Theory.Oracle.Waiting
import CredProofs.Theory.Oracle.Disclosure

/-! §V.D. Delayed signing with possible failures, repeated corruption and public state preserved. -/
namespace CredProofs.Theory.Oracle.Multiuser
open OracleComp ENNReal Model Primitives

open Model.Service
variable {A W X : Type} {o : Primitives.Oracle A W}
    (s : Service o) (b : Limits) (sim : s.Simulation)
open Lemmas.Probability.Distance LiveCells
noncomputable section
open Latent Visits
variable (d : Factory s) (δ : Cost) (law : splitLaw s sim d δ)

include law

theorem act {Z : Type} (F G : Kernel s Z) (ih : Latent.next s b d δ F G)
    (j : s.Journal) (log : List s.Request) (k : Nat)
    (ok : clean s j) (run : j.stopped = false)
    (a : s.Action) : call s b sim d δ F G j log k a := by
  rcases a with q|⟨i,m⟩|⟨i,n⟩|a|i
  · exact CommonCalls.direct s b sim d δ F G ih j log k ok run q
  · exact Waiting.reserve s b sim d δ F G ih j log k ok run law i m
  · exact CommonCalls.notice s b sim d δ F G ih j log k ok run i n
  · exact CommonCalls.read s b sim d δ F G ih j log k ok run a
  · exact Disclosure.corrupt s b sim d δ F G ih j log k ok run law i

theorem postpone (n : Nat) (p : s.Strategy X n) (j : s.Journal)
    (ok : clean s j) (run : j.stopped = false) (log : List s.Request) (k : Nat) :
    distance
      (do let v ← fill s d j.cells
          s.observe <$> hybrid s b sim n (stamp s j log k v) p)
      (s.observe <$> s.execute b (some sim) n j p) ≤ price s b δ j := by
  induction n generalizing j log k with
  | zero =>
    change Law X at p
    simp only [hybrid,execute,Functor.map_map,observe,stamp]
    rw [distance_congr (EvalDistEq.bind_const _ _) EvalDistEq.rfl,distance_self]
    exact zero_le
  | succ n ih =>
    rw [execute]
    simp only [hybrid,map_bind]
    refine averaged (fill s d j.cells) p _ _ _ ?_
    rintro (x|⟨a,cont⟩) _
    · simp only [map_pure,observe,stamp]
      rw [distance_congr (EvalDistEq.bind_const _ _) EvalDistEq.rfl,distance_self]
      exact zero_le
    · simp only [map_bind]
      refine act s b sim d δ law _ _ ?_ j log k ok run a
      intro r t ht h log' k'
      simp only [stamp,h,Bool.false_eq_true,↓reduceIte]
      simpa only [stamp,h] using ih (cont r) t ht h log' k'

theorem initial (n : Nat) (p : s.Strategy X n) :
    distance (s.observe <$> hybrid s b sim n s.start p) (s.phase b (some sim) p) ≤
      (b.corrupt : Cost) * δ := by
  have move := postpone s b sim d δ law n p s.start (fun _ => trivial) rfl [] 0
  have first : (do let v ← fill s d s.start.cells
                   s.observe <$> hybrid s b sim n (stamp s s.start [] 0 v) p) =ᵈ
      (s.observe <$> hybrid s b sim n s.start p) := by
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_const (fill s d s.start.cells) _)
    apply EvalDistEq.bind_congr_of_support
    intro v hv
    have e : v = s.start.cells := by
      funext i
      exact CommonCalls.fixed s d hv i (cell := .unused) rfl rfl
    subst v
    exact EvalDistEq.rfl
  rw [distance_congr first EvalDistEq.rfl] at move
  simpa only [price,phase,start,Nat.sub_zero] using move

omit law in
theorem multiuser : Paper.Th.multiuser := by
  intro A W X o s b sim δ ε n p splitBound priceDisplay
  unfold splitting at splitBound
  choose d hd using splitBound
  refine ⟨?_,Journal.limits s b sim n p,Visits.cover s b sim p ε priceDisplay⟩
  refine (triangle _ (s.observe <$> hybrid s b sim n s.start p) _).trans
    (add_le_add ?_ (initial s b sim d δ hd n p))
  exact (distance_map s.observe _ _).trans (Visits.total s b sim p ε priceDisplay)

end

end CredProofs.Theory.Oracle.Multiuser
