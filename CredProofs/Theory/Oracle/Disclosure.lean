import CredProofs.Theory.Oracle.CommonCalls

/-! §V.D. Reveal exactly once, with the original signing response and refusal branch on the simulated side. -/
namespace CredProofs.Theory.Oracle.Disclosure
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
open CommonCalls

def revealed (i : Fin s.slots) (q : s.Request) (x : s.Secret) (a : s.Credential) :=
  { j with
    successes := j.successes ++ [q], calls := j.calls+1
    cells := Function.update j.cells i (.disclosed x a)
    corrupt := j.corrupt+1, entitled := j.entitled ++ [q] }

def expose (i : Fin s.slots) (q : s.Request) (x : s.Secret) : Option s.Credential → Law Z
  | none => G (.unavailable,{j with stopped := true,calls := j.calls+1})
  | some a => G (.released x a,revealed s j i q x a)

def pending (i : Fin s.slots) (q : s.Request) (x : s.Secret) (a : s.Credential) : Law Z :=
  fill s d j.cells >>= fun v =>
    F (.released x a,stamp s (revealed s j i q x a) log k
      (Function.update v i (.disclosed x a)))

theorem commute (i : Fin s.slots) (q : s.Request) (x : s.Secret)
    (ready : j.cells i = .live q x none) (hq : s.admitted q = true)
    (room : j.corrupt < b.corrupt) :
    (fill s d j.cells >>= fun v => mixed s b sim (stamp s j log k v) (.corrupt i) >>= F) =ᵈ
      (d q hq >>= pending s d F j log k i q x) := by
  refine (at_slot s d j.cells i ready _).trans ?_
  simp only [Slot.live,unitLaw,hq,↓reduceDIte]
  erw [bind_map_left]
  refine EvalDistEq.bind_right _ fun a => ?_
  unfold pending
  refine EvalDistEq.bind_right _ fun v => ?_
  have h := Nat.not_le.mpr room
  simp only [mixed,step,release,stamp]
  erw [Function.update_self]
  simp [h,revealed]
  erw [Function.update_idem]

theorem request (i : Fin s.slots) (q : s.Request) (x : s.Secret)
    (ready : j.cells i = .live q x none) (room : j.corrupt < b.corrupt) :
    (s.step b (some sim) j (.corrupt i) >>= G) =ᵈ (s.issue q >>= expose s G j i q x) := by
  have h := Nat.not_le.mpr room
  simp only [step,release,ready,Slot.live,h,↓reduceIte,sign,bind_assoc,pure_bind]
  apply EvalDistEq.bind_right
  rintro (_|_) <;> simp [expose,revealed]

include ih ok run

theorem reveal (law : splitLaw s sim d δ) (i : Fin s.slots) (q : s.Request) (x : s.Secret)
    (ready : j.cells i = .live q x none) (hq : s.admitted q = true)
    (room : j.corrupt < b.corrupt) : call s b sim d δ F G j log k (.corrupt i) := by
  unfold call
  rw [distance_congr (commute s b sim d F j log k i q x ready hq room)
    (request s b sim G j i q x ready room)]
  let target := expose s G j i q x
  let nextCost := ((b.corrupt - (j.corrupt+1) : Nat) : Cost) * δ
  have budget : price s b δ j = nextCost + δ := by
    unfold price nextCost
    rw [show b.corrupt - j.corrupt = b.corrupt - (j.corrupt+1) + 1 by omega,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  rw [budget]
  refine (triangle _ ((some <$> d q hq) >>= target) _).trans (add_le_add ?_ ?_)
  · rw [bind_map_left]
    refine distance_bind_le_on_support _ _ _ ?_
    intro a _
    let t := revealed s j i q x a
    let f := fun v => F (.released x a,stamp s t log k v)
    have he := Latent.replace s d j.cells i (.disclosed x a) f
    simp only [Slot.disclosed,unitLaw] at he
    exact (distance_congr he.symm EvalDistEq.rfl).trans_le
      (ih (.released x a) t (Latent.put s ok i (v := .disclosed x a) trivial) run log k)
  · exact (distance_bind_le_of_common_kernel _ _ target).trans (law q hq).2

theorem corrupt (law : splitLaw s sim d δ) (i : Fin s.slots) :
    call s b sim d δ F G j log k (.corrupt i) := by
  rcases hc : j.cells i with f|⟨q,x,a⟩|⟨x,a⟩
  · refine (distance_congr ?_ ?_).trans_le (ih .unavailable j ok run log k)
    · apply EvalDistEq.bind_congr_of_support
      intro v hv
      have he := fixed s d hv i hc (by cases f <;> rfl)
      simp [mixed,step,release,stamp,he]
    · simp [sameLaw,step,release,hc]
  · have h := ok i
    rw [hc,Journal.delayed] at h
    obtain ⟨hq,rfl⟩ := h
    by_cases cap : j.corrupt ≥ b.corrupt
    · refine (distance_congr ?_ ?_).trans_le (ih .unavailable j ok run log k)
      · apply EvalDistEq.bind_congr_of_support
        intro v hv
        obtain ⟨_,he⟩ := live s d j ok hv i (a := none) hc
        simp [mixed,step,release,stamp,he,Slot.live,cap]
      · simp [sameLaw,step,release,hc,cap]
    · exact reveal s b sim d δ F G ih j log k ok run law i q x hc hq (Nat.lt_of_not_ge cap)
  · refine (distance_congr ?_ ?_).trans_le (ih (.released x a) j ok run log k)
    · apply EvalDistEq.bind_congr_of_support
      intro v hv
      have he := fixed s d hv i hc rfl
      simp [mixed,step,release,stamp,he]
    · simp [sameLaw,step,release,hc]

end

end CredProofs.Theory.Oracle.Disclosure
