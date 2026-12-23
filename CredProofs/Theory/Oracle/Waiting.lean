import CredProofs.Theory.Oracle.CommonCalls

/-! §V.D. Registration samples a readiness bit. In the intermediate experiment only ready holders have a private pending draw. -/
namespace CredProofs.Theory.Oracle.Waiting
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
include ih ok run

theorem rejected (i : Fin s.slots) (q : s.Request) :
    distance
      (fill s d j.cells >>= fun v =>
        F (.enrolled q false,stamp s j log k (Function.update v i .failed)))
      (G (.enrolled q false,{j with cells := Function.update j.cells i .failed})) ≤
        price s b δ j := by
  let t := {j with cells := Function.update j.cells i .failed}
  let f := fun v => F (.enrolled q false,stamp s t log k v)
  have he := Latent.replace s d j.cells i .failed f
  simp only [Slot.failed,unitLaw] at he
  exact (distance_congr he.symm EvalDistEq.rfl).trans_le
    (ih (.enrolled q false) t (Latent.put s ok i (v := .failed) trivial) run log k)

theorem accepted (i : Fin s.slots) (q : s.Request) (x : s.Secret) (hq : s.admitted q = true) :
    distance
      (do let a ← d q hq
          let v ← fill s d j.cells
          F (.enrolled q true,stamp s j (log ++ [q]) (k+1)
              (Function.update v i (.live q x (some a)))))
      (G (.enrolled q true,{j with cells := Function.update j.cells i (.live q x none)})) ≤
        price s b δ j := by
  let t := {j with cells := Function.update j.cells i (.live q x none)}
  let f := fun v => F (.enrolled q true,stamp s t (log ++ [q]) (k+1) v)
  have he := Latent.replace s d j.cells i (.live q x none) f
  simp only [Slot.live,unitLaw,hq,↓reduceDIte] at he
  erw [bind_map_left] at he
  exact (distance_congr he.symm EvalDistEq.rfl).trans_le
    (ih (.enrolled q true) t (Latent.put s ok i (v := .live q x none) ⟨hq,rfl⟩) run
      (log ++ [q]) (k+1))

def enrollLeft (i : Fin s.slots) (v : Cells s) (qx : s.Request × s.Secret) : Law Z :=
  if !s.admitted qx.1 then
    F (.enrolled qx.1 false,stamp s j log k (Function.update v i .failed))
  else do
    let a ← s.issue qx.1
    let cell : s.Slot := match a with
      | none => .failed
      | some w => .live qx.1 qx.2 (some w)
    F (.enrolled qx.1 a.isSome,stamp s j (if a.isSome then log ++ [qx.1] else log) (k+1)
      (Function.update v i cell))

def enrollRight (i : Fin s.slots) (qx : s.Request × s.Secret) : Law Z :=
  let no := G (.enrolled qx.1 false,{j with cells := Function.update j.cells i .failed})
  if !s.admitted qx.1 then no
  else do
    if ← sim.ready qx.1 then
      G (.enrolled qx.1 true,{j with cells := Function.update j.cells i (.live qx.1 qx.2 none)})
    else no

theorem single (law : splitLaw s sim d δ) (i : Fin s.slots) (q : s.Request) (x : s.Secret) :
    distance
      (fill s d j.cells >>= fun v => enrollLeft s F j log k i v (q,x))
      (enrollRight s sim G j i (q,x)) ≤ price s b δ j := by
  cases hq : s.admitted q with
  | false =>
    simp only [enrollLeft,enrollRight,hq,Bool.not_false,↓reduceIte]
    exact rejected s b d δ F G ih j log k ok run i q
  | true =>
    simp only [enrollLeft,enrollRight,hq,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    have eq := (law q hq).1
    let f := fun v (a : Option s.Credential) =>
      let cell : s.Slot := match a with
        | none => .failed
        | some w => .live q x (some w)
      F (.enrolled q a.isSome,stamp s j (if a.isSome then log ++ [q] else log) (k+1)
        (Function.update v i cell))
    have mix := (EvalDistEq.bind_bind_swap (fill s d j.cells) (s.issue q) f).trans
      ((show _ =ᵈ _ from eq).bind_left _)
    rw [distance_congr mix EvalDistEq.rfl,bind_assoc]
    refine distance_bind_le_on_support _ _ _ ?_
    rintro (_|_) _
    · simp only [Bool.false_eq_true,↓reduceIte,pure_bind]
      exact rejected s b d δ F G ih j log (k+1) ok run i q
    · simp only [↓reduceIte,bind_assoc,pure_bind]
      exact accepted s b d δ F G ih j log k ok run i q x hq

theorem fresh (law : splitLaw s sim d δ) (i : Fin s.slots) (m : s.Input)
    (hc : j.cells i = .unused) : call s b sim d δ F G j log k (.reserve i m) := by
  unfold call
  refine (distance_congr (p' := fill s d j.cells >>= fun v =>
      s.enroll m >>= enrollLeft s F j log k i v)
    (q' := s.enroll m >>= enrollRight s sim G j i) ?_ ?_).trans_le ?_
  · apply EvalDistEq.bind_congr_of_support
    intro v hv
    have he := fixed s d hv i hc rfl
    simp only [mixed,step,reserve,stamp,he,Slot.unused,bind_assoc]
    apply EvalDistEq.bind_right
    rintro ⟨q,x⟩
    cases hq : s.admitted q <;>
      simp [hq,sign,stamp,enrollLeft]
    apply EvalDistEq.bind_right
    rintro (_|_) <;> exact EvalDistEq.rfl
  · simp only [sameLaw,step,reserve,hc,Slot.unused,bind_assoc]
    apply EvalDistEq.bind_right
    rintro ⟨q,x⟩
    cases hq : s.admitted q
    · simp [hq,enrollRight]
    · simp only [hq,Bool.not_true,Bool.false_eq_true,↓reduceIte,bind_assoc,enrollRight]
      apply EvalDistEq.bind_right
      intro ok
      cases ok <;> simp
  · refine averaged _ _ _ _ _ ?_
    rintro ⟨q,x⟩ _
    exact single s b sim d δ F G ih j log k ok run law i q x

theorem reserve (law : splitLaw s sim d δ) (i : Fin s.slots) (m : s.Input) :
    call s b sim d δ F G j log k (.reserve i m) := by
  rcases hc : j.cells i with (_|_)|⟨q,x,a⟩|⟨x,a⟩
  · exact fresh s b sim d δ F G ih j log k ok run law i m hc
  · refine (distance_congr ?_ ?_).trans_le (ih .unavailable j ok run log k)
    · apply EvalDistEq.bind_congr_of_support
      intro v hv
      have he := fixed s d hv i hc rfl
      simp [mixed,step,Service.reserve,stamp,he]
    · simp [sameLaw,step,Service.reserve,hc]
  · refine (distance_congr ?_ ?_).trans_le (ih .unavailable j ok run log k)
    · apply EvalDistEq.bind_congr_of_support
      intro v hv
      obtain ⟨_,he⟩ := live s d j ok hv i (a := a) hc
      simp [mixed,step,Service.reserve,stamp,he,Slot.live]
    · simp [sameLaw,step,Service.reserve,hc]
  · refine (distance_congr ?_ ?_).trans_le (ih .unavailable j ok run log k)
    · apply EvalDistEq.bind_congr_of_support
      intro v hv
      have he := fixed s d hv i hc rfl
      simp [mixed,step,Service.reserve,stamp,he]
    · simp [sameLaw,step,Service.reserve,hc]

end

end CredProofs.Theory.Oracle.Waiting
