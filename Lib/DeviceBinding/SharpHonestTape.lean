-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestForward

/-! A bounded issuer can sample all its fresh exponents before receiving
its first request. For each signing request one ticket is consumed,
independently of policy, denominator or numerator checks. The law below
retains every call with its actual exponent, including refused calls. -/

namespace DeviceBinding.SharpDate.Honest.Online
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open OracleComp OracleSpec

variable {Raw St : Type} (p : Parameters) (x : BLSScalar) (policy : Policy Raw)

def tickets : ℕ → ProbComp (List BLSScalar)
  | 0 => pure []
  | n+1 => do
    let e ← $ᵗ BLSScalar
    let rest ← tickets n
    pure (e :: rest)

abbrev State (Raw : Type) := List BLSScalar × Ledger Raw

def takeStep (a : Ask Raw) : State Raw → Option Signature × State Raw
  | ([],calls) => (none,[],calls)
  | (e :: es,calls) => (reply p x policy (a,e),es,calls ++ [(a,e)])

def preloaded : QueryImpl (SignerSpec Raw) (StateT (State Raw) ProbComp) :=
  fun i => match i with
    | .inl n => StateT.lift (liftM (unifSpec.query n))
    | .inr ask => fun s => pure (takeStep p x policy ask s)

theorem one_draw (a : Ask Raw) (e : BLSScalar) (es : List BLSScalar) (calls : Ledger Raw) :
    takeStep p x policy a (e :: es,calls) =
      (reply p x policy (a,e),es,calls ++ [(a,e)]) := rfl

theorem consumed (n : ℕ) {es} (he : es ∈ support (tickets n)) :
    es.length = n := by
  induction n generalizing es with
  | zero =>
    simp only [tickets,support_pure,Set.mem_singleton_iff] at he
    rw [he]
    rfl
  | succ n ih =>
    simp only [tickets,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at he
    obtain ⟨_,_,_,ht,rfl⟩ := he
    exact congrArg Nat.succ (ih ht)

theorem covers (P : OracleComp (SignerSpec Raw) St) (s : ℕ)
    (hs : IsQueryBoundP P (fun t => t.isRight = true) s)
    (es : List BLSScalar) (calls : Ledger Raw) (enough : s ≤ es.length)
    {z} (hz : z ∈ support ((simulateQ (preloaded p x policy) P).run (es,calls))) :
    ∃ tail, z.2.2 = calls ++ tail ∧ tail.length ≤ s ∧ tail.map Prod.snd ++ z.2.1 = es := by
  induction P using OracleComp.inductionOn generalizing s es calls with
  | pure _ =>
    simp only [simulateQ_pure,StateT.run_pure,support_pure,Set.mem_singleton_iff] at hz
    subst z
    exact ⟨[],by simp⟩
  | query_bind t f ih =>
    rw [isQueryBoundP_query_bind_iff] at hs
    rw [simulateQ_bind,simulateQ_spec_query,StateT.run_bind,mem_support_bind_iff] at hz
    obtain ⟨out,ho,hz⟩ := hz
    rcases t with n | a
    · simp only [preloaded,StateT.run_lift,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at ho
      obtain ⟨v,_,rfl⟩ := ho
      exact ih v s (by simpa using hs.2 v) es calls enough hz
    · have hpos : 0 < s := by simpa using hs.1
      cases es with
      | nil => simp at enough; omega
      | cons e es =>
        simp only [preloaded,StateT.run,one_draw,support_pure,Set.mem_singleton_iff] at ho
        subst out
        have len : s - 1 ≤ es.length := by simp only [List.length_cons] at enough; omega
        obtain ⟨tail,eq,bound,rest⟩ := ih (reply p x policy (a,e)) (s-1)
          (by simpa using hs.2 (reply p x policy (a,e))) es (calls ++ [(a,e)]) len hz
        exact ⟨(a,e) :: tail, by simpa only [List.append_assoc,List.singleton_append] using eq,
          by simp; omega,by simp [rest]⟩

theorem tape_law {Out : Type} (P : OracleComp (SignerSpec Raw) St) (s : ℕ)
    (hs : IsQueryBoundP P (fun t => t.isRight = true) s)
    (calls : Ledger Raw) (finish : St → Ledger Raw → ProbComp Out) :
    (do
      let es ← tickets s
      let z ← (simulateQ (preloaded p x policy) P).run (es,calls)
      finish z.1 z.2.2) =ᵈ
    (do
      let z ← (simulateQ (signer p x policy) P).run calls
      finish z.1 z.2) := by
  induction P using OracleComp.inductionOn generalizing s calls with
  | pure _ =>
    simp only [simulateQ_pure,StateT.run_pure,pure_bind]
    exact EvalDistEq.bind_const _ _
  | query_bind t f ih =>
    rw [isQueryBoundP_query_bind_iff] at hs
    simp only [simulateQ_bind,StateT.run_bind,simulateQ_spec_query,bind_assoc]
    rcases t with n | a
    · simp only [signer,preloaded,StateT.run,StateT.lift,bind_assoc,pure_bind]
      refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
      exact EvalDistEq.bind EvalDistEq.rfl fun v =>
        ih v s (by simpa using hs.2 v) calls
    · have pos : 0 < s := by simpa using hs.1
      cases s with
      | zero => omega
      | succ s =>
        simp only [tickets,signer,preloaded,StateT.run,bind_assoc,pure_bind,
          publicStep,one_draw]
        exact EvalDistEq.bind EvalDistEq.rfl fun e =>
          ih _ s (by simpa using hs.2 (reply p x policy (a,e))) _

def bounded {Out : Type} (s : ℕ) (attack : Parameters → OracleComp (SignerSpec Raw) Out) :
    ProbComp (Out × Log Raw) := do
  let es ← tickets s
  (fun z => (z.1,successful p x policy z.2.2)) <$>
    (simulateQ (preloaded p x policy) (attack p)).run (es,[])

theorem bounded_law {Out : Type} (s : ℕ) (attack : Parameters → OracleComp (SignerSpec Raw) Out)
    (hs : IsQueryBoundP (attack p) (fun t => t.isRight = true) s) :
    bounded p x policy s attack =ᵈ challenge p x policy attack := by
  unfold bounded challenge
  simp only [map_eq_bind_pure_comp]
  exact tape_law p x policy (attack p) s hs [] (fun y l => pure (y,successful p x policy l))

theorem bounded_report {Out : Type} [DecidableEq Address] (client : Client Raw St)
    (k : St → Table → ProbComp Out) (s : ℕ)
    (hs : IsQueryBoundP (client p) (fun t => t.isRight = true) s) :
    bounded p x policy s (report client k) =ᵈ (do
      let z ← start p x policy client
      let y ← k z.1 z.2.1
      pure (y,z.2.2)) := by
  rw [← report_law]
  exact bounded_law _ _ _ _ _ (report_calls p client k s hs)

end DeviceBinding.SharpDate.Honest.Online
