-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.AbstractIssuance
import Socket.Credential.MachineGame

/-! # Public issuance prefix for independent local proof systems

No hash oracle is needed here. Use the existing issuer machine and an
empty challenge-address type. Adaptively chosen requests and private
randomness are available until the prefix returns its public state.
The issuer's private tape is never given to the continuation. -/

namespace Socket.Credential.Disclosure.Abstract.Issuance

open OracleComp OracleSpec ENNReal Star
open Socket.Credential

variable {F PK Raw A B T State Public W : Type} {L : ℕ} {I : Scheme F L}

abbrev Prefix (Raw A B : Type) (L : ℕ) := Phase1Spec Empty (Fin 1) B A Raw L
abbrev Signer (F A B : Type) (L : ℕ) := unifSpec + Socket.Credential.Issuance.Send F A B L

theorem noHashes {V : Type} (a : OracleComp (Prefix Raw A B L) V) :
    IsQueryBoundP a (· matches .inl (.inr _)) 0 := by
  induction a using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind x k ih =>
    rw [isQueryBoundP_query_bind_iff]
    rcases x with (q|x)|m
    · simp
    · exact Empty.elim x
    · simp

variable (p : Policy F PK Raw L) (params : ProbComp Public)
  (pre : PK → Public → OracleComp (Prefix Raw A B L) T)
  (finish : PK → Public → T → ProbComp W)

noncomputable def forward (pk : PK) (z : Public) : OracleComp (Signer F A B L) W := do
  let st ← (simulateQ (Socket.Credential.Issuance.forward p.encode
    (fun m => p.allows pk m = true)) (pre pk z)).run (fun _ => none)
  liftComp (finish pk z st.1) (Signer F A B L)

noncomputable def publicProgram (pk : PK) : OracleComp (Signer F A B L) W := do
  let z ← liftComp params (Signer F A B L)
  forward p pre finish pk z

theorem calls {V : Type} (pk : PK) (a : OracleComp (Prefix Raw A B L) V)
    (n : ℕ) (h : IsQueryBoundP a (fun q => q.isRight = true) n)
    (σ : Cache Empty (Fin 1)) :
    IsQueryBoundP ((simulateQ (Socket.Credential.Issuance.forward p.encode
      (fun m => p.allows pk m = true)) a).run σ) (fun q => q.isRight = true) n := by
  classical
  induction a using OracleComp.inductionOn generalizing n σ with
  | pure _ => simp
  | query_bind t f ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    rw [simulateQ_bind,simulateQ_spec_query,StateT.run_bind]
    rcases t with t | m
    · change IsQueryBoundP ((liftComp ((roImpl t).run σ) (Signer F A B L)) >>= _) _ _
      refine (isQueryBoundP_bind (n := 0) (m := n) (Pair.coin_free _) ?_).mono (Nat.zero_add n).le
      rintro ⟨v,σ'⟩ _
      exact ih v n (by simpa using h.2 v) σ'
    · have hpos : 0 < n := by simpa using h.1
      by_cases admitted : p.allows pk m = true
      · simp only [Socket.Credential.Issuance.forward,ite_eq_left admitted,StateT.run,bind_assoc,pure_bind]
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inr hpos,fun v => ih v (n-1) (by simpa using h.2 v) σ⟩
      · simp only [Socket.Credential.Issuance.forward,ite_eq_right admitted,StateT.run,pure_bind]
        exact (ih none (n-1) (by simpa using h.2 none) σ).mono (Nat.sub_le n 1)

theorem public_calls (s : ℕ)
    (h : ∀ pk z, IsQueryBoundP (pre pk z) (fun q => q.isRight = true) s)
    (pk : PK) :
    IsQueryBoundP (publicProgram p params pre finish pk) (fun q => q.isRight = true) s := by
  unfold publicProgram
  refine (isQueryBoundP_bind (n := 0) (m := s) (Pair.coin_free _) ?_).mono (Nat.zero_add s).le
  intro z _
  exact isQueryBoundP_bind (n := s) (m := 0) (calls p pk _ s (h pk z) _) (fun _ _ => Pair.coin_free _)

variable (J : Machine I A B State) (policy : Policy F I.Public Raw L)
  (phase : I.Public → Public → OracleComp (Prefix Raw A B L) T)
  (output : I.Public → Public → T → ProbComp W)

noncomputable def startAt (z : Public) :
    ProbComp (I.Key × T × List (Record Raw L)) := do
  let k ← J.keyGen
  let t ← J.initial k
  let y ← (simulateQ (J.phase k policy.encode (fun m => policy.allows (I.pk k) m = true))
    (phase (I.pk k) z)).run (fun _ => none,t,[])
  pure (k,y.1,y.2.2.2)

theorem genuine (z : Public) {w} (reach : w ∈ support (startAt J policy phase z)) :
    ∀ m ∈ w.2.2, policy.allows (I.pk w.1) m = true ∧
      ∃ before sig, (J.call w.1 before (policy.code m)).1 = some sig := by
  simp only [startAt,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at reach
  obtain ⟨k,_,t,_,h,hh,rfl⟩ := reach
  have hist := (J.prefixHistory k policy.encode (fun m => policy.allows (I.pk k) m = true) t
    (phase (I.pk k) z) 0 ((isQueryBoundP_congr_pred fun i => by rcases i with (_ | _) | _ <;> rfl).mp
      (noHashes (phase (I.pk k) z))) _ hh).2
  exact Machine.History.signed _ _ _ _ hist

noncomputable def trace :
    ProbComp (I.Key × Public × T × List (Record Raw L)) := do
  let z ← params
  let h ← startAt J policy phase z
  pure (h.1,z,h.2.1,h.2.2)

theorem trace_genuine {w} (reach : w ∈ support (trace params J policy phase)) :
    ∀ m ∈ w.2.2.2, policy.allows (I.pk w.1) m = true ∧
      ∃ before sig, (J.call w.1 before (policy.code m)).1 = some sig := by
  simp only [trace,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at reach
  obtain ⟨z,_,v,h,rfl⟩ := reach
  exact genuine J policy phase z h

/-- For a fixed public setup the entire stateful issuer interaction
is forwarded exactly. The final state itself stays inside the challenger. -/
theorem perSetup (z : Public) :
    Pair.machineTrial J (fun pk => forward policy phase output pk z) =
    (do let s ← startAt J policy phase z
        (fun w => (s.1,w,s.2.2.map policy.code)) <$> output (I.pk s.1) z s.2.1) := by
  simp only [Pair.machineTrial,forward,startAt,bind_assoc,pure_bind]
  refine bind_congr fun k => bind_congr fun t => ?_
  have eq := J.phaseWorld k policy.encode (fun m => policy.allows (I.pk k) m = true)
    (phase (I.pk k) z) (fun _ => none) t []
  simp only [List.map_nil] at eq
  simp only [simulateQ_bind,StateT.run_bind,eq,bind_map_left,map_bind,
    Machine.signImpl_liftComp,Functor.map_map]
  rfl

/-- The public parameters can be sampled inside the issuer client.
The sampled key is independent of this public experiment. -/
theorem public_law :
    Pair.machineTrial J (publicProgram policy params phase output) =ᵈ
      (do let z ← params
          Pair.machineTrial J (fun pk => forward policy phase output pk z)) := by
  simp only [Pair.machineTrial,publicProgram,simulateQ_bind,StateT.run_bind,
    Machine.signImpl_liftComp,bind_map_left,map_bind]
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_bind_swap _ _ _).symm
  exact EvalDistEq.bind_right _ fun k => EvalDistEq.bind_bind_swap _ _ _

/-- Original sampled key, public output and encoded successful list
jointly have the law of the ordinary signing experiment. -/
theorem public_trace :
    Pair.machineTrial J (publicProgram policy params phase output) =ᵈ
    (do let s ← trace params J policy phase
        (fun w => (s.1,w,s.2.2.2.map policy.code)) <$> output (I.pk s.1) s.2.1 s.2.2.1) := by
  simp only [trace,bind_assoc,pure_bind]
  exact (public_law params J policy phase output).trans
    (EvalDistEq.bind_right _ fun z => by rw [perSetup J policy phase output z])

end Socket.Credential.Disclosure.Abstract.Issuance
