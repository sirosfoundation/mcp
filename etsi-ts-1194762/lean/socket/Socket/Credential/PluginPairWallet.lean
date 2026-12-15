-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.PluginCache
import Socket.Credential.PluginPair
import Socket.Credential.AdaptiveSession

/-! # Append one plugin to the old honest wallet

A successful old output retains a private payload W. It can contain
the openings used at overlapping positions. The new prover runs on
the actual cache left by the old one. Aborting at either step returns
none with the then-current cache. Completeness tests the enlarged
verifier on every total oracle consistent with the final table. -/

namespace Socket.Credential.Pair.Extension

open Star OracleComp OracleSpec ENNReal

variable {F G Msg H Chal Out Packet : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
  (X : Pair I G Msg S) (A : Frame.Addition F G Out Packet)
  (D : Extension A H Chal L Msg)

local notation "Y" => D.install X A
local notation "V" => D.setting (S := S) A

open OracleObservation

variable {W : Type}

/-- How to package one new proof. A change to an issuer, digest or
context has to be present in the projected old packet itself. -/
structure Packing where
  target : Out → A.Stmt
  put : Out → D.Body → Packet
  original : ∀ o t, A.original (put o t) = o
  proof : ∀ o t, D.proof (put o t) = t
  statement : ∀ o t, A.statement (put o t) = target o

variable (R : D.Packing A)

abbrev Before (Out W H Chal : Type) := Option (Out × W) × Cache H Chal
abbrev After (Packet H Chal : Type) := Option Packet × Cache H Chal

def expose (z : Before Out W H Chal) : After Out H Chal :=
  (z.1.map Prod.fst,z.2)

def finish (o : Out) (y : After D.Body H Chal) : After Packet H Chal :=
  (y.1.map (R.put o), y.2)

variable [DecidableEq H] [SampleableType Chal]
  (pr : Prover H Chal A.Stmt W D.Body)

def resume : Before Out W H Chal → ProbComp (After Packet H Chal)
  | (none, σ) => pure (none,σ)
  | (some (o,w),σ) =>
    finish A D R o <$> (simulateQ roImpl (pr (R.target o) w)).run σ

def wallet (oldWallet : ProbComp (Before Out W H Chal)) :=
  oldWallet >>= resume A D R pr

theorem preserves (z : Before Out W H Chal) (y : After Packet H Chal)
    (hy : y ∈ support (resume A D R pr z)) : Extends y.2 z.2 := by
  rcases z with ⟨_ | ⟨o,w⟩,σ⟩
  · simp [resume] at hy
    subst y
    exact fun _ _ h => h
  · rw [resume, support_map] at hy
    obtain ⟨⟨t,τ⟩,ht,rfl⟩ := hy
    exact (supported_fixed _ _ _ _ ht).1

variable [DecidableEq Chal] {Nonce : Type} (b : ∀ i, Stmt i → Nonce → Prop)
  (fresh : A.Stmt → Nonce → Prop) (k : I.Key) (n : Nonce)

/-- The successful raw log is irrelevant to the verifier's decision. -/
def passes (z : After Out H Chal) : Prop :=
  ∃ o, z.1 = some o ∧ ∀ f : H → Chal, Agrees f z.2 →
    X.Accepted b (k,[],n,o,fun i => f (S.hashOf i o))

local notation "before" => passes X b k n
local notation "after" => passes (Y) (bindAll A b fresh) k n

variable (rel : A.Stmt → W → Prop)

theorem returned {o : Out} {w : W} {σ τ : Cache H Chal} {t : D.Body} {δ : ℝ≥0∞}
    (valid : rel (R.target o) w)
    (nonce : fresh (R.target o) n)
    (complete : ProverComplete D.fs D.address rel pr δ)
    (ok : (before) (some o,σ))
    (gate : D.gate (R.put o t) = true)
    (run : (some t,τ) ∈ support ((simulateQ roImpl (pr (R.target o) w)).run σ)) :
    (after) (some (R.put o t),τ) := by
  obtain ⟨o',eq,prev⟩ := ok
  cases Option.some.inj eq
  obtain ⟨kept,replay⟩ := supported_fixed _ _ _ _ run
  refine ⟨R.put o t,rfl,fun f hf => ?_⟩
  apply (D.accepts X A b fresh k [] n (R.put o t) _).mpr
  refine ⟨?_,gate,?_,?_⟩
  · have eq : (fun i => f ((V).hashOf i (R.put o t))) ∘ old =
        fun i => f (S.hashOf i o) := by
      funext i
      rw [Function.comp_apply,D.hash_old,R.original]
    rw [eq,R.original]
    exact prev f (fun x y h => hf x y (kept x y h))
  · rw [D.hash_new,R.statement,R.proof]
    exact (complete _ _ valid f).2 t (replay f hf)
  · rw [R.statement]
    exact nonce

variable [Fintype Chal] [Inhabited Chal]

/-- The extra premise is only required at reachable successful old
outputs and checks the new relation, nonce and public gate. -/
theorem completeness (oldWallet : ProbComp (Before Out W H Chal)) {ε δ : ℝ≥0∞}
    (prior : Pr{let z ← oldWallet}[¬ (before) (expose z)] ≤ ε)
    (complete : ProverComplete D.fs D.address rel pr δ)
    (eligible : ∀ o w σ, (some (o,w),σ) ∈ support oldWallet → (before) (some o,σ) →
      rel (R.target o) w ∧ fresh (R.target o) n ∧
        ∀ t τ, (some t,τ) ∈ support ((simulateQ roImpl (pr (R.target o) w)).run σ) →
          D.gate (R.put o t) = true) :
    Pr{let z ← wallet A D R pr oldWallet}[¬ (after) z] ≤ ε + δ := by
  classical
  have one (z) (hz : z ∈ support oldWallet) :
      Pr{let y ← resume A D R pr z}[¬ (after) y] ≤
        Pr{let x ← (pure z : ProbComp _)}[¬ (before) (expose x)] + δ +
        Pr{let _ ← (pure z : ProbComp _)}[False] := by
    by_cases ok : (before) (expose z)
    · simp only [prEvent_pure,ok,not_true_eq_false,ite_false,add_zero,zero_add]
      rcases z with ⟨_ | ⟨o,w⟩,σ⟩
      · obtain ⟨_,bad,_⟩ := ok
        cases bad
      obtain ⟨v,h,gate⟩ := eligible o w σ hz ok
      rw [resume,prEvent_map]
      refine (prEvent_mono_of_support _ _ _ ?_).trans
        (lazy_bound (pr (R.target o) w) σ (· = none) δ (fun f => (complete _ _ v f).1))
      rintro ⟨_ | t,τ⟩ run bad
      · rfl
      · exact False.elim (bad (D.returned X A R pr b fresh k n rel v h complete ok
          (gate t τ run) run))
    · have h : Pr{let y ← resume A D R pr z}[¬ (after) y] ≤ 1 := prEvent_le_one _
      exact h.trans (by simp [ok])
  have total := Socket.prEvent_bind_le_add3 oldWallet (resume A D R pr) pure pure
    (fun y => ¬ (after) y) (fun z => ¬ (before) (expose z)) (fun _ => False) δ one
  exact (show Pr{let z ← wallet A D R pr oldWallet}[¬ (after) z] ≤
    Pr{let z ← oldWallet}[¬ (before) (expose z)] + δ by simpa [wallet] using total).trans
    (add_le_add prior le_rfl)

end Socket.Credential.Pair.Extension
