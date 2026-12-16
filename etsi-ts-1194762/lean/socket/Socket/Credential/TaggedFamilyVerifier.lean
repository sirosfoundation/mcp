-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TaggedFamilySchedule

/-! # Local checks imply acceptance on the exact returned table

Each role checks its response to the actual query word. A released packet
must pass the outer gate and project those local statements and proofs.
Neither freshness nor tag separation is required to verify a release.
-/

namespace Socket.Credential.TaggedFamily
open OracleComp OracleSpec ENNReal Star Tagged

variable {n : ℕ} {H R O : Type} {T A Stmt Proof First : Fin n → Type}
    [DecidableEq H] [SampleableType R] [DecidableEq R]
    (S : StarSetting n Stmt Proof First H R O)
    (extract : ∀ i, A i → Option (Stmt i × Proof i))
    (pack : (∀ i, A i) → Option O) (roles : ∀ i, Role (T i) (A i) H R)

/-- An individual law only involves the one tape and response. -/
def LocalChecks : Prop :=
  ∀ i t, t ∈ support (roles i).tape → ∀ h, (roles i).ask t = some h →
    ∀ r s π, extract i ((roles i).answer t r) = some (s,π) →
      (S.fs i).accepts s π r = true ∧ S.hashIn i s ((S.fs i).firstMsg s π) = h

def Faithful : Prop :=
  ∀ v o, pack v = some o → S.ok o = true ∧
    ∀ i, extract i (v i) = some (S.stmt i o,S.proof i o)

def replay (z : Result H R O) : ProbComp (Result H R Bool) :=
  match z.1 with
  | none => pure (none,z.2)
  | some o => do
    let x ← reads z.2 (fun i => S.hashOf i o)
    pure (some (S.accepts o x.1),x.2)

def recorded (W : ProbComp (Result H R O)) : ProbComp (Result H R O × Result H R Bool) := do
  let z ← W
  let decision ← replay S z
  pure (z,decision)

variable (σ : Cache H R)

omit [DecidableEq H] [SampleableType R] [DecidableEq R] in
def Footprint (z : Result H R O) : Prop :=
  (∀ h r, σ h = some r → z.2 h = some r) ∧
  (z = (none,σ) ∨ ∃ (a : Fin n → H) (row : Fin n → R),
    (∀ i, z.2 (a i) = some (row i)) ∧ ∀ h, (∀ i, h ≠ a i) → z.2 h = σ h)

theorem replayed (check : LocalChecks S extract roles) (wiring : Faithful S extract pack)
    {z} (hz : z ∈ support (play σ pack roles)) :
    Footprint (n := n) σ z ∧ replay S z = pure (z.1.map (fun _ => true),z.2) := by
  rw [play,mem_support_bind_iff] at hz
  obtain ⟨t,ht,hz⟩ := hz
  cases h : keys roles t with
  | none =>
    simp only [attempt,h,support_pure,Set.mem_singleton_iff] at hz
    subst z
    exact ⟨⟨fun _ _ h => h,.inl rfl⟩,rfl⟩
  | some a =>
    obtain ⟨w,packed,store,prior,untouched,again⟩ := attempt_support σ pack roles t h hz
    refine ⟨⟨prior,.inr ⟨a,w,store,untouched⟩⟩,?_⟩
    cases release : z.1 with
    | none => simp only [replay,release,Option.map_none]
    | some o =>
      obtain ⟨gate,projects⟩ := wiring _ o (packed.symm.trans release)
      have each (i : Fin n) :=
        check i _ (Independent.packages_support _ ht i) _ ((gather_all _ _).mp h i)
          (w i) _ _ (projects i)
      have addresses : (fun i => S.hashOf i o) = a := funext fun i => (each i).2
      have accept : S.accepts o w = true := by
        rw [StarSetting.accepts,Bool.and_eq_true]
        exact ⟨gate,List.all_eq_true.mpr (fun i _ => (each i).1)⟩
      simp only [replay,release,addresses,again,pure_bind,accept,Option.map_some]

theorem recorded_law (check : LocalChecks S extract roles) (wiring : Faithful S extract pack) :
    recorded S (play σ pack roles) =
      (fun z => (z,z.1.map (fun _ => true),z.2)) <$> play σ pack roles := by
  rw [recorded,map_eq_bind_pure_comp]
  refine bind_congr_of_forall_mem_support _ fun z hz => ?_
  rw [(replayed S extract pack roles σ check wiring hz).2,pure_bind]
  rfl

theorem failure_eq (check : LocalChecks S extract roles) (wiring : Faithful S extract pack) :
    Pr{let z ← recorded S (play σ pack roles)}[z.2.1 ≠ some true] =
      Pr{let z ← play σ pack roles}[z.1 = none] := by
  rw [recorded_law S extract pack roles σ check wiring,prEvent_map]
  apply prEvent_congr
  intro z
  cases z.1 <;> simp

end Socket.Credential.TaggedFamily
