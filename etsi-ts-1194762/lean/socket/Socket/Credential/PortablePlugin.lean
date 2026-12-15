-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.ModularAssembly

/-! # A predicate module independent of credential authentication

No issuer key or credential is passed to the plugin's algorithms.
A public context may include a key-dependent prefix. If authentication
changes it, coverage must include the newly constructed context. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G PK A Context I PK' A' : Type} {L N P : ℕ}
    (q : I → Request F PK A Context L N P) (c : Commitment F R U G)
    (allowed : I → Context → Prop)

/-- Only the ordered view, the public statement, and that predicate's
auxiliary witness are needed. Shared commitments can occur at different
local positions in different modules. -/
abbrev SecretAt (x : I) (p : Fin P) :=
  (Fin ((q x).width p) → F × R) × (q x).Aux p

def validAt (p : Fin P) (u : U) (x : I) (v : Fin N → G) (t : SecretAt (R := R) q x p) :=
  (∀ j, v ((q x).select p j) = c.apply u (t.1 j).1 (t.1 j).2) ∧
  (q x).predicate p (List.ofFn fun j => (t.1 j).1) t.2

structure Plugin (p : Fin P) {S X Y W : Type} (a : Method U S X Y W) where
  input : (x : I) → Context → (Fin N → G) → (Fin ((q x).width p) → G) → X
  write : ∀ x, SecretAt (R := R) q x p → W
  read : ∀ x, W → SecretAt (R := R) q x p
  honest : ∀ u x ctx, allowed x ctx → ∀ v t, validAt q c p u x v t →
    a.relation u (input x ctx v (v ∘ (q x).select p)) (write x t)
  extract : ∀ u x ctx, allowed x ctx → ∀ v w,
    a.relation u (input x ctx v (v ∘ (q x).select p)) w →
      validAt q c p u x v (read x w)

def change (verify : I → PK' → (Fin L → F) → A' → Prop) (ctx : I → Context) :=
  fun x => replace (q x) (verify x) (ctx x)

namespace Plugin
variable {q c allowed} {p : Fin P} {S X Y W : Type} {a : Method U S X Y W}
    (b : Plugin q c allowed p a)

def port (ok : ∀ x, allowed x (q x).context) : Port q c p.succ a where
  input x _ v := b.input x (q x).context v (v ∘ (q x).select p)
  write := b.write
  read := b.read
  honest u x _ v t h := b.honest u x _ (ok x) v t h
  extract u x _ v w h := b.extract u x _ (ok x) v w h

/-- All algorithms and all local proof obligations are reused. The new
key and credential types may be unrelated to the original ones. -/
def reuse (verify : I → PK' → (Fin L → F) → A' → Prop) (ctx : I → Context) :
    Plugin (change q verify ctx) c allowed p a where
  input := b.input
  write := b.write
  read := b.read
  honest := b.honest
  extract := b.extract

theorem same_input (verify : I → PK' → (Fin L → F) → A' → Prop) (ctx : I → Context)
    (ok : ∀ x, allowed x (q x).context) (new : ∀ x, allowed x (ctx x))
    (x : I) (pk : PK) (pk' : PK') (v : Fin N → G) (h : ctx x = (q x).context) :
    ((b.reuse verify ctx).port new).input x pk' v = (b.port ok).input x pk v := by
  change b.input x (ctx x) _ _ = _
  rw [h]
  rfl

end Plugin


variable {S X Y W : Fin P → Type} {S₀ X₀ Y₀ W₀ : Type}
    (a : Method U S₀ X₀ Y₀ W₀)
    (b : ∀ i, Method U (S i) (X i) (Y i) (W i))
    (cp : Port q c 0 a) (pp : ∀ j, Plugin q c allowed j (b j))
    (ok : ∀ x, allowed x (q x).context)

def methods : ∀ i, Method U (Slots S₀ S i) (Slots X₀ X i) (Slots Y₀ Y i) (Slots W₀ W i) :=
  Fin.cases (motive := fun i =>
    Method U (Slots S₀ S i) (Slots X₀ X i) (Slots Y₀ Y i) (Slots W₀ W i)) a b

def ports : ∀ i, Port q c i (methods a b i) :=
  Fin.cases (motive := fun i => Port q c i (methods a b i)) cp
    (fun p => (pp p).port ok)

def assembled := build q c (methods a b) (ports q c allowed a b cp pp ok)

def within := installed q c (methods a b) (ports q c allowed a b cp pp ok)

theorem plugin_check (u : U) (x : I) (pk : PK) (i : Fin P)
    (s : S i) (v : Fin N → G) (y : Y i) :
    checks (q x) ((assembled q c allowed a b cp pp ok).system x)
      u pk i.succ s v y ↔
    (b i).check u s ((pp i).input x (q x).context v (v ∘ (q x).select i)) y := Iff.rfl

theorem plugin_honest (u : U) (x : I) (pk : PK) (i : Fin P)
    (v : Fin N → G) (t : SecretAt (R := R) q x i) :
    localReal (q x) ((assembled q c allowed a b cp pp ok).system x)
      u pk i.succ v t.1 t.2 =ᵈ
    (b i).proof.honest u ((pp i).input x (q x).context v (v ∘ (q x).select i))
      ((pp i).write x t) := by
  change packet (id <$> (b i).setup) _ =ᵈ packet (b i).setup _
  rw [id_map]
  exact .rfl

theorem plugin_sim (u : U) (x : I) (pk : PK) (i : Fin P) (v : Fin N → G) :
    localSim (q x) (simulation _ c (within q c allowed a b cp pp ok) x)
      u pk i.succ v =
    (b i).proof.fake u ((pp i).input x (q x).context v (v ∘ (q x).select i)) := rfl

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular
