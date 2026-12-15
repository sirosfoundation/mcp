-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.LocalChallenge

/-! # One local public parameter and a structured prover tape

For an independent challenge, move a separately sampled visible input
into the tape of the projected prover. The part needed by the relation
is carried in its chosen statement. No other setup parameter is given
to the local verifier. The allowed class has to admit this precise
tape representation. A public output of a setup algorithm need not
reveal the uniform bits that generated it. -/

namespace Socket.Credential.Individual.Task

open OracleComp OracleSpec ENNReal

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {U S X Y W Z T : Type}

/-- An ensemble indexed by publicly generated data. -/
def along (f : Task U S X Y W) (u : Z → U) : Task Z S X Y W where
  setup z := f.setup (u z)
  check z := f.check (u z)
  relation z := f.relation (u z)

/-- The single challenge has no externally supplied auxiliary string.
The local statement retains its public commitment parameters. -/
def single (f : Task U S X Y W) (q : ProbComp S) : Task Unit S (U × X) Y W where
  setup _ := q
  check _ s x := f.check x.1 s x.2
  relation _ x := f.relation x.1 x.2

variable (p : ProbComp Z) (u : Z → U) (b : Prover Z S X Y T)

def combined : Prover Unit S (U × X) Y (Z × T) where
  coins := do
    let z ← p
    Prod.mk z <$> b.coins
  choose _ s t :=
    let x := b.choose t.1 s t.2
    ((u t.1,x.1),x.2)

def unpack (e : Extractor Unit S (Z × T) W) : Extractor Z S T W :=
  fun z s t => e () s (z,t)

def packed (e : Extractor Z S T W) : Extractor Unit S (Z × T) W :=
  fun _ s v => e v.1 s v.2

theorem packed_unpack (e : Extractor Unit S (Z × T) W) :
    packed (unpack e) = e := by
  funext x s v
  cases x
  rfl

def admissible (A : Admissible Unit S (U × X) Y W) : Admissible Z S X Y W where
  prover _ b := A.prover _ (combined p u b)
  reader _ b e := A.reader _ (combined p u b) (packed e)

variable (f : Task U S X Y W) (q : ProbComp S)
    (e : Extractor Unit S (Z × T) W)

def restore (v : Unit × S × (Z × T) × Option W) :=
  (v.2.2.1.1,v.2.1,v.2.2.1.2,v.2.2.2)

theorem trials (ind : ∀ z, f.setup (u z) =ᵈ q) :
    (f.along u).trial p b (unpack e) =ᵈ
      restore <$> (f.single q).trial (pure ()) (combined p u b) e := by
  simp only [trial,single,along,combined,pure_bind,map_eq_bind_pure_comp,bind_assoc,
    Function.comp_def,restore,unpack]
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_bind_swap q p (fun s z => do
    let t ← b.coins
    let w ← e () s (z,t)
    pure (z,s,t,w))).symm
  exact EvalDistEq.bind_right _ fun z => (ind z).bind_left _

theorem local_error (ind : ∀ z, f.setup (u z) =ᵈ q) :
    (f.along u).error p b (unpack e) =
      (f.single q).error (pure ()) (combined p u b) e := by
  rw [error,(trials p u b f q e ind).prEvent_eq,prEvent_map]
  rfl

/-- Apply the ordinary challenge theorem to the concrete combined
program. The extractor used in the joint experiment needs exactly
the public coordinates, the local parameter and the prover tape. -/
theorem independent (A : Admissible Unit S (U × X) Y W) (δ : ℝ≥0∞)
    (ind : ∀ z, f.setup (u z) =ᵈ q)
    (h : (f.single q).Knowledge (pure ()) A δ) :
    (f.along u).Knowledge p (admissible p u A) δ := by
  intro T client ok
  obtain ⟨r,reader,bound⟩ := h _ (combined p u client) ok
  refine ⟨unpack r,?_,(local_error p u client f q r ind).trans_le bound⟩
  change A.reader _ (combined p u client) (packed (unpack r))
  rw [packed_unpack]
  exact reader

end Socket.Credential.Individual.Task
