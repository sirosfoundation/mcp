-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.VerifierReplay

/-! # A finite presentation with one continuing cache

The public front F can contain the issuer, request, nonce and commitments.
The wallet keeps one preparation W with its original openings. Each occurrence
may have its own reply type and issue multiple adaptive queries. A role sees
the front and earlier replies, with oracle access only by actual calls.
An immediate refusal keeps every write. A pending refusal can be an
ordinary reply to be inspected by the final public release test.
-/

namespace Socket.Credential.Ordered
open OracleComp OracleSpec OracleObservation ENNReal

variable {ι W F H R : Type} {A : ι → Type}

abbrev Packet (F : Type) (A : ι → Type) := F × List (Sigma A)
abbrev Private (W F : Type) (A : ι → Type) (H R : Type) :=
  Option (Packet F A × W) × Cache H R
abbrev Shown (F : Type) (A : ι → Type) (H R : Type) :=
  Option (Packet F A) × Cache H R
abbrev Prover (W F : Type) (A : ι → Type) (H R : Type) :=
  (i : ι) → W → Packet F A → Program H R (Option (A i))
abbrev Model (F : Type) (A : ι → Type) (H R : Type) :=
  (i : ι) → Packet F A → Cache H R → ProbComp (Option (A i) × Cache H R)

def expose (z : Private W F A H R) : Shown F A H R := (z.1.map Prod.fst,z.2)

def push (i : ι) (x : Packet F A) (a : A i) : Packet F A :=
  (x.1,x.2 ++ [⟨i,a⟩])

def append (i : ι) (x : Packet F A) (w : W) (t : Option (A i) × Cache H R) :
    Private W F A H R := (t.1.map (fun a => (push i x a,w)),t.2)

def publish (i : ι) (x : Packet F A) (t : Option (A i) × Cache H R) :
    Shown F A H R := (t.1.map (push i x),t.2)

theorem project (i : ι) (x : Packet F A) (w : W) :
    expose (H := H) (R := R) ∘ append i x w = publish i x := by
  funext t
  cases t with
  | mk a σ => cases a <;> rfl

def fakeStep (S : Model F A H R) (i : ι) (z : Shown F A H R) :
    ProbComp (Shown F A H R) :=
  match z.1 with
  | none => pure z
  | some x => publish i x <$> S i x z.2

def visible (S : Model F A H R) (start : ProbComp (Shown F A H R)) (is : List ι) :=
  is.foldl (fun p i => p >>= fakeStep S i) start

theorem visible_next (S : Model F A H R) (start : ProbComp (Shown F A H R))
    (is : List ι) (i : ι) :
    visible S start (is ++ [i]) = visible S start is >>= fakeStep S i := by
  simp only [visible,List.foldl_append,List.foldl_cons,List.foldl_nil]

structure Observer (F : Type) (A : ι → Type) (H R : Type) where
  release : Packet F A → Bool
  verify : F → Sigma A → Program H R Bool

/-- Packet or refusal, table before verification, optional decision and final table. -/
abbrev Report (F : Type) (A : ι → Type) (H R : Type) :=
  Shown F A H R × Option Bool × Cache H R

variable [DecidableEq H] [SampleableType R]

def realStep (P : Prover W F A H R) (i : ι) (z : Private W F A H R) :
    ProbComp (Private W F A H R) :=
  match z.1 with
  | none => pure z
  | some (x,w) => append i x w <$> (simulateQ roImpl (P i w x)).run z.2

def process (P : Prover W F A H R) (start : ProbComp (Private W F A H R)) (is : List ι) :=
  is.foldl (fun p i => p >>= realStep P i) start

theorem process_next (P : Prover W F A H R) (start : ProbComp (Private W F A H R))
    (is : List ι) (i : ι) :
    process P start (is ++ [i]) = process P start is >>= realStep P i := by
  simp only [process,List.foldl_append,List.foldl_cons,List.foldl_nil]

def finish (V : Observer F A H R) (z : Shown F A H R) : ProbComp (Report F A H R) :=
  match z.1 with
  | none => pure ((none,z.2),none,z.2)
  | some x =>
    if V.release x then
      (fun t => (z,some t.1,t.2)) <$>
        (simulateQ roImpl (VerifySchedule.verify (V.verify x.1) x.2)).run z.2
    else pure ((none,z.2),none,z.2)

def real (V : Observer F A H R) (P : Prover W F A H R)
    (start : ProbComp (Private W F A H R)) (is : List ι) :=
  (expose <$> process P start is) >>= finish V

def ideal (V : Observer F A H R) (S : Model F A H R)
    (start : ProbComp (Shown F A H R)) (is : List ι) :=
  visible S start is >>= finish V

end Socket.Credential.Ordered
