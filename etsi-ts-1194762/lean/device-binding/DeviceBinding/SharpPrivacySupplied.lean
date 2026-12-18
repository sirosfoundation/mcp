-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacySuppliedTape

/-! Price the public finite-cover attempt against the real wallet,
including its complete trace of public data and actual keyed decision.
The book is supplied before the draw. Its size counts distinct possible
stored replies. No efficient enumeration of a cache is inferred. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session

open Honest (Table)

namespace Supplied

open Alphabet (Labels Words)

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (start : Table) (book : Finset FieldWord)

variable [DecidableEq Address]

/-- A public attempt at one presentation. A mismatched guess returns
outer none with no table. A genuine wallet stop is a successful sample
carrying a stopped observation with the old cache. -/
noncomputable def attempt : ProbComp (Option Full) := do
  let g ← Alphabet.guesses book
  samplePoints p >>= given p d n hash cyclic start g

variable (w : Credential) (x : BLSScalar)

local notation "Try" => attempt p d n hash cyclic start book
local notation "Real" => observed p d n hash cyclic w x start

theorem priced_law (ok : Honest.Ready p d w x) (cover : Covers start book) :
    Try =ᵈ (Real >>= Alphabet.priced book) := by
  let g := Alphabet.guesses book
  let draw := Honest.draws d
  let f := checked p d n hash cyclic start w
  have E : Try =ᵈ (g >>= fun choice => f choice <$> draw) :=
    EvalDistEq.bind_right _ fun choice =>
      (given_law p d n hash cyclic start w choice x ok).symm
  have swap := EvalDistEq.bind_bind_swap g draw (fun choice r => pure (f choice r))
  simp only [← map_eq_pure_bind] at swap
  refine E.trans ?_
  simp only [map_eq_bind_pure_comp] at swap ⊢
  refine swap.trans ?_
  rw [observed,report_law p d n hash cyclic w x start ok,bind_map_left]
  simp only [withFront,bind_assoc,pure_bind]
  exact EvalDistEq.bind_right _ fun r => fixed_tape p d n hash cyclic start book w r cover

theorem event (ok : Honest.Ready p d w x) (cover : Covers start book)
    (E : Option Full → Prop) (miss : ¬ E none) :
    Pr{let z ← Try}[E z] = Alphabet.price book * Pr{let z ← Real}[E (some z)] :=
  ((priced_law p d n hash cyclic start book w x ok cover).prEvent_eq E).trans
    (Alphabet.selected book Real E miss)

theorem acceptance (ok : Honest.Ready p d w x) (cover : Covers start book) :
    Pr{let z ← Try}[z ≠ none] = Alphabet.price book := by
  rw [event p d n hash cyclic start book w x ok cover (fun z => z ≠ none) (fun h => h rfl)]
  simp

end Supplied

end DeviceBinding.SharpDate.Privacy
