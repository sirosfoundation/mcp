-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Bbs.KeyRec

/-! # The signing slice of a shared ideal scalar hash

At a fixed key, domain and ciphersuite, CoreSign hashes the typed scalar sequence
`[SK] ++ messages ++ [domain]`. Here the hash table is indexed by those scalar
sequences; reductions to primitive bytes and the profile's extra refusal cases
are separate. The AGM signer returns the same signature distribution even if
the initial table already contains entries, provided it starts with the
restriction of that very table. The final cache is observed jointly with the
client's output.
-/

namespace Agm.Bbs
open OracleComp OracleSpec

variable {F G Out : Type}

def signingFields (x d : F) (m : List F) := x :: (m ++ [d])

theorem signingFields_injective (x d : F) : Function.Injective (signingFields x d) := by
  intro m m' hm
  simpa [signingFields] using hm

def signingSlice (x d : F) (table : List F → Option F) : List F → Option F :=
  fun m => table (signingFields x d m)

theorem signingSlice_update [DecidableEq F] (x d : F) (table : List F → Option F) (m : List F) (e : F) :
    signingSlice x d (Function.update table (signingFields x d m) (some e)) =
      Function.update (signingSlice x d table) m (some e) := by
  ext m'
  by_cases hm : m' = m
  · subst m'
    simp [signingSlice]
  · have hs : signingFields x d m' ≠ signingFields x d m := fun h =>
      hm (signingFields_injective x d h)
    simp [signingSlice, Function.update_of_ne hm, Function.update_of_ne hs]

variable [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [SampleableType F]

/-- Same algebraic signing rule as `signImpl`, reading and memoizing the
ideal scalar at the full signing fields. Cache rejected denominators as well. -/
noncomputable def keyedSignImpl (ip : IssuerParams F) (gv : Nat → G) (x : F) :
    QueryImpl (signSpec F G) (StateT (List F → Option F) ProbComp) := fun m table => do
  let addr := signingFields x ip.domain m
  let e ← match table addr with
    | some e => pure e
    | none => $ᵗ F
  pure (if x + e = 0 then none else some ((x + e)⁻¹ • issuerB ip gv m, e),
    Function.update table addr (some e))

theorem keyedSignImpl_slice (ip : IssuerParams F) (gv : Nat → G) (x : F) (m : List F)
    (table : List F → Option F) :
    (Prod.map id (signingSlice x ip.domain)) <$> (keyedSignImpl ip gv x m).run table =
      (signImpl ip gv x m).run (signingSlice x ip.domain table) := by
  cases hv : table (signingFields x ip.domain m) <;>
    have he : signingSlice x ip.domain table m = _ := hv <;>
    simp [keyedSignImpl, signImpl, StateT.run, hv, he, signingSlice_update]

/-- For an adaptive signing client (including repeat requests), observing its
final output and the signing slice of the shared table exactly recovers the
existing AGM signing game. Other public hash queries are not part of this client. -/
theorem keyedSigningClient_slice (ip : IssuerParams F) (gv : Nat → G) (x : F)
    (p : OracleComp (signSpec F G) Out) (table : List F → Option F) :
    (Prod.map id (signingSlice x ip.domain)) <$> (simulateQ (keyedSignImpl ip gv x) p).run table =
      (simulateQ (signImpl ip gv x) p).run (signingSlice x ip.domain table) := by
  induction p using OracleComp.inductionOn generalizing table with
  | pure _ => simp
  | query_bind m next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [← keyedSignImpl_slice ip gv x m table, bind_map_left]
    exact congrArg _ (funext fun z => ih z.1 z.2)

end Agm.Bbs
