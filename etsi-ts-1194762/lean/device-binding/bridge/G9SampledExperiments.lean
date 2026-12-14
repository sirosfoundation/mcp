-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import G9SampledPublic
import Socket.Proofs.Unforge.World

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
open Star Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open SharedShaReplay.ShakeFork ConfiguredRawFamily
open scoped Classical
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1200000
set_option maxRecDepth 8200

namespace Sampled

variable {limbs n L : ℕ} {State : Type}

variable (base : BbsEphRequest limbs n L) (bp2 : BlsG2)
    (keys : ProbComp (Secret bp2)) (pol : RegisteredIssuerPolicy L)
    (sign : Signing L) (pre : PublicPoint → Before L State)
    (H : PublicSHA) (suffix : PublicPoint → Record L State → ProbComp (Guess L))

/-- The suffix receives the entire caller record but no signing port. -/
def reduce {Y : Type} (out : Guess L → Y) (pk : PublicPoint) :
    OracleComp (ForwardPort L) Y := do
  let a ← forwardSetup (registered base pk) pol (pre pk) H
  liftComp (out <$> suffix pk a) (ForwardPort L)

local notation "I" => issuer base bp2 keys sign H
local notation "Go" => reduce base pol pre H suffix
local notation "P(" x ")" => publicKey bp2 x
local notation "A(" x ")" => run (setup (registered base P(x)) bp2 (material base bp2 x)
  pol sign (pre P(x))) H

theorem reduction_law {Y : Type} (out : Guess L → Y) (x : Secret bp2) :
    (simulateQ (signImpl I x) (Go out P(x))).run [] =
      (fun z => (out z,encodedLog pol (A(x)).signed)) <$> suffix P(x) A(x) := by
  simp only [reduce, simulateQ_bind, StateT.run_bind]
  rw [setup_forward base bp2 keys pol sign pre x H,pure_bind]
  rw [signImpl_liftComp I x (out <$> suffix P(x) A(x)),Functor.map_map]

theorem reduction_budget {Y : Type} (out : Guess L → Y) (s : ℕ)
    (calls : ∀ pk a d, IsQueryBoundP (pre pk a d) (fun t => t.isRight = true) s)
    (pk : PublicPoint) :
    IsQueryBoundP (Go out pk) (fun q => q.isRight = true) s := by
  have coins (Z : ProbComp Y) :
      IsQueryBoundP (liftComp Z (ForwardPort L)) (fun q => q.isRight = true) 0 := by
    induction Z using OracleComp.inductionOn with
    | pure _ => simp
    | query_bind q cont ih =>
      rw [liftComp_bind, liftComp_query, ← Nat.zero_add 0]
      exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 0).2 (by simp)) (fun r _ => ih r)
  unfold reduce
  refine isQueryBoundP_bind (n := s) (m := 0) ?_ (fun _ _ => coins _)
  exact IsQueryBoundP.of_imp (fun _ _ => trivial)
    (forwardSetup_budget (registered base pk) pol (pre pk) H s (calls pk))

def unissued (x : BLSScalar) (d : Nat) (log : Issued L) (f : Forgery L) : Prop :=
  SigEq base.generators (d : BLSScalar) x f.1 f.2.1 f.2.2 ∧ f.1 ∉ encodedLog pol log

def issuerWin (x : BLSScalar) (a : Record L State) (z : Guess L) : Prop :=
  unissued base pol x a.domain a.signed z.1 ∨ z.2 = x

def monitor (x : Secret bp2) : ProbComp Bool :=
  (fun z => decide (issuerWin base pol x.val A(x) z)) <$> suffix P(x) A(x)

def forgeGame := forgeExp I base.generators (Go Prod.fst)
def keyGame := keyExp I (Go Prod.snd)

theorem issuer_games :
    Pr{let b ← keys >>= monitor base bp2 pol sign pre H suffix}[b = true] ≤
      adv (forgeGame base bp2 keys pol sign pre H suffix) +
      adv (keyGame base bp2 keys pol sign pre H suffix) := by
  let f (x : Secret bp2) := (fun z => decide (unissued base pol x.val (A(x)).domain
    (A(x)).signed z.1)) <$> suffix P(x) A(x)
  let g (x : Secret bp2) := (fun z => decide (z.2 = x.val)) <$> suffix P(x) A(x)
  have fLaw : forgeGame base bp2 keys pol sign pre H suffix = keys >>= f := by
    unfold forgeGame forgeExp
    refine congrArg (fun u => keys >>= u) (funext fun x => ?_)
    erw [reduction_law base bp2 keys pol sign pre H suffix Prod.fst x,bind_map_left,bind_pure_comp]
    have eq : (A(x)).domain = domain base H P(x) :=
      congrArg Record.domain (setup_exact _ bp2 (material base bp2 x) pol sign (pre P(x)) H)
    dsimp only [f]
    rw [eq]
    refine congrArg (fun h => h <$> suffix P(x) A(x)) (funext fun z => ?_)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact Iff.rfl
  have gLaw : keyGame base bp2 keys pol sign pre H suffix = keys >>= g := by
    unfold keyGame keyExp
    refine congrArg (fun u => keys >>= u) (funext fun x => ?_)
    erw [reduction_law base bp2 keys pol sign pre H suffix Prod.snd x,bind_map_left,bind_pure_comp]
    rfl
  rw [fLaw,gLaw]
  unfold adv
  have w := prEvent_bind_le_add3 keys (monitor base bp2 pol sign pre H suffix) f g
    (· = true) (· = true) (· = true) 0 (by
      intro x _
      simp only [f,g,monitor,prEvent_map,decide_eq_true_eq,add_zero]
      exact prEvent_or_le (suffix P(x) A(x))
        (fun z => unissued base pol x.val (A(x)).domain (A(x)).signed z.1) (fun z => z.2 = x.val))
  simpa only [add_zero] using w

end Sampled
end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
