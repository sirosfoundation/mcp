import CredProofs.Primitives.Noninteractive
import CredProofs.Lemmas.Probability.Distance

/-! Appendix on scope, growing suites. A local bit game and a separate cost for
implementing a reader on the generated tape. -/
namespace CredProofs.Theory.Growing
open Primitives OracleComp OracleSpec ENNReal MeasureTheory
open Lemmas.Probability.Distance
noncomputable section

abbrev Bits (k : Nat) := Fin k → Bool

def uniform (T : Type) [Fintype T] [Nonempty T] : Law T :=
  letI := SampleableType.ofFintype T
  uniformSample T

/-- A seed encodes the prover's tape, not the challenger parameter. -/
structure Seed (T : Type) where
  length : Nat
  produce : Bits length → T

def Seed.law {T : Type} (b : Seed T) : Law T :=
  b.produce <$> uniform (Bits b.length)

variable {T : Type} (g : Challenge)

/-- One change in tape distribution before submitting or reading the proof. -/
theorem replace_tape (p q : Law T) (w : g.Writer T) (e : g.Reader T) :
    g.miss p w e ≤ g.miss q w e + distance p q := by
  let k := fun t h => do
    let r ← e h t
    pure (h, w h t, r)
  let K := fun t => g.draw >>= k t
  have swap (t : Law T) : g.run t w e =ᵈ (t >>= K) :=
    EvalDistEq.bind_bind_swap g.draw t (fun h v => k v h)
  let : MeasurableSpace (g.Public × g.Output × Option g.Witness) := ⊤
  refine (prEvent_le_prEvent_add_measureETVDist (g.run p w e) (g.run q w e)
    (fun z => g.accepts z.1 z.2.1 ∧ ¬ succeeds (g.valid z.1 z.2.1) z.2.2)
    Measurable.of_discrete).trans (add_le_add le_rfl ?_)
  exact (distance_congr (swap p) (swap q)).trans_le
    (distance_bind_le_of_common_kernel p q K)

/-- The reader chosen by the local bit game can use all of its bits.
Using it on real tapes requires this additional implementation property. -/
def Factors (b : Seed T) (r : g.Reader (Bits b.length)) (e : g.Reader T) : Prop :=
  ∀ h z, r h z =ᵈ e h (b.produce z)

def onBits (w : g.Writer T) (b : Seed T) : g.Writer (Bits b.length) :=
  fun h z => w h (b.produce z)

theorem read_bits (p : Law T) (w : g.Writer T) (b : Seed T)
    (r : g.Reader (Bits b.length)) (e : g.Reader T) (ok : Factors g b r e) :
    g.miss p w e ≤ g.miss (uniform (Bits b.length)) (onBits g w b) r + distance p b.law := by
  have exactRun : g.run b.law w e =ᵈ g.run (uniform (Bits b.length)) (onBits g w b) r := by
    simp only [Challenge.run, Seed.law, bind_map_left, onBits]
    refine EvalDistEq.bind_right g.draw fun h => ?_
    refine EvalDistEq.bind_right _ fun z => ?_
    exact EvalDistEq.bind_left (ok h z).symm _
  refine (replace_tape g p b.law w e).trans ?_
  exact add_le_add (exactRun.prEvent_eq _).le le_rfl

end
end CredProofs.Theory.Growing
