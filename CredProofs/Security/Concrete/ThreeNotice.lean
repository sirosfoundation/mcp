import CredProofs.Security.Concrete.PublicServiceData
import CredProofs.Security.Concrete.ThreeFresh

/-! §VII. Cache readback, verification and conservation of old replies for both typed public layouts. -/
namespace CredProofs.Security.Concrete.ThreeNotice
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G K N D B F Sig X : Type} [AddCommGroup G] [Module Fr G]
open Concrete.Triad Concrete.NativeRead Concrete.Wiring Model
variable (s : Inputs K N D G B F Sig X)
open Concrete.PublicServiceData Concrete.ThreeReads
variable (pk : K) (n : N) (t : Cache K N D G F)
local notation "o" => oracle K N D G F

structure Plan (K N D G B : Type) where
  play : (Fin 3 → Fr) → Packet K N D G B
  before : Prop
  afterTwo : Word → Word → Prop

variable (v : Plan K N D G B)
def queries := address s (v.play 0)

def Valid : Prop :=
  (∀ w : Words, address s (v.play (decode ∘ w)) = queries s v) ∧
  ∀ w : Words, v.before → v.afterTwo (w 0) (w 1) → accepts s pk n (v.play (decode ∘ w)) w

abbrev Readout (K N D G F : Type) := ThreeReads.Trial (Query K N D G F) Word
def outcome (z : Readout K N D G F) : Outcome K N D G B F :=
  ((z.1.map (fun w => (v.play (decode ∘ w),w)),z.1.map (fun _ => true)),z.2)

def finish (z : Readout K N D G F) : Law (Outcome K N D G B F) := do
  match z.1 with
  | none => pure ((none,none),z.2)
  | some w =>
    let p := v.play (decode ∘ w)
    let (b,u) ← run o z.2 (address s p) True (fun _ _ => True)
    pure ((some (p,w),b.map (decideAt s pk n p)),u)

def raw := run o t (queries s v) v.before v.afterTwo
def real := raw s t v >>= finish s pk n v

theorem finite (ht : Oracle.consistent t) (r : Outcome K N D G B F)
    (seen : possible (real s pk n t v) r) : Oracle.consistent r.2 := by
  rw [real,possible,mem_support_bind_iff] at seen
  obtain ⟨⟨w,u⟩,trial,seen⟩ := seen
  have hu : Oracle.consistent u := (settled o _ _ _ _ _ ht trial).1.1.1
  cases w with
  | none => rw [eq_of_mem_support_pure _ seen]; exact hu
  | some w =>
    unfold finish at seen
    dsimp only at seen
    rw [mem_support_bind_iff] at seen
    obtain ⟨⟨a,z⟩,see,result⟩ := seen
    rw [eq_of_mem_support_pure _ result]
    exact (settled o _ _ _ _ _ hu see).1.1.1

theorem verified (ht : Oracle.consistent t) (hv : Valid s pk n v) :
    real s pk n t v = (do let z ← raw s t v; pure (outcome v z)) := by
  unfold real
  apply OracleComp.bind_congr_of_forall_mem_support
  rintro ⟨_|w,u⟩ trial
  · rfl
  obtain ⟨pre,late,hit⟩ := (settled o _ _ _ _ _ ht trial).2 w rfl
  have ok := hv.2 w pre late
  classical
  have eq : decideAt s pk n (v.play (decode ∘ w)) w = true := decide_eq_true ok
  have same : ∀ i, u (address s (v.play (decode ∘ w)) i) = some (w i) := by
    rw [hv.1 w]
    exact hit
  simp only [finish,cached o _ _ w same,pure_bind,outcome,Option.map_some,eq]

theorem growth (ht : Oracle.consistent t) (hv : Valid s pk n v)
    (r : Outcome K N D G B F) (seen : possible (real s pk n t v) r) :
    Footprint.adds t r.2 3 := by
  rw [verified s pk n t v ht hv,possible,mem_support_bind_iff] at seen
  obtain ⟨trial,good,eq⟩ := seen
  rw [eq_of_mem_support_pure _ eq]
  exact (settled o _ _ _ _ _ ht good).1
end

end CredProofs.Security.Concrete.ThreeNotice
