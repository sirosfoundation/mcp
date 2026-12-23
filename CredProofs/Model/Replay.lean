import CredProofs.Primitives.Oracle
import CredProofs.Foundations.Independent

/-! §V.B. A tape-indexed representation of the public pair experiment.
    A position in the post-nonce tape denotes a query attempt, including the
    verifier's M attempts. The pre-nonce state is fixed throughout a replay. -/
namespace CredProofs.Model
open Primitives
noncomputable section

/-- §V.B, th:replay. A phase with an entitled log and finite prior table. -/
structure Phase (A W I S Row : Type) where
  issuer : I
  state : S
  table : Table A W
  entitled : List Row

/-- §V.B, data of a fixed two-phase public verification experiment. -/
structure Replay (A W : Type) (o : Oracle A W) where
  Issuer : Type
  State : Type
  Row : Type
  Nonce : Type
  Tape : Type
  Packet : Type
  Local : Type
  Evidence : Type
  M : Nat
  q : Nat
  first : Law (Phase A W Issuer State Row)
  issued : Issuer → Row → Prop
  fresh : Law Nonce
  coins : Issuer → State → Nonce → Law Tape
  ask : Issuer → State → Nonce → Tape → Fin q → List (A × W) → Option A
  submit : Issuer → State → Nonce → Tape → List (A × W) → Packet
  address : Packet → Fin M → A
  announced : Packet → Fin M → Local
  transcript : Packet → Fin M → Local
  binds : Nonce → Packet → Fin M → Prop
  structureOK : Issuer → Nonce → Packet → Prop
  verify : Issuer → Packet → Fin M → W → Prop
  compatible : Fin M → W → W → Prop
  explains : Issuer → Row → Packet → Evidence → Prop

namespace Replay
variable {A W : Type} {o : Oracle A W} (r : Replay A W o)

/-- §V.B, nonce and fixed prover tape before the uniform replies. -/
abbrev Context := Phase A W r.Issuer r.State r.Row × r.Nonce × r.Tape

/-- §V.B, one potential reply for each prover or verifier read. -/
abbrev Words := Fin (r.q+r.M) → W

/-- §V.B, actual public packet, query trace and final table. -/
abbrev Run := r.Packet × (Fin (r.q+r.M) → Option A) × Table A W

/-- §V.B, a fixed tape with a finite query trace, earlier replies and the hidden table. -/
abbrev Cursor := (Fin (r.q+r.M) → Option A) × List (A × W) × Table A W

/-- §V.B, a repeated address consumes a query position and reuses the saved word. -/
def answer (w : r.Words) (z : r.Cursor) (j : Fin (r.q+r.M)) (a : A) : r.Cursor :=
  letI := o.equal
  let v := (z.2.2 a).getD (w j)
  (Function.update z.1 j (some a),z.2.1 ++ [(a,v)],Function.update z.2.2 a (some v))

/-- §V.B, only the prover's own prior reads are visible during the final phase.
    An unused position leaves both the trace and table untouched. -/
def prover (x : r.Context) (w : r.Words) : r.Cursor :=
  (List.finRange r.q).foldl (fun z i =>
    match r.ask x.1.issuer x.1.state x.2.1 x.2.2 i z.2.1 with
    | none => z
    | some a => r.answer w z (Fin.castAdd r.M i) a) (fun _ => none,[],x.1.table)

/-- §V.B, submit once before the M verifier reads. No private journal,
    verifier answer or unqueried table cells are passed to the prover. -/
def run (x : r.Context) (w : r.Words) : r.Run :=
  let z := r.prover x w
  let p := r.submit x.1.issuer x.1.state x.2.1 x.2.2 z.2.1
  let y := (List.finRange r.M).foldl (fun u i =>
    r.answer w u (Fin.natAdd r.q i) (r.address p i)) z
  (p,y.1,y.2.2)

/-- §V.B, independent uniform nonce followed by post-nonce coins. -/
def contexts : Law r.Context := do
  let t ← r.first
  let n ← r.fresh
  return (t,n,← r.coins t.issuer t.state n)

/-- §V.B, the unfiltered original retains phase one and every attempted read. -/
def original : Law (r.Context × r.Run) := do
  let x ← r.contexts
  return (x,r.run x (← ProbComp.sampleIID (r.q+r.M) o.fresh))

/-- §V.B, locate a first read by its actual trace position. -/
def firstAt (y : r.Run) (a : A) (j : Fin (r.q+r.M)) : Prop :=
  y.2.1 j = some a ∧ ∀ h, h < j → y.2.1 h ≠ some a

/-- §V.B, actual role test under the recorded verifier reply. -/
def checked (x : r.Context) (y : r.Run) (i : Fin r.M) : Prop :=
  r.binds x.2.1 y.1 i ∧ succeeds (r.verify x.1.issuer y.1 i) (y.2.2 (r.address y.1 i))

/-- §V.B, eq:replay. The nonce must bind at every logical entry. -/
def accepts (x : r.Context) (y : r.Run) : Prop :=
  r.structureOK x.1.issuer x.2.1 y.1 ∧ ∀ i, r.checked x y i

/-- §V.B, actual opening and authentication evidence for one entitled row. -/
def explainsOriginal (x : r.Context) (y : r.Run) (e : r.Evidence) : Prop :=
  ∃ row ∈ x.1.entitled, r.explains x.1.issuer row y.1 e

/-- §V.B, number of anticipated nonces, multiplicity and bad reply width. -/
structure Budget where
  Q : Nat
  anticipated : Nat
  multiplicity : Nat
  width : Nat

/-- §V.B, a finite cover of at most n distinct possibilities. -/
def cover {X : Type} (n : Nat) (p : X → Prop) : Prop :=
  ∃ xs : List X, xs.length ≤ n ∧ ∀ x, p x → x ∈ xs

/-- §V.B, public layout, valid prehistory and incompatibility counts.
    The nonce allowance covers the union of roles at one address.
    C17, INTERPRETED. Width counts w itself because compatibility is
    irreflexive, even though search omits w from the permutation. -/
def layout [Fintype W] [Fintype r.Nonce] (b : Budget) : Prop :=
  o.Uniform ∧ 0 < Fintype.card r.Nonce ∧
  (∀ n, probability r.fresh (· = n) = (Fintype.card r.Nonce : Cost)⁻¹) ∧
  (∀ z, possible r.first z →
    cover b.Q (fun a => (z.table a).isSome) ∧ ∀ l ∈ z.entitled, r.issued z.issuer l) ∧
  (∀ a, cover b.anticipated (fun n => ∃ p i, r.address p i = a ∧ r.binds n p i)) ∧
  (∀ a, cover b.multiplicity (fun i => ∃ p, r.address p i = a)) ∧
  (∀ i w, cover b.width (fun v => ¬ r.compatible i w v)) ∧
  (∀ i w, ¬ r.compatible i w w) ∧
  (∀ p p' i, r.address p i = r.address p' i → r.announced p i = r.announced p' i)

/-- §V.B, a tape implementation must issue the advertised verifier reads,
    preserve old replies and depend only on earlier words for each next address. -/
def faithful : Prop :=
  ∀ x, possible r.contexts x → ∀ w,
    let y := r.run x w
    Oracle.extendsTable x.1.table y.2.2 ∧
    (∀ i, y.2.1 (Fin.natAdd r.q i) = some (r.address y.1 i)) ∧
    (∀ a j, x.1.table a = none → r.firstAt y a j → y.2.2 a = some (w j)) ∧
    (∀ j (v : r.Words), (∀ h, h < j → w h = v h) → (r.run x v).2.1 j = y.2.1 j)

end Replay
end
end CredProofs.Model
