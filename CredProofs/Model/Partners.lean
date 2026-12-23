import CredProofs.Model.Replay

/-! §V.B, th:replay. First local acceptance ends the search, even on an
    incompatible answer. Every rerun changes one tape position only. -/
namespace CredProofs.Model.Replay
open Primitives
noncomputable section
open scoped Classical
variable {A W : Type} {o : Oracle A W} (r : Replay A W o)

/-- §V.B, try a uniformly ordered list of all alternatives without replacement. -/
def randomOrder (shuffle : W → Law (List W)) : Prop :=
  ∀ w, (∀ xs, possible (shuffle w) xs ↔ xs.Nodup ∧ ∀ v, v ∈ xs ↔ v ≠ w) ∧
    ∀ xs ys, possible (shuffle w) xs → possible (shuffle w) ys →
      probability (shuffle w) (· = xs) = probability (shuffle w) (· = ys)

/-- §V.B, actual first position of a role's question in the centre transcript. -/
def location (y : r.Run) (i : Fin r.M) : Option (Fin (r.q+r.M)) :=
  (List.finRange _).find? fun j => decide (y.2.1 j = some (r.address y.1 i))

/-- §V.B, the matching local accepting partner, with the number of attempts. -/
abbrev Attempt := Option r.Run × Nat

/-- §V.B, keep the same prehistory and post-nonce prover coins. -/
def search (x : r.Context) (w : r.Words) (i : Fin r.M) (j : Fin (r.q+r.M)) :
    List W → r.Attempt
  | [] => (none,0)
  | v :: tail =>
    let z := r.run x (Function.update w j v)
    if r.location z i = some j ∧ r.checked x z i then
      (if r.compatible i (w j) v then some z else none,1)
    else
      let a := search x w i j tail
      (a.1,a.2+1)

/-- §V.B, actual first-accepting replay, with no search on a prior hit. -/
def find (shuffle : W → Law (List W)) (x : r.Context) (w : r.Words)
    (i : Fin r.M) : Law r.Attempt := do
  let y := r.run x w
  if ¬ r.accepts x y then return (none,0)
  if x.1.table (r.address y.1 i) ≠ none then return (none,0)
  let some j := r.location y i | return (none,0)
  return r.search x w i j (← shuffle (w j))

/-- §V.B, eq:replay. Retain the original even on failed verification or replay. -/
abbrev Trial := (r.Context × r.Run) × (Fin r.M → r.Attempt)

/-- §V.B, sample one centre and seek all partners around that same centre. -/
def trials (shuffle : W → Law (List W)) : Law r.Trial := do
  let x ← r.contexts
  let w ← ProbComp.sampleIID (r.q+r.M) o.fresh
  return ((x,r.run x w), ← independent r.M (r.find shuffle x w))

/-- §V.B, declaration of compatibility, including a common local statement. -/
def partner (x : r.Context) (y : r.Run) (i : Fin r.M) (z : r.Run) : Prop :=
  r.checked x y i ∧ r.checked x z i ∧ r.address y.1 i = r.address z.1 i ∧
  r.announced y.1 i = r.announced z.1 i ∧
  ∃ u v, y.2.2 (r.address y.1 i) = some u ∧ z.2.2 (r.address z.1 i) = some v ∧
    r.compatible i u v

/-- §V.B, local readers see public transcripts. The private entitled log is
    used only to score the returned evidence or the residual tests. -/
structure Reader where
  Part : Fin r.M → Type
  localRead : (i : Fin r.M) → r.Local → W → r.Local → W → Option (Part i)
  assemble : r.Issuer → r.Nonce → r.Packet → ((i : Fin r.M) → Option (Part i)) →
    Option r.Evidence
  issuerEvent : r.Trial → Prop
  localEvent : r.Trial → Prop

/-- §V.B, the return of the actual public reader, without pre-nonce private data. -/
def recovered (e : r.Reader) (z : r.Trial) : Prop :=
  let x := z.1.1
  let y := z.1.2
  let pieces := fun i => do
    let u ← y.2.2 (r.address y.1 i)
    let p ← (z.2 i).1
    let v ← p.2.2 (r.address p.1 i)
    e.localRead i (r.transcript y.1 i) u (r.transcript p.1 i) v
  succeeds (r.explainsOriginal x y) (e.assemble x.1.issuer x.2.1 y.1 pieces)

/-- §V.B, deterministic interface required from the installed public relation,
    local readers, layout, encoding and opening checks, conditional on pairs. -/
def resolves (e : r.Reader) (shuffle : W → Law (List W)) : Prop :=
  ∀ z : r.Trial, possible (r.trials shuffle) z → r.accepts z.1.1 z.1.2 →
    (∀ i, succeeds (r.partner z.1.1 z.1.2 i) (z.2 i).1) →
    r.recovered e z ∨ e.issuerEvent z ∨ e.localEvent z

/-- §V.B, eq:replay, count complete executions including the original. -/
def executions (z : r.Trial) : Cost :=
  1 + ((List.ofFn fun i => (z.2 i).2).sum : Nat)

/-- §V.B, unsupported acceptance in the actual experiment without reruns. -/
def unsupported : Cost :=
  probability r.original fun z => r.accepts z.1 z.2 ∧ ¬ ∃ e, r.explainsOriginal z.1 z.2 e

/-- §V.B, eq:replay. The failure probability is unconditional. -/
def miss (e : r.Reader) (shuffle : W → Law (List W)) : Cost :=
  probability (r.trials shuffle) fun z => r.accepts z.1.1 z.1.2 ∧ ¬ r.recovered e z

end
end CredProofs.Model.Replay
