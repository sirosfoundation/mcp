-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Prover

/-!
# S0.14 The honest presentation

`Honest S` describes how an honest holder presents, for a star setting `S` of `m` proofs (the
core and the plugins, in the pair slots):
1. fresh openings for the credential (`sampleOpn`, A.5.3.3: a slot serves one presentation);
2. the public data `pub req cred o` (the request, the disclosed values, the commitments, the plugin
   public outputs);
3. for each proof `i`, its statement `stmt i (pub …)` and witness `wit i cred o`, and its honest
   prover `prover i` (`Socket.Prover`: coins and the random oracle, `none` after its own retries);
4. the output `assemble pub proofs` when every prover returned a proof, `none` otherwise.

`Valid h req cred`: every proof's relation holds for every fresh opening.
`AssembleOK h`: an honestly assembled output passes the verifier's other checks (`ok`) and carries
the statements and proofs it was assembled from (the envelope's completeness, EV-C, as a
matching statement).

Definitions only; no proofs.
-/

open OracleComp OracleSpec

namespace Socket

open Star

/-- Run `f 0, …, f (n − 1)` in order, with a type per index. -/
def seqDep {M : Type → Type} [Monad M] :
    {n : ℕ} → {β : Fin n → Type} → ((i : Fin n) → M (β i)) → M ((i : Fin n) → β i)
  | 0, _, _ => pure fun i => Fin.elim0 i
  | _ + 1, β, f => do
      let a ← f 0
      let rest ← seqDep (β := fun i => β i.succ) fun i => f i.succ
      pure (Fin.cons (α := β) a rest)

/-- All results present. -/
def allSome {n : ℕ} {β : Fin n → Type} (r : (i : Fin n) → Option (β i)) :
    Option ((i : Fin n) → β i) :=
  if h : ∀ i, (r i).isSome then some fun i => (r i).get (h i) else none

variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}

/-- **The honest presentation** (see the module docstring). -/
structure Honest (S : StarSetting m Stmt Proof Commit H Chal Out) where
  Req : Type
  Cred : Type
  Opn : Type
  Pub : Type
  sampleOpn : Cred → ProbComp Opn
  pub : Req → Cred → Opn → Pub
  stmt : (i : Fin m) → Pub → Stmt i
  Wit : Fin m → Type
  wit : (i : Fin m) → Cred → Opn → Wit i
  rel : (i : Fin m) → Stmt i → Wit i → Prop
  prover : (i : Fin m) → Prover H Chal (Stmt i) (Wit i) (Proof i)
  assemble : Pub → ((i : Fin m) → Proof i) → Out

variable {S : StarSetting m Stmt Proof Commit H Chal Out}

/-- **The honest presentation of `cred` for `req`**: coins and the random oracle; `none` when a
prover returns `INVALID`. -/
def Honest.present (h : Honest S) (req : h.Req) (cred : h.Cred) :
    OracleComp (unifSpec + (H →ₒ Chal)) (Option Out) := do
  let o ← liftComp (h.sampleOpn cred) (unifSpec + (H →ₒ Chal))
  let pb := h.pub req cred o
  let rs ← seqDep (β := fun i => Option (Proof i)) fun i =>
    h.prover i (h.stmt i pb) (h.wit i cred o)
  pure ((allSome rs).map (h.assemble pb))

/-- Every proof's relation holds for every fresh opening. -/
def Honest.Valid (h : Honest S) (req : h.Req) (cred : h.Cred) : Prop :=
  ∀ o ∈ support (h.sampleOpn cred), ∀ i, h.rel i (h.stmt i (h.pub req cred o)) (h.wit i cred o)

/-- An honestly assembled output passes `ok` and carries its statements and proofs (EV-C). -/
def Honest.AssembleOK (h : Honest S) : Prop :=
  ∀ (req : h.Req) (cred : h.Cred) (o : h.Opn), o ∈ support (h.sampleOpn cred) →
    ∀ πs : (i : Fin m) → Proof i,
      S.ok (h.assemble (h.pub req cred o) πs) = true ∧
      ∀ i, S.stmt i (h.assemble (h.pub req cred o) πs) = h.stmt i (h.pub req cred o) ∧
        S.proof i (h.assemble (h.pub req cred o) πs) = πs i

end Socket
