import CredProofs.Model.Attempts

/-! §VII.B, S15. Scoring the actual original. See Evidence/Provenance.tsv for the source and changes. -/
namespace CredProofs.Model.Entitled
open CredProofs.Primitives
noncomputable section

open CredProofs.Model
variable {A W P E X : Type} {o : Oracle A W} (s : Service o)

/-- §VII.B, S15, carry prefix state to the fresh challenge and final verification. -/
def original {d q : Nat} {Submission : Type} (b : Limits) (atSigner : Bool)
    (ready : s.Request → s.Secret → Bool) (bare : s.Notice → Option P)
    (strategy : s.Strategy X d) (nonce : Law s.Nonce)
    (post : X → s.Nonce → Law (Client A W Submission q))
    (judge : s.Nonce → Submission → Table A W → Law (P × Bool × Table A W)) :
    Law (Attempts.Audit s P × s.Nonce × Submission × P × Bool × Table A W) := do
  let (x,j) ← Attempts.play s b atSigner ready bare strategy
  let n ← nonce
  let (z,t) ← o.run j.1.table (post x n)
  return (j,n,z,← judge n z t)

/-- §VII.B, S15, score the original evidence at the same nonce, packet and table. -/
def events {Submission : Type} (j : Attempts.Audit s P) (n : s.Nonce) (z : Submission) (p : P)
    (t : Table A W) (accepted : Bool)
    (checks : s.Nonce → Submission → P → Table A W → E → Prop) (subject : E → s.Request)
    (actual : Option E) : Prop × Prop × Prop :=
  let ok := fun e => checks n z p t e ∧ subject e ∈ j.1.entitled
  let unsupported := accepted = true ∧ ¬ ∃ e, ok e
  (Attempts.fresh s j n p ∧ unsupported,unsupported,
   accepted = true ∧ ¬ succeeds ok actual)

/-- §VII.B, S15, the two freshness exclusions. -/
def freshList {N : Type} (attempted : List N) (released : List P) (n : N) (p : P) :=
  n ∉ attempted ∧ p ∉ released

/-- §VII.B, S15, erase a successful reader to obtain existential support. -/
def projectedEvents {N Row : Type} (attempted : List N) (released : List P)
    (entitled : List Row) (n : N) (p : P) (accepted : Bool)
    (check : N → P → E → Prop) (matchRow : E → Row → Prop) (actual : Option E) :
    Prop × Prop × Prop :=
  let ok := fun e => check n p e ∧ ∃ a ∈ entitled, matchRow e a
  let unsupported := accepted = true ∧ ¬ ∃ e, ok e
  (freshList attempted released n p ∧ unsupported,unsupported,
   accepted = true ∧ ¬ succeeds ok actual)

end
end CredProofs.Model.Entitled
