import CredProofs.Security.Predicates.DateDomain
import CredProofs.Model.AdditionRecovery

/-! P2. The retained system verifies one DATE proof on the difference.
The new predicate uses a separate DATE proof on the later value itself.
The provider supplies an arbitrary authentication method and core. -/
namespace CredProofs.DateDomain
open Primitives Model Installation
noncomputable section

structure Plan (r : ℕ) (G : Type) where
  bases : Bases r G
  span : Window r G
  limit : Window r G
  safe : 2 * span.hi < r
  strict : limit.hi < span.hi

variable {r : ℕ} [Fact r.Prime] {G : Type} [AddCommGroup G] [Module (ZMod r) G]
namespace Plan
variable (s : Plan r G)

abbrev c := com s.bases

/-- Only indices 0 and 1, in this order. The relation is true integer order,
without a short-difference precondition or a restriction on the message type. -/
def f : Family s.c 2 2 where
  Context := ℕ
  count := 1
  member _ := {
    arity := 2
    Input := Unit
    Auxiliary := Unit
    supported := fun j _ _ => j = id
    holds := fun _ _ v _ => (v 0 : ZMod r).val ≤ (v 1 : ZMod r).val }

def ms : s.f.Members := fun _ => {
  Parameter := s.span.Seed
  Proof := s.span.Proof
  setup := s.span.setup
  prove k u x v := do
    let mask ← s.span.coins
    return some (s.span.send k u x.all x.context (x.chosen (1 : Fin 2) - x.chosen (0 : Fin 2))
      (v.values (1 : Fin 2) - v.values (0 : Fin 2)) (v.coins (1 : Fin 2) - v.coins (0 : Fin 2)) mask)
  check _ k u x := s.span.check k u x.all x.context (x.chosen (1 : Fin 2) - x.chosen (0 : Fin 2)) }

def d : Addition s.f where
  rule := {
    arity := 1
    Input := Unit
    Auxiliary := Unit
    supported := fun j _ _ => j 0 = 1
    holds := fun _ _ v _ => (v 0 : ZMod r).val ≤ s.limit.hi }
  system := {
    Parameter := s.limit.Seed
    Proof := s.limit.Proof
    setup := s.limit.setup
    prove k u x v := do
      let mask ← s.limit.coins
      return some (s.limit.send k u x.all x.context (x.chosen (0 : Fin 1))
        (v.values (0 : Fin 1)) (v.coins (0 : Fin 1)) mask)
    check _ k u x := s.limit.check k u x.all x.context (x.chosen (0 : Fin 1)) }

/-- A concrete request for the domain and strictness tests. The main
knowledge statements quantify over every well-formed submitted request. -/
def request (nonce : ℕ) : s.d.family.Request :=
  ⟨[],id,nonce,Fin.cases (motive := fun i => Fin (s.d.family.member i).arity → Fin 2)
    (fun _ => 1) (fun _ => id),
    Fin.cases (motive := fun i => (s.d.family.member i).Input) () (fun _ => ())⟩

theorem form (nonce : ℕ) : s.d.family.WellFormed (s.request nonce) := by
  refine ⟨List.nodup_nil,Function.injective_id,?_,?_⟩
  · intro j h
    cases h
  · intro i
    change Fin 2 at i
    fin_cases i
    · exact ⟨fun (j k : Fin 1) _ => Subsingleton.elim j k,rfl⟩
    · exact ⟨Function.injective_id,rfl⟩

abbrev small := s.f.game s.ms
abbrev large := s.d.family.game (s.d.members s.ms)

end Plan

/-- Verification and authenticated disclosure. The domain premise is added
only on the knowledge route. The logged route does not use it. -/
structure Provider (s : Plan r G) where
  auth : Authentication (ZMod r) Unit 2
  key : Unit → auth.Key
  core : System s.c.Parameter auth.Key (CoreInput s.c Unit ℕ 2 2)
    (CoreWitness s.c auth 2)

namespace Provider
variable {s : Plan r G} (x : Provider s)

/-- No order test. The later value bound is for completeness.
Only the earlier attribute is needed for knowledge. -/
def Domain : Prop :=
  ∀ i m σ, x.auth.registered i (x.key i) → x.auth.auth (x.key i) m σ →
    (m 0).val + s.span.hi < r

def old : Installation s.f x.auth where
  contextOK _ _ := True
  core := x.core
  members := s.ms

abbrev plus := s.d.install x.old
abbrev earlier := x.old.openedTrial x.key
abbrev extended := x.plus.openedTrial x.key
abbrev base := x.old.coreTrial x.key

end Provider
end
end CredProofs.DateDomain
