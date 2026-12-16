-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedAcceptedProjection

/-! # A sufficient condition for the selected coordinates

The earlier verifier may admit a family of keys under which the
authenticated values used by predicates are fixed. A reduction can
choose such a key after running the replacement core reader. The
constructor below needs only old core proof generation and facts
about the two authentication relations. No issuer or predicate
reader is available to it. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Relay

open Independent OracleComp OracleSpec ENNReal
open Issue

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable (d : Description) (k : Core d)
local notation "new" => (install d k)

structure Anchor where
  fallback : d.PK × d.Y₀
  issue : Stmt d → k.PK → Values d → k.A → d.PK × d.A
  justify : ∀ x pk m a, k.verify pk m a →
    let b := issue x pk m a
    d.verify b.1 m b.2 ∧
      ∀ n y, d.verify b.1 n y → (∀ i ∈ x.disclosed, n i.1 = i.2) →
        ∀ j l, n (x.committed (x.pick j l)) = m (x.committed (x.pick j l))
  prove : d.U → d.S₀ → CoreStatement d.F d.G d.Context d.PK d.L d.N → Cred d → d.Y₀
  checked : ∀ u s c w, credential d.c d.verify u c w →
    d.core.check u s c (prove u s c w)

def convert (a : Anchor d k) : Convert d k :=
  fun u s _ x pk v _ r =>
    match r with
    | none => a.fallback
    | some w =>
      let b := a.issue x pk w.1 w.2.1
      (b.1,a.prove u s (coreInput x b.1 v) (w.1,b.2,w.2.2))

theorem compatible (a : Anchor d k) : Compatible d k (convert d k a) := by
  intro u s t x pk v π w _ cd
  let b := a.issue x pk w.1 w.2.1
  obtain ⟨auth,fixed⟩ := a.justify x pk w.1 w.2.1 cd.1
  exact ⟨a.checked u s (coreInput x b.1 v) (w.1,b.2,w.2.2) ⟨auth,cd.2⟩,fixed⟩

/-! A typed test of feasibility. The earlier public key is the entire
vector and its proof reveals the openings. This shows consistency of
the conversion assumptions and entails no cryptographic guarantee. -/

namespace IndexKey

def source : Core d where
  PK := Values d
  A := Unit
  S := Unit
  Y := Option (AuthWitness d.F Unit d.R d.L d.N)
  verify key m _ := m = key
  prove := {
    setup := pure ()
    check := fun u _ c y =>
      ∃ w, y = some w ∧ credential d.c (fun key m (_ : Unit) => m = key) u c w
    prove := fun _ _ _ w => pure (some w)
    simulated := pure ()
    simulate := fun _ _ _ => pure none }

abbrev indexed := install d (source d)

def replacement : Core (indexed d) where
  PK := d.PK
  A := d.A
  S := d.S₀
  Y := d.Y₀
  verify := d.verify
  prove := d.core

def exampleAnchor : Anchor (indexed d) (replacement d) where
  fallback := (fun _ => d.dummy,none)
  issue _ _ m _ := (m,())
  justify _ _ _ _ _ := ⟨rfl,fun _ _ h _ _ _ => congrFun h _⟩
  prove _ _ _ w := some w
  checked _ _ _ w cd := ⟨w,rfl,cd⟩

theorem exampleCompatible :
    Compatible (indexed d) (replacement d)
      (convert (indexed d) (replacement d) (exampleAnchor d)) :=
  compatible _ _ (exampleAnchor d)

end IndexKey
end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Relay
