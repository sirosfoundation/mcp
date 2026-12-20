-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import Socket.Credential.OracleImage

/-! # Two adaptive clients on separate parts of one logical table

The common input and initial table are fixed first. A client may use
private coins and depend on every reply in its own part. The other
client has no access to those coins or that transcript. -/

namespace Socket.Credential.OracleImage
open OracleComp OracleSpec

variable {A B H R α β γ : Type} [DecidableEq H] [DecidableEq A] [SampleableType R]
  (f : A → H) (g : B → H)

theorem one_bind (hf : Function.Injective f) (sep : ∀ a b, f a ≠ g b)
    (σ : Cache H R) (i : (unifSpec + (A →ₒ R)).Domain)
    (k : (unifSpec + (A →ₒ R)).Range i → Cache A R → Cache B R → ProbComp γ) :
    ((simulateQ roImpl (translate f i)).run σ >>= fun z =>
      k z.1 (project f z.2) (project g z.2)) =
     ((roImpl i).run (project f σ) >>= fun z => k z.1 z.2 (project g σ)) := by
  rcases i with c | a
  · simp [translate,roImpl,StateT.run,StateT.lift]
  · simp only [translate,simulateQ_spec_query,roImpl]
    have cell : project f σ a = σ (f a) := rfl
    cases hc : σ (f a) <;>
      simp only [roStep,StateT.run_bind,StateT.run_get,pure_bind,cell,hc,StateT.run_pure,
        StateT.run_lift,StateT.run_modify,bind_assoc,write f hf,
        outside g σ (f a) _ (fun b => (sep a b).symm)]

theorem run_bind (hf : Function.Injective f) (sep : ∀ a b, f a ≠ g b)
    (σ : Cache H R) (P : OracleComp (unifSpec + (A →ₒ R)) α)
    (k : α → Cache A R → Cache B R → ProbComp γ) :
    ((simulateQ roImpl (simulateQ (translate f) P)).run σ >>= fun z =>
      k z.1 (project f z.2) (project g z.2)) =
     ((simulateQ roImpl P).run (project f σ) >>= fun z => k z.1 z.2 (project g σ)) := by
  induction P using OracleComp.inductionOn generalizing σ with
  | pure x => simp
  | query_bind i h ih =>
    simp only [simulateQ_bind,simulateQ_spec_query,StateT.run_bind,bind_assoc]
    refine Eq.trans (bind_congr (fun z => ih z.1 z.2)) ?_
    exact one_bind f g hf sep σ i (fun x c d =>
       (simulateQ roImpl (h x)).run c >>= fun z => k z.1 z.2 d)

variable [DecidableEq B]

theorem two_runs (hf : Function.Injective f) (hg : Function.Injective g)
    (sep : ∀ a b, f a ≠ g b) (σ : Cache H R)
    (P : OracleComp (unifSpec + (A →ₒ R)) α)
    (Q : OracleComp (unifSpec + (B →ₒ R)) β) :
    ((simulateQ roImpl (simulateQ (translate f) P)).run σ >>= fun z =>
       (simulateQ roImpl (simulateQ (translate g) Q)).run z.2 >>= fun w =>
        pure ((z.1,project f w.2),(w.1,project g w.2))) =
     ((simulateQ roImpl P).run (project f σ) >>= fun p =>
       (simulateQ roImpl Q).run (project g σ) >>= fun q => pure (p,q)) := by
  refine Eq.trans (bind_congr (fun z => run_bind g f hg (fun b a => (sep a b).symm) z.2 Q
    (fun y d c => pure ((z.1,c),(y,d))))) ?_
  exact run_bind f g hf sep σ P
    (fun x c d => (simulateQ roImpl Q).run d >>= fun w => pure ((x,c),(w.1,w.2)))

end Socket.Credential.OracleImage
