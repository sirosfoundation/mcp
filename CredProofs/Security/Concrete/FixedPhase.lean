import CredProofs.Schemes.Installation

/-! App. D. Sampling post-nonce trials at a fixed prefix preserves both key and ledger. -/
namespace CredProofs.Security.Concrete.FixedPhase
open OracleComp ENNReal Schemes Primitives

open Model

theorem retained {A W : Type} {o : Oracle A W} (r : Replay A W o)
    (h : Phase A W r.Issuer r.State r.Row) (sh : W → Law (List W)) (z : r.Trial)
    (hz : possible (({r with first := pure h} : Replay A W o).trials sh) z) :
    z.1.1.1 = h := by
  simp only [possible,Replay.trials,Replay.contexts,pure_bind,mem_support_bind_iff,
    mem_support_pure_iff] at hz
  obtain ⟨_,⟨_,_,_,_,rfl⟩,_,_,_,_,rfl⟩ := hz
  rfl

end CredProofs.Security.Concrete.FixedPhase
