import Spec.Credential.Issuance

namespace Proofs
open Spec OracleComp OracleSpec ENNReal
variable {a : Issuance} {g : Game} {ε : ℝ≥0∞} {s : ℕ}

theorem attribution (ok : a.Accounting) (e : a.Reader) (h : a.readerLoss e ≤ ε)
    (cap : a.calls s) : a.Logged ε s e := by
  obtain ⟨orig,sub,split,fee,count⟩ := ok e
  refine ⟨orig,h,?_,?_,count s cap⟩
  · rw [Issuance.win,← orig.prEvent_eq,prEvent_map]
    exact prEvent_mono _ _ _ sub
  · rw [fee]
    refine le_trans ?_ (add_le_add h le_rfl)
    exact (prEvent_mono_of_support _ _ _ split).trans (prEvent_or_le _ _ _)

theorem fromPrefix {p : PrefixClient g a} (ok : a.Accounting) (law : p.Faithful)
    (cert : g.Returns p.client ε) (cap : a.calls s) : p.Logged ε s := by
  obtain ⟨r,permitted,loss⟩ := cert
  exact ⟨r,permitted,attribution ok _ ((law r).trans_le loss) cap⟩
end Proofs
