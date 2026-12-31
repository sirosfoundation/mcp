import CredProofs.Foundations.Law

/-! §VII and Appendices B–D. These expressions define paper targets.
    No concrete experiment or theorem follows just from a budget. App. C (cores), annexes/cores.tex. -/
namespace CredProofs.Schemes
noncomputable section

/-- §VII. Registration labels retained to keep the provider statements unchanged. -/
abbrev Profile := Bool × Bool

/-- §VII.B, public PS. -/
def Profile.ps : Profile := (false,false)
/-- §VII.B, fresh-exponent BBS. -/
def Profile.bbs : Profile := (false,true)
/-- §VII.C, keyed single-credential service. -/
def Profile.keyed : Profile := (true,false)
/-- §VII. An additional label in the original keyed provider interface. No controller is included. -/
def Profile.multiple : Profile := (true,true)

attribute [match_pattern] Profile.ps Profile.bbs Profile.keyed Profile.multiple

/-- §VII.A, eq:tagged-reuse. Count occupied addresses before blinding. -/
def heldFee (r relevant : Nat) : Cost := (relevant : Cost) / r + ((2 : Cost)^250)⁻¹

/-- App. C.B–C, joint success target counts signing, holder, commitments and optional mask. -/
def keyedRate (r commitments : Nat) (mask : Bool) : Cost :=
  (1 - (r : Cost)⁻¹)^(commitments + 2 + if mask then 1 else 0)

end
end CredProofs.Schemes
