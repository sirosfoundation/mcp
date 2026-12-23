import CredProofs.Foundations.Law

/-! §VII and Appendices B–D. These expressions define paper targets.
    No concrete experiment or theorem follows just from a budget. -/
namespace CredProofs.Schemes
noncomputable section

/-- §VII.C–D, tab:three-cores. The last row grants additional capabilities. -/
abbrev Profile := Bool × Bool

/-- §VII.C, public PS. -/
def Profile.ps : Profile := (false,false)
/-- §VII.C, fresh-exponent BBS. -/
def Profile.bbs : Profile := (false,true)
/-- §VII.D, keyed single-credential service. -/
def Profile.keyed : Profile := (true,false)
/-- §VII.D, keyed multi-credential service with typed verification. -/
def Profile.multiple : Profile := (true,true)

attribute [match_pattern] Profile.ps Profile.bbs Profile.keyed Profile.multiple

/-- §VII.C–D, table parameters. The corruption cap counts credentials in
    the multi-credential row and first disclosures in the other rows. -/
structure Counts where
  direct : Nat
  corrupt : Nat
  reads : Nat
  shows : Nat
  verify : Nat
  post : Nat

namespace Profile
variable (p : Profile) (b : Counts)

/-- §VII.C–D, maximum growth of the table per funded show. -/
def growth : Nat :=
  match p with
  | .ps | .bbs => 3
  | .keyed | .multiple => 4

/-- §VII.D, typed pre-challenge verification reads remain even on rejection. -/
def prior : Nat :=
  match p with
  | .multiple => b.reads + 4*b.verify
  | _ => b.reads

/-- §VII.C–D, tab:three-cores, size before the final verifier nonce. -/
def cells : Nat := p.prior b + p.growth*b.shows

/-- §VII.C–D, tab:three-cores, first contact across the completed prior shows. -/
def exposure (r : Nat) : Cost :=
  ((b.shows * p.prior b + p.growth * Nat.choose b.shows 2 : Nat) : Cost) / r

/-- §VII.C–D, tab:three-cores, ordinary signing client allowance. -/
def signing : Nat :=
  b.direct + b.corrupt + match p with
  | .bbs => 1
  | _ => 0

/-- §VII.C–D, only one profile has a pre-challenge verification client. -/
def checks : Nat := match p with
  | .multiple => b.verify
  | _ => 0

/-- §V.B and §VII.D, verifier plus any additional challenge collection reads. -/
def extra : Nat := match p with
  | .ps | .bbs => 3
  | .keyed | .multiple => 8

/-- §VII.C–D, tab:three-cores, expected complete post-nonce executions. -/
def executions : Nat := b.post + p.extra + 1

/-- §VII.C–D, prior-nonce charge uses the address union for keyed proofs. -/
def anticipated : Nat := match p with
  | .ps | .bbs => 3
  | .keyed | .multiple => 1

/-- §VII.C–D, the BBS sample and signing-refusal allowances are separate from contact. -/
def supply (r : Nat) : Cost := match p with
  | .ps => 0
  | .bbs => (3 + 2 * (b.corrupt : Cost)) / r
  | .keyed | .multiple => (b.corrupt : Cost) / r

/-- §VII.C–D, eq:interleaved-main. Residuals are inputs to this expression.
    They still need a separate definition of each tested event and its law. -/
def total (r n : Nat) (κ residual contact : Cost) : Cost :=
  ((p.anticipated * p.cells b : Nat) : Cost) / n +
    ((b.post + p.extra : Nat) : Cost) * κ + residual + contact + p.supply b r

end Profile

/-- §VII.B, eq:tagged-reuse. Count occupied addresses before blinding. -/
def heldFee (r relevant : Nat) : Cost := (relevant : Cost) / r + ((2 : Cost)^250)⁻¹

/-- §B.B–C, joint success target counts signing, holder, commitments and optional mask. -/
def keyedRate (r commitments : Nat) (mask : Bool) : Cost :=
  (1 - (r : Cost)⁻¹)^(commitments + 2 + if mask then 1 else 0)

end
end CredProofs.Schemes
