import CredProofs.Primitives.Oracle
import CredProofs.Foundations.Independent

/-! App. E, S22. Fuller keyed observation. See Evidence/Provenance.tsv for the source and changes. App. E (privacy), annexes/privacy.tex. -/
namespace CredProofs.Schemes.FullReport
open CredProofs.Primitives
noncomputable section

variable {A B W P Q Front Name Packet : Type}

/-- App. E, S22, prepared front and both component results, including refusals. -/
structure Record (A B W P Q Front : Type) where
  prepared : Front
  prefixResult : Option P × Table A W
  pmResult : Option Q × Table B W

/-- App. E, S22, second lookup only on a successful prefix. -/
def display (initialPm : Table B W)
    (first : Law (Front × Option P × Table A W))
    (last : Front → Law (Option Q × Table B W)) :
    Law (Record A B W P Q Front) := do
  let (f,y) ← first
  if y.1.isSome then return ⟨f,y,← last f⟩
  return ⟨f,y,none,initialPm⟩

/-- App. E, S22, joint packet only if both components returned. -/
def report (nym : Name) (pack : Name → P → Q → Table A W → Table B W → Packet)
    (check : Packet → Bool) (z : Record A B W P Q Front) :=
  let v := do
    let p ← z.prefixResult.1
    let q ← z.pmResult.1
    some (pack nym p q z.prefixResult.2 z.pmResult.2)
  (z,nym,v,v.map check)

end
end CredProofs.Schemes.FullReport
