import CredProofs.Primitives.Oracle
import CredProofs.Foundations.Independent

/-! §Appendix D, S22. Fuller keyed observation. See Evidence/Provenance.tsv for the source and changes. -/
namespace CredProofs.Schemes.FullReport
open CredProofs.Primitives
noncomputable section

variable {A B W P Q Front Name Packet : Type}

/-- §Appendix D, S22, prepared front and both component results, including refusals. -/
structure Record (A B W P Q Front : Type) where
  prepared : Front
  prefixResult : Option P × Table A W
  pmResult : Option Q × Table B W

/-- §Appendix D, S22, second lookup only on a successful prefix. -/
def display (initialPm : Table B W)
    (first : Law (Front × Option P × Table A W))
    (last : Front → Law (Option Q × Table B W)) :
    Law (Record A B W P Q Front) := do
  let (f,y) ← first
  if y.1.isSome then return ⟨f,y,← last f⟩
  return ⟨f,y,none,initialPm⟩

/-- §Appendix D, S22, joint packet only if both components returned. -/
def report (nym : Name) (pack : Name → P → Q → Table A W → Table B W → Packet)
    (check : Packet → Bool) (z : Record A B W P Q Front) :=
  let v := do
    let p ← z.prefixResult.1
    let q ← z.pmResult.1
    some (pack nym p q z.prefixResult.2 z.pmResult.2)
  (z,nym,v,v.map check)

/-- §Appendix D, S22, single draw of randomized signature points, blinded holder and commitments. -/
def publicPoints {F G : Type} [Field F] [AddCommGroup G] [Module F G] (n : Nat)
    (field : Law F) (unit : Law Fˣ) (I X H Y : G) := do
  let ρ ← independent n (X := fun _ => F) (fun _ => field)
  let shift ← field
  let d ← unit
  let a ← unit
  return ((a : F) • I,(a : F) • X,(d : F) • I,shift • H,fun i => ρ i • Y)

/-- §Appendix D, S22, public reconstruction at fixed pseudonym and universally fresh addresses. -/
def publicView (nym : Name) (pack : Name → P → Q → Table A W → Table B W → Packet)
    (pmStart : Table B W) (firstSim : Law (Front × Option P × Table A W))
    (pmSim : Front → Law (Option Q × Table B W)) :=
  report nym pack (fun _ => true) <$> display pmStart firstSim pmSim

/-- §Appendix D, S22, comparison at the same two initial caches. -/
def sameAt {X : Type} (left right : Table A W → Table B W → Law X)
    (t : Table A W) (u : Table B W) := sameLaw (left t u) (right t u)

end
end CredProofs.Schemes.FullReport
