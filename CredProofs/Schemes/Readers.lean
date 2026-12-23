import CredProofs.Model.Partners
import CredProofs.Schemes.Separate
import CredProofs.Schemes.Transcripts

/-! §VII.A, Appendix C. Compatible pairs and credential readers. See Evidence/Provenance.tsv for the source and changes. -/
namespace CredProofs.Schemes.Readers
open CredProofs.Primitives
noncomputable section

open CredProofs.Model
variable {A W F : Type} {o : Oracle A W}

/-- §VII.A, Appendix C, Compatible pairs and credential readers · Role. -/
abbrev Role := Fin 3

/-- §VII.A, Appendix C, role order for a credential and DATE, with the optional ordered pseudonym. -/
def order (pm : Bool) : List Role :=
  if pm then [0,1,2] else [0,1]

/-- §VII.A, Appendix C, the returned word must be the cached word even when two words decode to one scalar. -/
def agrees (decode : W → F) (submitted cached : W) (challenge : F) : Prop :=
  submitted = cached ∧ decode cached = challenge

/-- §VII.A, Appendix C, Compatible pairs and credential readers · compatible. -/
def compatible (decode : W → F) (u v : W) : Prop := decode u ≠ decode v

/-- §VII.A, Appendix C, Compatible pairs and credential readers · collision. -/
def collision {Raw : Type} (enc : Raw → F) (u v : Raw) : Prop :=
  u ≠ v ∧ enc u = enc v

/-- §VII.A, Appendix C, the assembled return refers to the original packet. -/
def originalReport (r : Replay A W o) (read : r.Reader) (s : r.Trial) :
    r.Issuer × r.Nonce × r.Packet × Option r.Evidence :=
  let x := s.1.1
  let y := s.1.2
  let part := fun i => do
    let a ← y.2.2 (r.address y.1 i)
    let z ← (s.2 i).1
    let b ← z.2.2 (r.address z.1 i)
    read.localRead i (r.transcript y.1 i) a (r.transcript z.1 i) b
  (x.1.issuer,x.2.1,y.1,read.assemble x.1.issuer x.2.1 y.1 part)

/-- §VII.A, Appendix C, Compatible pairs and credential readers · experiment. -/
def experiment (r : Replay A W o) (read : r.Reader) (shuffle : W → Law (List W)) :=
  (fun t => (t.1,originalReport r read t,r.executions t)) <$> r.trials shuffle

variable {F G A W : Type} [Field F] [AddCommGroup G] [Module F G] {L N : Nat}

/-- §VII.A, Appendix C, Compatible pairs and credential readers · keys. -/
def keys (holder validity date : A) := [holder,validity,date]

/-- §VII.A, Appendix C, collect and re-read on the same table. -/
def collect (o : Oracle A W) (t : Table A W) (addresses : List A) := do
  let (words,u) ← Wallet.visit o t addresses
  let (checked,v) ← Wallet.visit o u addresses
  return (words,checked,v)

/-- §VII.A, Appendix C, Compatible pairs and credential readers · diff. -/
def diff {V : Type} [AddCommGroup V] [Module F V] (p q : F × V) : V :=
  (p.1-q.1)⁻¹ • (p.2-q.2)

/-- §VII.A, Appendix C, Compatible pairs and credential readers · Secrets. -/
abbrev Secrets (F : Type) (L N : Nat) := F × F × F × F × (Fin L → F) × (Fin N → F)

/-- §VII.A, Appendix C, Compatible pairs and credential readers · Readout. -/
abbrev Readout (F G : Type) (L N : Nat) :=
  -- Authenticated tag with witnesses, issuer scalar, or zero numerator.
  (G × F × F × (Fin L → F) × (Fin N → F)) ⊕ F ⊕ (F × (Fin L → F))

/-- §VII.A, Appendix C, take the holder difference separately and keep the issuer and identity alternatives. -/
def readCore [DecidableEq F] (a : G) (u v : F × F)
    (p q : F × Secrets F L N) : Readout F G L N :=
  let (e,b,c,shift,m,ρ) := diff p q
  let h := diff u v - shift
  if b = 0 then .inr (.inl (-e))
  else if c = 0 then .inr (.inr (h,m))
  else .inl ((c/b) • a,e,h,m,ρ)

/-- §VII.A, Appendix C, strategy chosen on the public image of the sampled key only. -/
def sampled {K Public State Out : Type} (keysLaw : Law K) (publish : K → Public)
    (strategy : Public → State) (run : K → State → Law Out) : Law (K × Out) := do
  let x ← keysLaw
  return (x,← run x (strategy (publish x)))

variable {A W Z : Type}
/-- §VII.A, Appendix C, pseudonym first in the typed collection pass. -/
def allKeys (pm holder validity date : A) := pm :: keys holder validity date

/-- §VII.A, Appendix C, Compatible pairs and credential readers · readTwice. -/
def readTwice (o : Oracle A W) (t : Table A W) (pm holder validity date : A) :=
  collect o t (allKeys pm holder validity date)

/-- §VII.A, Appendix C, Compatible pairs and credential readers · admitted. -/
def admitted {Raw F H : Type} {L k : Nat} [Zero F]
    (policy : (Fin L → Raw) → H → Prop) (encode : Raw → F) (atSeed : Fin k → Fin L) :
    Prop := ∀ m h, policy m h → ∀ i, encode (m (atSeed i)) ≠ 0

/-- §VII.A, Appendix C, Compatible pairs and credential readers · sameRecord. -/
def sameRecord {G V : Type} (log : List (G × V)) (point : G) (vector : V) :=
  (point,vector) ∈ log

end
end CredProofs.Schemes.Readers
