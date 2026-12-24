import CredProofs.Foundations.Law

/-! §VII.B, S17. BBS fresh-exponent signer. See Evidence/Provenance.tsv for the source and changes. -/
namespace CredProofs.Schemes.BBS
noncomputable section

variable {F G : Type} [Field F] [DecidableEq F] [Zero G] [DecidableEq G] [SMul F G]

/-- §VII.B, S17, fresh exponent signing, with explicit denominator and numerator guards. -/
def response (base : (Fin 6 → F) → G) (x e : F) (m : Fin 6 → F) : Option (G × F) :=
  if x = 0 ∨ e = 0 ∨ x + e = 0 ∨ base m = 0 then none
  else some ((x+e)⁻¹ • base m,e)

/-- §VII.B, S17, the reporter consumes one signature to obtain the auxiliary pair. -/
def linked [Sub G] (base : (Fin 6 → F) → G) (m : Fin 6 → F) (sig : G × F) : G × G :=
  (sig.1,base m - sig.2 • sig.1)

/-- §VII.B, S17, domain derivation succeeds for every public key at a nonzero secret. -/
def totalDomain {PK D : Type} (publicKey : F → PK) (domain : PK → Option D) : Prop :=
  ∀ x : F, x ≠ 0 → (domain (publicKey x)).isSome

/-- §VII.B, S17, test equality against the pre-switch recovered candidate. -/
def coincidence (m : Fin 6 → F) (beforeSwitch : Option (Fin 6 → F)) : Prop :=
  beforeSwitch = some m

/-- §VII.B, table of the three cores. Only the issuer scores this alternative. -/
def keyException (x e : F) : Prop := x + e = 0

/-- §VII.B, table of the three cores. Use the same signed point as the signer. -/
def generatorRelation (base : (Fin 6 → F) → G) (m : Fin 6 → F) : Prop := base m = 0

/-- §VII.B, S17, one independent full-field exponent per BBS request. -/
def draw (field : Law F) (base : (Fin 6 → F) → G) (x : F) (m : Fin 6 → F) :=
  (fun e => response base x e m) <$> field

end
end CredProofs.Schemes.BBS
