import CredProofs.Schemes.Residuals
import CredProofs.Schemes.Relations
import CredProofs.Schemes.Supply
import CredProofs.Schemes.Allowances

/-! §VII.C–D, Appendix C.E. A registration fixes the message and
    report decoders, groups and public-key encoding before the key
    draw. The issuer scalar is never a parameter of these decoders. -/
namespace CredProofs.Schemes
noncomputable section

/-- §VII.C–D, the three credential relations. A public key can be
    embedded in a larger fixed context via its public image only. -/
inductive Provider (K I Row Out : Type) where
  | ps {F G H D : Type} [Field F] [AddCommGroup G] [Module F G]
      [AddCommGroup H] [Module F H]
      (sk : K → Fˣ × (Fin 6 → Fˣ)) (base : H) (pair : G → H → D)
      (publicKey : H × (Fin 6 → H) → I) (vec : Row → Fin 6 → F)
      (read : Out → Row × (G × G))
  | bbs {F G H D : Type} [Field F] [AddCommGroup G] [Module F G]
      [AddCommGroup H] [Module F H]
      (sk : K → Fˣ) (base : H) (pair : G → H → D)
      (numerator : H → (Fin 6 → F) → G) (publicKey : H → I)
      (vec : Row → Fin 6 → F) (read : Out → Row × (G × F))
  | sharp {F G : Type} [Field F] [AddCommGroup G] [Module F G]
      (sk : K → Fˣ) (issuerBase holderBase B : G) (Y : Fin 6 → G) (g b : G)
      (publicKey : G → I) (row : Row → G × (Fin 6 → F)) (read : Out → Residuals.Returned F G)

namespace Provider
variable {K I Row Out : Type} (rule : Provider K I Row Out)

/-- §VII.C–D, a uniform key on the appropriate nonzero key space.
    The chosen public encoding and the record decoder are fixed. -/
def fits (p : Profile) : Prop :=
  match rule with
  | @Provider.ps _ _ _ _ _ _ _ _ _ _ _ _ _ sk _ _ _ _ _ => p = .ps ∧ Function.Bijective sk
  | @Provider.bbs _ _ _ _ _ _ _ _ _ _ _ _ _ sk _ _ _ _ _ _ => p = .bbs ∧ Function.Bijective sk
  | @Provider.sharp _ _ _ _ _ _ _ _ _ sk U H _ _ _ b _ row _ =>
    (p = .keyed ∨ p = .multiple) ∧ Function.Bijective sk ∧ U ≠ H ∧ U ≠ 0 ∧ H ≠ 0 ∧ b ≠ 0 ∧
      Function.Injective row

/-- §VII.C–D, the sole key image available to the controller, simulator,
    auxiliary request sampler, post-nonce strategy and reporter. -/
def publish (k : K) : I :=
  match rule with
  | @Provider.ps _ _ _ _ _ _ _ _ _ _ _ _ _ sk h _ enc _ _ => enc (Relations.psKey h ((sk k).1.val,fun i => ((sk k).2 i).val))
  | @Provider.bbs _ _ _ _ _ _ _ _ _ _ _ _ _ sk h _ _ enc _ _ => enc (Relations.bbsKey h (sk k))
  | @Provider.sharp _ _ _ _ _ _ _ _ _ sk U _ _ _ _ _ enc _ _ => enc (Relations.sharpKey U (sk k))

/-- §C.E, coincidence is tested on the encoded vector, before adding the
    supplemental BBS row. No such row occurs in the other two profiles. -/
def coincides (out : Out) (m : Row) : Prop :=
  match rule with
  | @Provider.bbs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ vec read => BBS.coincidence (vec m) (some (vec (read out).1))
  | _ => False

/-- §VII.C–D, public signing forgery or the five keyed alternatives.
    Public freshness uses encoded-vector equality on successful rows. -/
def tests (k : K) (log : List Row) (out : Out) : Fin 5 → Prop :=
  match rule with
  | @Provider.ps _ _ _ _ _ _ _ _ _ _ _ _ _ sk h pair _ vec read =>
    let pk := Relations.psKey h ((sk k).1.val,fun i => ((sk k).2 i).val)
    let (m,sig) := read out
    ![Relations.psCheck pair h pk (vec m) sig ∧ vec m ∉ log.map vec,False,False,False,False]
  | @Provider.bbs _ _ _ _ _ _ _ _ _ _ _ _ _ sk h pair num _ vec read =>
    let pk := Relations.bbsKey h (sk k)
    let (m,sig) := read out
    ![Relations.bbsCheck pair h pk (num pk) (vec m) sig ∧ vec m ∉ log.map vec,
      False,False,False,False]
  | @Provider.sharp _ _ _ _ _ _ _ _ _ sk U H B Y g b _ row read =>
    Residuals.tests U H (Relations.sharpKey U (sk k)) B Y g b
      (sk k).val (log.map row) (read out)

/-- §VII.D, keyed scoring tests share a single report, key and ledger. -/
def win (k : K) (log : List Row) (out : Out) : Prop :=
  Residuals.bundled (rule.tests k log out)

end Provider
end
end CredProofs.Schemes
