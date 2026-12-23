import CredProofs.Foundations.Law

/-! §III.A. Scalar encoding precedes authentication at this layer. -/
namespace CredProofs.Primitives

/-- §III.A, eq:core. The public issuer descriptor I and the verifier's key
    are separate. The scheme fixes key and state generation and the stateful
    signing law before any §IV.C wallet is chosen. The signer may refuse.
    A qualifying record can carry an additional holder identifier. -/
structure Authentication (M I : Type) (L : Nat) where
  Key : Type
  Credential : Type
  Record : Type
  registered : I → Key → Prop
  auth : Key → (Fin L → M) → Credential → Prop
  State : Type
  generate : Law (I × State)
  sign : I → State → (Fin L → M) → Law (Option Credential × State)
  matchRecord : I → Record → (Fin L → M) → Credential → Prop

/-- §III.B, eq:predicate. The input order is significant even on shared slots. -/
structure Predicate (M Context : Type) (L : Nat) where
  arity : Nat
  Input : Type
  Auxiliary : Type
  supported : (Fin arity → Fin L) → Input → Context → Prop
  holds : (Fin arity → Fin L) → Input → (Fin arity → M) → Auxiliary → Prop

end CredProofs.Primitives
