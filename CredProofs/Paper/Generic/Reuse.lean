import CredProofs.Paper.Generic.Edits
import CredProofs.Paper.Generic.Members
import CredProofs.Paper.Generic.Transfer
import CredProofs.Paper.Generic.AppendixA
import CredProofs.Paper.Generic.AppendixD

/-! §VI, tab:changes. The 20 cases are explicit. Proving one case can require
    several separately meaningful claims. No case imports a scheme proof. -/
namespace CredProofs.Paper.Reuse

/-- §VI, tab:changes. Initial composition or one of four edits. -/
def Operation := Option (Bool × Bool)

/-- §VI, tab:changes, initial composition. -/
def Operation.compose : Operation := none
/-- §IV.E, tab:changes, add on existing slots. -/
def Operation.addPredicate : Operation := some (false,false)
/-- §VI.C, tab:changes, replace the credential proof. -/
def Operation.replaceCore : Operation := some (false,true)
/-- §VI.A, tab:changes, substitute one occurrence. -/
def Operation.replacePredicate : Operation := some (true,false)
/-- §VI.A, tab:changes, delete one occurrence. -/
def Operation.removePredicate : Operation := some (true,true)

attribute [match_pattern] Operation.compose Operation.addPredicate Operation.replaceCore
  Operation.replacePredicate Operation.removePredicate

/-- §VI, tab:changes, four independent properties. -/
def Property := Bool × Bool

/-- §IV.A, eq:completeness. -/
def Property.completeness : Property := (false,false)
/-- §IV.B, eq:knowledge. -/
def Property.knowledge : Property := (false,true)
/-- §IV.C, eq:issuance. -/
def Property.issuance : Property := (true,false)
/-- §IV.D, eq:privacy. -/
def Property.privacy : Property := (true,true)

attribute [match_pattern] Property.completeness Property.knowledge Property.issuance Property.privacy

/-- §VI, tab:changes. In particular removal knowledge and issuance apply
    composition with a newly qualified surviving family. No subset theorem. -/
def cell : Operation → Property → Prop
  | .compose, .completeness => Th.complete ∧ Lem.stages
  | .compose, .knowledge => Th.knowledge ∧ Th.openings ∧ Lem.assembly
  | .compose, .issuance => Th.issue
  | .compose, .privacy => Th.directPrivacy
  | .addPredicate, .completeness => EditRule.attachFailure
  | .addPredicate, .knowledge => EditRule.extendKnowledge
  | .addPredicate, .issuance => EditRule.extendIssuance ∧ Lem.extendRecord
  | .addPredicate, .privacy => EditRule.attachPrivacy
  | .replaceCore, .completeness => Transfer.reliability ∧ Cor.fail
  | .replaceCore, .knowledge => EditRule.sameFamily ∧ EditRule.changeKnowledge
  | .replaceCore, .issuance => EditRule.sameFamily ∧ EditRule.changeIssuance
  | .replaceCore, .privacy => Transfer.privacy ∧ Lem.sandwich ∧ Cor.selected
  | .replacePredicate, .completeness => EditRule.removeFailure ∧ EditRule.attachFailure
  | .replacePredicate, .knowledge => EditRule.extendKnowledge
  | .replacePredicate, .issuance => EditRule.extendIssuance ∧ Lem.extendRecord
  | .replacePredicate, .privacy => EditRule.removePrivacy ∧ EditRule.attachPrivacy
  | .removePredicate, .completeness => EditRule.removeFailure
  | .removePredicate, .knowledge => Th.knowledge ∧ Lem.members
  | .removePredicate, .issuance => Th.issue ∧ Lem.members
  | .removePredicate, .privacy => EditRule.removePrivacy

end CredProofs.Paper.Reuse
