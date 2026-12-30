import CredProofs.Paper.Generic.RequestScope
import CredProofs.Theory.Requests.CR10Scoped
import CredProofs.Theory.Requests.CR10Domain
import CredProofs.Theory.Requests.CR10Review

/-! §§IV.A, IV.D and IV.E. Register the reviewed corollaries at their exact
paper propositions. The two regression modules are included for replay. -/
namespace CredProofs.Proved.Requests

theorem stagesOnRequests : Paper.Requests.stagesOnRequests :=
  @Theory.Review.stagesOnRequests

theorem membersCompleteOnRequests : Paper.Requests.membersCompleteOnRequests :=
  @Theory.Review.membersCompleteOnRequests

theorem suiteOnRequests : Paper.Requests.suiteOnRequests :=
  @Theory.Review.suiteOnRequests

theorem directSuiteOnRequests : Paper.Requests.directSuiteOnRequests :=
  @Theory.Review.directSuiteOnRequests

theorem directOnRequests : Paper.Requests.directOnRequests :=
  @Theory.Review.directOnRequests

theorem reliableOnRequests : Paper.Requests.reliableOnRequests :=
  @Theory.Review.reliableOnRequests

theorem accurateOnRequests : Paper.Requests.accurateOnRequests :=
  @Theory.Review.accurateOnRequests

end CredProofs.Proved.Requests
