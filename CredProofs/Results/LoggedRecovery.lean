import CredProofs.Results.Requests
import CredProofs.Paper.Generic.LoggedRecovery
import CredProofs.Theory.Attribution.CR10AttributionTransfer

/-! §§IV.C and IV.E. Exact proposition registrations for the attribution supplement. -/
namespace CredProofs.Proved.Logged

theorem separation : Paper.Logged.separation :=
  @LogReview.Example.separation

theorem logged_bounds : Paper.Logged.logged_bounds :=
  @LogReview.logged_bounds

theorem unique_of_full_coverage : Paper.Logged.unique_of_full_coverage :=
  @LogReview.unique_of_full_coverage

theorem loggedViaUniqueVector : Paper.Logged.loggedViaUniqueVector :=
  @LogReview.loggedViaUniqueVector

end CredProofs.Proved.Logged
