import Socket.Credential.FamilyHolder
import Socket.Credential.FamilyOnline
import Socket.Credential.MixedInstallation
import Batteries.Tactic.Alias

/-! # VI.C · Recovering an accepted original

Follow the original submission through the projected verifier, compatible evidence
and recovery. Compare the public game with its keyed counterpart. A verifier
decision alone does not determine the full transcript distribution or its cost.
-/

namespace Paper.Models.Replay

/-- Use alignment to transport an acceptance test.

I032 · Lib/Socket/Credential/MixedInstallation.lean, line 32. -/
alias acceptance := Socket.Credential.Mixed.install

/-- Read the successful issuance conclusion with the public authentication interface.

I226 · Lib/Socket/Credential/FamilyOnline.lean, line 39. -/
alias publicIssuer := Socket.Credential.Blocks.online

/-- Inspect where the keyed installation ties holder and vector to one record.

I225 · Lib/Socket/Credential/FamilyHolder.lean, line 23. -/
alias holderAndRecord := Socket.Credential.Blocks.issuedForHolder

end Paper.Models.Replay
