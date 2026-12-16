-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DateTransferredChoice
import DeviceBinding.PSDateStandalone

/-! # Concrete dependency regression for direct PS plus DATE

Run as a standalone Lean script in the DeviceBinding package. The walk
visits the constants in each declaration's type and body, including
proof terms. No stop nodes or filtered edges. Imported declarations
not used by a root do not count as dependencies. This is a syntactic
regression on a fixed Lean build. The interpretation of the enumerated
shared primitives is a source review. It does not check source edits
which preserve all the names and dependencies tested here. -/

open Lean Elab Command
open DeviceBinding

private partial def walk (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  let some c := env.find? n | return
  for x in c.getUsedConstantsAsSet do walk env x

private def ps2 := [``DateComparison.ByIssuer.recovery, ``DateComparison.ByIssuer.actual,
  ``DateComparison.ByIssuer.exact_view, ``DateComparison.ByIssuer.retained,
  ``DateComparison.ps_rebuilt_stable, ``DateComparison.ps_rebuilt_decision,
  ``PSDate.Config.rebuilt_privacy, ``PSDate.Config.recovery, ``PSDate.Config.issued_privacy,
  ``PSDate.Config.honestAccepts, ``PSDate.Config.issuedStart, ``PSDate.Config.signer_correct,
  ``PSDate.Standalone.pack_injective, ``PSDate.Standalone.context_injective,
  ``PSDate.Standalone.different, ``PSDate.Standalone.admission,
  ``PSDate.Standalone.live, ``PSDate.Standalone.recovery, ``PSDate.Standalone.prior,
  ``PSDate.Standalone.exact_view, ``PSDate.Standalone.same_observation,
  ``PSDate.DirectCache.issuedPrefix, ``PSDate.DirectCache.issued, ``PSDate.DirectCache.empty,
  ``PSDate.DirectCache.stable, ``PSDate.DirectCache.privacy, ``PSDate.DirectCache.replayPrivacy]

private def origin (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | none => .anonymous
  | some i => env.header.moduleNames[i.toNat]!

/-- Pinned names after source review. Generated auxiliaries included. -/
private def shared : List String := [
  "DeviceBinding.AcceptedPresentation DeviceBinding.AcceptedTranscript.frameBbsPointWords",
  "DeviceBinding.BbsDateBlind DeviceBinding.BbsDate.Config.Single.Coins",
  "DeviceBinding.BbsDateCell DeviceBinding.BbsDate.Config.Single.one_coordinate",
  "DeviceBinding.BbsDatePair DeviceBinding.BbsDate.Decorated",
  "DeviceBinding.BbsDatePair DeviceBinding.BbsDate.ell",
  "DeviceBinding.BbsDatePair DeviceBinding.BbsDate.slot_bound",
  "DeviceBinding.BbsDatePair DeviceBinding.BbsDate.slot_bound._simp_1_1",
  "DeviceBinding.BbsDatePair DeviceBinding.BbsDate.slot_bound._simp_1_2",
  "DeviceBinding.BbsDatePair DeviceBinding.BbsDate.slot_bound._simp_1_3",
  "DeviceBinding.MixedChallenge DeviceBinding.bbsScalarOrder",
  "DeviceBinding.MixedChallenge DeviceBinding.bbsScalarView",
  "Socket.Proofs.Priv.BbsDateAdmissibleInterval Socket.BbsDate.Profile.intervalBases",
  "Socket.Proofs.Priv.BbsDateAdmissibleInterval Socket.BbsDate.Profile.intervalBases_last_nonzero",
  "Socket.Proofs.Priv.BbsDateAdmissibleInterval Socket.BbsDate.Profile.intervalBases_weighted",
  "Socket.Proofs.Priv.BbsDateAdmissibleInterval Socket.BbsDate.Profile.intervalDigits",
  "Socket.Proofs.Priv.BbsDateAdmissibleInterval Socket.BbsDate.Profile.intervalDigits_weighted",
  "Socket.Proofs.Priv.BbsDateAdmissibleInterval Socket.BbsDate.Profile.intervalDigits_weighted._proof_1_1",
  "Socket.Proofs.Priv.BbsDateAdmissibleInterval Socket.BbsDate.Profile.intervalDigits_weighted._proof_1_2",
  "Socket.Proofs.Priv.BbsDateAdmissibleInterval Socket.BbsDate.Profile.intervalDigits_weighted._proof_1_3",
  "Socket.Proofs.Priv.BbsDateAdmissibleInterval Socket.BbsDate.Profile.intervalLast",
  "Socket.Proofs.Priv.BbsDateAdmissibleInterval Socket.BbsDate.Profile.intervalLastWeight",
  "Socket.Proofs.Priv.BbsDateAdmissibleInterval Socket.BbsDate.Profile.intervalLastWeight_le_width",
  "Socket.Proofs.Priv.BbsDateAdmissibleInterval Socket.BbsDate.Profile.intervalLastWeight_le_width._proof_1_1",
  "Socket.Proofs.Priv.BbsDateAdmissibleInterval Socket.BbsDate.Profile.intervalLastWeight_pos",
  "Socket.Proofs.Priv.BbsDateAdmissibleInterval Socket.BbsDate.Profile.intervalRemaining",
  "Socket.Proofs.Priv.BbsDateAdmissibleInterval Socket.BbsDate.Profile.intervalWeight_castSucc",
  "Socket.Proofs.Priv.BbsDateAdmissibleInterval Socket.BbsDate.Profile.intervalWeight_last",
  "Socket.Proofs.Priv.BbsDateAdmissibleInterval Socket.BbsDate.Profile.intervalWeights",
  "Socket.Proofs.Priv.BbsDateAdmissibleInterval Socket.BbsDate.Profile.intervalWeights_toList",
  "Socket.Proofs.Priv.BbsDateAdmissibleInterval _private.Socket.Proofs.Priv.BbsDateAdmissibleInterval.0.Socket.BbsDate.Profile.binaryValue",
  "Socket.Proofs.Priv.BbsDateAdmissibleInterval _private.Socket.Proofs.Priv.BbsDateAdmissibleInterval.0.Socket.BbsDate.Profile.binaryValue._proof_1_1",
  "Socket.Proofs.Priv.BbsDateAdmissibleInterval _private.Socket.Proofs.Priv.BbsDateAdmissibleInterval.0.Socket.BbsDate.Profile.binaryValue._proof_1_2",
  "Socket.Proofs.Priv.BbsDateAdmissibleInterval _private.Socket.Proofs.Priv.BbsDateAdmissibleInterval.0.Socket.BbsDate.Profile.cutoff_le_width",
  "Socket.Proofs.Priv.BbsDateAdmissibleInterval _private.Socket.Proofs.Priv.BbsDateAdmissibleInterval.0.Socket.BbsDate.Profile.cutoff_le_width._proof_1_1",
  "Socket.Proofs.Priv.BbsDateAdmissibleInterval _private.Socket.Proofs.Priv.BbsDateAdmissibleInterval.0.Socket.BbsDate.Profile.width_lt_twice_cutoff",
  "Socket.Proofs.Priv.BbsDateAdmissibleInterval _private.Socket.Proofs.Priv.BbsDateAdmissibleInterval.0.Socket.BbsDate.Profile.width_lt_twice_cutoff._proof_1_1"]

/-- All reached modules in the two first-party packages, including
modules which also define unused BBS-specific security arguments. -/
private def modules : List String := [
  "DeviceBinding.AcceptedBlsPoints",
  "DeviceBinding.AcceptedPresentation",
  "DeviceBinding.AcceptedTranscript",
  "DeviceBinding.BbsDateBlind",
  "DeviceBinding.BbsDateCell",
  "DeviceBinding.BbsDatePair",
  "DeviceBinding.BlsBasePrime",
  "DeviceBinding.CanonicalFourSlot",
  "DeviceBinding.ChallengeBound",
  "DeviceBinding.Challenges",
  "DeviceBinding.DateAttribution",
  "DeviceBinding.DateObserved",
  "DeviceBinding.DatePreparation",
  "DeviceBinding.DatePreparedPS",
  "DeviceBinding.DateRangePair",
  "DeviceBinding.DateRangePort",
  "DeviceBinding.DateRecomputedPS",
  "DeviceBinding.DateRecord",
  "DeviceBinding.DateReplay",
  "DeviceBinding.DateSelectedClient",
  "DeviceBinding.DateSelectedPS",
  "DeviceBinding.DateSelectedView",
  "DeviceBinding.FourWalletIssuer",
  "DeviceBinding.G2DateSlot",
  "DeviceBinding.G2ScalarSlots",
  "DeviceBinding.MixedChallenge",
  "DeviceBinding.PSDateClient",
  "DeviceBinding.PSDateDirectCache",
  "DeviceBinding.PSDateHit",
  "DeviceBinding.PSDateIssuerPrivacy",
  "DeviceBinding.PSDateIssuerView",
  "DeviceBinding.PSDateOriginal",
  "DeviceBinding.PSDatePorts",
  "DeviceBinding.PSDatePrior",
  "DeviceBinding.PSDatePrivacy",
  "DeviceBinding.PSDatePrivacySlot",
  "DeviceBinding.PSDateRecovery",
  "DeviceBinding.PSDateSound",
  "DeviceBinding.PSDateStandalone",
  "DeviceBinding.PSDateTable",
  "DeviceBinding.PSDateWallet",
  "DeviceBinding.PrimeOrders",
  "DeviceBinding.ScalarPluginTranscript",
  "DeviceBinding.SigningPhysical",
  "DeviceBinding.Transfer",
  "Socket.Contract",
  "Socket.Credential.AdaptiveSession",
  "Socket.Credential.Agreement",
  "Socket.Credential.Alternatives",
  "Socket.Credential.Attribution",
  "Socket.Credential.Budget",
  "Socket.Credential.CacheReplay",
  "Socket.Credential.Experiment",
  "Socket.Credential.FiniteReports",
  "Socket.Credential.Forward",
  "Socket.Credential.FreshPrefix",
  "Socket.Credential.FreshSigner",
  "Socket.Credential.IndexedComposition",
  "Socket.Credential.Interface",
  "Socket.Credential.IssuerTrial",
  "Socket.Credential.JointPublic",
  "Socket.Credential.JointRecovery",
  "Socket.Credential.Machine",
  "Socket.Credential.MachineAlternatives",
  "Socket.Credential.MachineGame",
  "Socket.Credential.MachineHistory",
  "Socket.Credential.MachineJoint",
  "Socket.Credential.MachineTrace",
  "Socket.Credential.Miss",
  "Socket.Credential.OnlineGame",
  "Socket.Credential.OnlinePublic",
  "Socket.Credential.OnlineReductions",
  "Socket.Credential.PSHonest",
  "Socket.Credential.PSRepresentation",
  "Socket.Credential.PSSignature",
  "Socket.Credential.PSSimulation",
  "Socket.Credential.PSSound",
  "Socket.Credential.Pair",
  "Socket.Credential.PositionAnswers",
  "Socket.Credential.Probability",
  "Socket.Credential.PublicProbability",
  "Socket.Credential.PublicRecovery",
  "Socket.Credential.PublicWitness",
  "Socket.Credential.ReplayTrace",
  "Socket.Credential.Retained",
  "Socket.Credential.RetainedLoss",
  "Socket.Credential.SharedCoordinates",
  "Socket.Credential.WordReader",
  "Socket.FirstAccepting.Centre",
  "Socket.FirstAccepting.Frozen",
  "Socket.FirstAccepting.Lift",
  "Socket.FirstAccepting.Position",
  "Socket.FirstAccepting.Round",
  "Socket.FirstAccepting.Sequence",
  "Socket.FirstAccepting.Success",
  "Socket.FirstAccepting.TableSemantics",
  "Socket.FirstAccepting.Theorem",
  "Socket.Group",
  "Socket.Oracle",
  "Socket.Proofs.Derived.Proj",
  "Socket.Proofs.Extraction",
  "Socket.Proofs.Joint",
  "Socket.Proofs.Priv.Attempt",
  "Socket.Proofs.Priv.BbsDateAdmissibleInterval",
  "Socket.Proofs.Priv.DateRange",
  "Socket.Proofs.Priv.DateRangeModel",
  "Socket.Proofs.Priv.Stat",
  "Socket.Proofs.Unforge.Adv",
  "Socket.Proofs.Unforge.Bad",
  "Socket.Proofs.Unforge.Bound",
  "Socket.Proofs.Unforge.Live",
  "Socket.Proofs.Unforge.Main",
  "Socket.Proofs.Unforge.Phase2",
  "Socket.Proofs.Unforge.Restrict",
  "Socket.Proofs.Unforge.Step1",
  "Socket.Proofs.ZK.Entry",
  "Socket.Prover",
  "Socket.Setting",
  "Socket.Statements.S2Pair",
  "Socket.Statements.Unforge",
  "Socket.Statements.UnforgeGame"]

private def transitiveConstants (env : Environment) (roots : List Name) : CommandElabM NameSet := do
  let reached := ((roots.forM (walk env)).run {}).2
  for n in reached do
    unless (env.find? n).isSome do throwError "absent entry {n}"
    if n == ``sorryAx then throwError "unproved dependency"
  return reached

private def requireReach (reached : NameSet) (names : List Name) : CommandElabM Unit := do
  for n in names do
    unless reached.contains n do throwError "absent dependency {n}"
    logInfo m!"required {n}"

private def forbid (reached : NameSet) (names : List Name) : CommandElabM Unit := do
  for n in names do
    if reached.contains n then throwError "unexpected dependency {n}"
    logInfo m!"excluded {n}"

private def expect (actual expected : List String) : CommandElabM Unit := do
  for s in actual do
    unless expected.contains s do throwError "unexpected {s}"
  for s in expected do
    unless actual.contains s do throwError "missing {s}"

private def named (md n : Name) : Bool :=
  md.toString.toLower.contains "bbs" || n.toString.toLower.contains "bbs"

#eval show CommandElabM Unit from do
  let env ← getEnv
  let direct ← transitiveConstants env ps2
  let mut mods : NameSet := {}
  let mut found : List String := []
  for n in direct do
    let md := origin env n
    if md.toString.startsWith "Socket" || md.toString.startsWith "DeviceBinding" then
      mods := mods.insert md
    if named md n then
      found := s!"{md} {n}" :: found
  expect found shared
  expect (mods.toList.map Name.toString) modules
  logInfo m!"PS + DATE {ps2.length} roots, {direct.toList.length} constants, {mods.toList.length} Socket and DeviceBinding modules, {found.length} BBS-labelled"
  for n in ps2 do logInfo m!"root {n}"
  for x in found.mergeSort do logInfo m!"shared {x}"
  for x in modules do logInfo m!"module {x}"
  forbid direct [``DateComparison.Six.bPrivate, ``DateComparison.Six.pPrivate,
    ``DateComparison.Six.Transfer.fromBbs, ``DateComparison.Six.Transfer.publicChoice,
    ``BbsDate.Config.Single.rebuilt_privacy, ``BbsVectorPrivacy.rawLocalSim,
    ``Socket.Credential.Session.Replacement.transfer, ``Socket.Credential.Bbs.sound,
    ``Socket.jointMeaning, ``Socket.unforge, ``Socket.forgeOut, ``Socket.keyOut,
    ``Socket.relOut, ``Socket.PairSocket]
  for n in direct do
    if n.toString == "Socket.forgeOut.match_4" then
      let some d := env.find? n | throwError "unreachable"
      logInfo m!"shared generated declaration {n} : {d.type}"
  logInfo "Direct root checks, each with a separate uncut traversal"
  for (root, req) in [
      (``PSDate.Standalone.recovery,[``DateComparison.ByIssuer.recovery,
        ``PSDate.Config.core_sound, ``Socket.Credential.PS.extracted,
        ``AcceptedTranscript.DateRangePortConfig.sound, ``DateComparison.Slot.contract]),
      (``PSDate.Standalone.live,[``DateComparison.ByIssuer.actual,
        ``DateComparison.ByIssuer.retained, ``PSDate.Config.issuedStart,
        ``PSDate.Config.signer, ``Socket.Credential.PS.sign_correct, ``PSDate.Config.passes]),
      (``PSDate.Standalone.same_observation,[``DateComparison.ByIssuer.exact_view,
        ``PSDate.Config.rebuilt_privacy, ``Socket.Credential.PS.fresh_query,
        ``PSDate.Privacy.date_law]),
      (``PSDate.Standalone.prior,[``PSDate.DirectCache.issuedPrefix, ``PSDate.Config.issuedStart,
        ``PSDate.DirectCache.verifyAgain, ``PSDate.Config.rebuilt_privacy,
        ``Socket.Credential.PS.fresh_query, ``PSDate.Privacy.date_law]),
      (``PSDate.DirectCache.stable,[``DateComparison.ps_rebuilt_stable, ``PSDate.Config.table_support,
        ``PSDate.Config.issuedStart]),
      (``PSDate.DirectCache.empty,[``DateComparison.ByIssuer.wallet_law,
        ``PSDate.Config.issuedStart])] do
    let reached ← transitiveConstants env [root]
    logInfo m!"{root}: {reached.toList.length} constants"
    requireReach reached req
  logInfo "W4 positive control, uncut even at the earlier BBS privacy theorem"
  let w4 ← transitiveConstants env [``DateComparison.Six.Transfer.publicChoice]
  logInfo m!"W4 {w4.toList.length} constants"
  requireReach w4 [``DateComparison.Six.Transfer.fromBbs, ``DateComparison.Six.bPrivate,
    ``BbsDate.Config.Single.rebuilt_privacy, ``BbsVectorPrivacy.rawLocalSim,
    ``Socket.Credential.Session.Replacement.transfer, ``Socket.Credential.PS.fresh_query]
  forbid w4 [``DateComparison.Six.pPrivate, ``PSDate.Config.rebuilt_privacy]
  logInfo "PASS direct and W4 dependency controls"
