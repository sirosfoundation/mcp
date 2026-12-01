-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Pseudonym

/-!
This gate follows the socket axiom audit and checks every declaration owned by an imported
Pseudonym module, including private declarations and declarations outside the Pseudonym namespace.
Each required theorem must exist and be defined in its expected module. Only Lean's standard
axioms are allowed, including for dependencies reached through a pseudonym declaration.
-/

open Lean Elab Command

private def requiredTheorems : List (Name × List Name) :=
  [(`Pseudonym.UniformFiber, [`Pseudonym.uniform_linear_fiber_le]),
   (`Pseudonym.Protocol, [
      `Pseudonym.weighted_sum_eq_polynomial,
      `Pseudonym.recompute_honest,
      `Pseudonym.extracted_image,
      `Pseudonym.pairSound]),
   (`Pseudonym.Prover, [
      `Pseudonym.entry_complete,
      `Pseudonym.attempt_simulated,
      `Pseudonym.entry_wi,
      `Pseudonym.entry_private,
      `Pseudonym.honest_simulated]),
   (`Pseudonym.Predictability, [
      `Pseudonym.entry_predictable,
      `Pseudonym.simulateFixed_predictable,
      `Pseudonym.simulateTranscript_predictable]),
   (`Pseudonym.ThresholdPQ, [
      `Pseudonym.seedFiber_card,
      `Pseudonym.exists_other_seed_of_rank_lt,
      `Pseudonym.existsUnique_seed_of_square_full_rank,
      `Pseudonym.ideal_full_row_rank_probability,
      `Pseudonym.ideal_row_rank_failure_le,
      `Pseudonym.fresh_row_in_span_probability,
      `Pseudonym.repeated_scope_does_not_change_fiber,
      `Pseudonym.next_observation_joint_uniform,
      `Pseudonym.next_observation_conditional_uniform,
      `Pseudonym.false_grouping_probability,
      `Pseudonym.nonzero_seed_total_variation,
      `Pseudonym.accepted_false_grouping_profile_distance,
      `Pseudonym.exists_other_profile_seed_of_rank_lt]),
   (`Pseudonym.PolynomialThreshold, [
      `Pseudonym.polynomial_observations_apply,
      `Pseudonym.seedPolynomial_eval_zero,
      `Pseudonym.polynomialObservationMatrix_rank,
      `Pseudonym.polynomial_seedFiber_card,
      `Pseudonym.polynomial_exists_other_profile_seed,
      `Pseudonym.polynomial_existsUnique_seed_of_known_origin,
      `Pseudonym.polynomial_additional_observation_consistent_iff,
      `Pseudonym.polynomial_next_observation_conditional_uniform,
      `Pseudonym.polynomial_false_grouping_on_probability_le,
      `Pseudonym.polynomial_false_grouping_probability_le,
      `Pseudonym.polynomial_acceptedPointSupport_card_lower,
      `Pseudonym.polynomial_accepted_false_grouping_probability_le,
      `Pseudonym.polynomial_profile_false_grouping_probability_le,
      `Pseudonym.polynomial_ro_collision_probability_le,
      `Pseudonym.polynomial_ro_zero_probability_le,
      `Pseudonym.polynomial_ro_collision_or_zero_probability_le]),
   (`Pseudonym.ThresholdBounds, [
      `Pseudonym.ideal_row_rank_failure_le_rows_div,
      `Pseudonym.ideal_square_full_rank_gt,
      `Pseudonym.ideal_single_observation_full_rank_probability,
      `Pseudonym.accepted_single_observation_full_rank_probability,
      `Pseudonym.nonzero_seed_prior_distance_le_coordinates_div]),
   (`Pseudonym.UnlinkabilityDDH, [
      `Pseudonym.UnlinkabilityDDH.baseOracleKey_injective,
      `Pseudonym.UnlinkabilityDDH.pm_ddh,
      `Pseudonym.UnlinkabilityDDH.pm_ddh_accepted,
      `Pseudonym.UnlinkabilityDDH.pm_ddh_users,
      `Pseudonym.UnlinkabilityDDH.pm_ddh_users_bound,
      `Pseudonym.UnlinkabilityDDH.pm_ddh_users_accepted,
      `Pseudonym.UnlinkabilityDDH.Polynomial.accepted_eq_none_iff,
      `Pseudonym.UnlinkabilityDDH.Polynomial.seedValue_eq_sum,
      `Pseudonym.UnlinkabilityDDH.Polynomial.realView_pseudonym_eq,
      `Pseudonym.UnlinkabilityDDH.Polynomial.ddhReal_reduction,
      `Pseudonym.UnlinkabilityDDH.Polynomial.ddhRandom_reduction,
      `Pseudonym.UnlinkabilityDDH.Polynomial.usersDDHReal,
      `Pseudonym.UnlinkabilityDDH.Polynomial.usersDDHRandom,
      `Pseudonym.UnlinkabilityDDH.Polynomial.pm_ddh,
      `Pseudonym.UnlinkabilityDDH.Polynomial.pm_ddh_accepted,
      `Pseudonym.UnlinkabilityDDH.Polynomial.pm_ddh_users,
      `Pseudonym.UnlinkabilityDDH.Polynomial.pm_ddh_users_accepted,
      `Pseudonym.UnlinkabilityDDH.Polynomial.pm_ddh_users_bound]),
   (`Pseudonym.PolynomialAgreement, [
      `Pseudonym.polynomialValue_eq_eval,
      `Pseudonym.Statement.output_eq_eval_smul,
      `Pseudonym.Statement.normalized_output_log_iff,
      `Pseudonym.normalized_nym_log_iff,
      `Pseudonym.ddh_seedValue_eq_eval,
      `Pseudonym.ddh_realView_pseudonym_eq_eval_smul]),
   (`Pseudonym.SocketInstantiation, [
      `Pseudonym.ScopedStatement.challengeFields_injective,
      `Pseudonym.scopedPairSound,
      `Pseudonym.signedNym_of_pairs,
      `Pseudonym.nonceBound,
      `Pseudonym.issLink,
      `Pseudonym.noPseudonymBreak,
      `Pseudonym.pmHashMultOne,
      `Pseudonym.pmS2Pair,
      `Pseudonym.pmS2SignedNym,
      `Pseudonym.pmUnforge,
      `Pseudonym.pmS1,
      `Pseudonym.pmS3,
      `Pseudonym.pmS3Prime]),
   (`Pseudonym.ScopedLayout, [
      `Pseudonym.bbsPseudonymSetting_hashIn_bbs,
      `Pseudonym.bbsPseudonymSetting_hashIn_pm,
      `Pseudonym.bbsPseudonymSetting_entryIndex,
      `Pseudonym.bbsPseudonymHashOf_ne,
      `Pseudonym.bbsPseudonymHashMultOne,
      `Pseudonym.bbsPseudonymS2SignedNym])]

private def ownerModule (env : Environment) (decl : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? decl
  env.header.moduleNames[idx.toNat]?

#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let pkg : Name := `Pseudonym
  let mut checked : Nat := 0
  let mut modules : Std.HashMap Name Nat := {}
  let mut failures : Array String := #[]
  for (decl, _) in env.constants.toList do
    let some owner := ownerModule env decl | continue
    unless pkg.isPrefixOf owner do continue
    checked := checked + 1
    modules := modules.insert owner (modules.getD owner 0 + 1)
    for axiomName in (← collectAxioms decl) do
      unless allowed.contains axiomName do
        failures := failures.push s!"{decl} ({owner}) depends on {axiomName}"
  if checked == 0 then
    failures := failures.push "no Pseudonym declarations were audited"
  let mut requiredChecked : Nat := 0
  for (owner, theorems) in requiredTheorems do
    unless modules.contains owner do
      failures := failures.push s!"required module {owner} has no audited declarations"
    for decl in theorems do
      match env.find? decl with
      | none => failures := failures.push s!"missing required theorem {decl} ({owner})"
      | some (.thmInfo _) =>
        if ownerModule env decl == some owner then
          requiredChecked := requiredChecked + 1
        else
          failures := failures.push s!"required theorem {decl} is not defined by {owner}"
      | some _ => failures := failures.push s!"required declaration {decl} is not a theorem"
  let counts := modules.toList.mergeSort (fun a b => a.1.toString ≤ b.1.toString)
  for (owner, count) in counts do
    logInfo m!"{owner}: {count} declarations"
  unless failures.isEmpty do
    throwError m!"axiom audit failed after checking {checked} declarations and {requiredChecked} required theorems:\n{"\n".intercalate failures.toList}"
  logInfo m!"axiom audit: {checked} declarations in {modules.size} modules and {requiredChecked} required theorems; only propext, Classical.choice and Quot.sound"

#print axioms Pseudonym.pmS1
#print axioms Pseudonym.pmS2Pair
#print axioms Pseudonym.pmS2SignedNym
#print axioms Pseudonym.ScopedStatement.challengeFields_injective
#print axioms Pseudonym.bbsPseudonymHashMultOne
#print axioms Pseudonym.bbsPseudonymS2SignedNym
#print axioms Pseudonym.pmUnforge
#print axioms Pseudonym.pmS3
#print axioms Pseudonym.pmS3Prime
#print axioms Pseudonym.polynomialObservationMatrix_rank
#print axioms Pseudonym.polynomial_profile_false_grouping_probability_le
#print axioms Pseudonym.polynomial_ro_collision_probability_le
#print axioms Pseudonym.ideal_full_row_rank_probability
#print axioms Pseudonym.accepted_false_grouping_profile_distance
#print axioms Pseudonym.UnlinkabilityDDH.pm_ddh_accepted
#print axioms Pseudonym.UnlinkabilityDDH.pm_ddh_users_accepted

#print axioms Pseudonym.UnlinkabilityDDH.Polynomial.pm_ddh_accepted
#print axioms Pseudonym.UnlinkabilityDDH.Polynomial.pm_ddh_users_bound

#print axioms Pseudonym.normalized_nym_log_iff
#print axioms Pseudonym.ddh_realView_pseudonym_eq_eval_smul
