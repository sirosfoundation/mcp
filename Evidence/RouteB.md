# Reusing recovery when a pseudonym is added

**Result.** In the typed shared random oracle experiment for PS and BBS, an earlier
logged DATE recovery bound applies to the actual extended client after projecting its
submission. It is sufficient to pay for a missing pseudonym partner and a tested
disagreement of openings. The projection costs zero. Each presentation still uses
the verifier's fresh nonce.

Start at [PS](../CredProofs/Applied/OverlapReuse.lean#L14) or
[BBS](../CredProofs/Applied/OverlapReuse.lean#L24). Both specialize
[the same public interface](../CredProofs/Applied/RouteBound.lean#L73).
The parent is CR-10 `333d32b4a60e35ce0ed629fcfd260374bd9a525b`.
This optional result is separate from the independent-setup S9–S11 and the scoped Paper A build.

## Experiment

* Fix a registration, an external admission rule, a bounded pre-nonce plan and a
  post-nonce client before the issuer draw. The theorem quantifies over each such plan
  and client, including randomized ones. It supplies the concrete reader. PS needs
  a nonzero signing base. BBS uses the registered randomized signer, its validity
  theorem, decidable group equality and its original exceptions.
* Use six scalar entries, reveal entry 0, and commit to entries 1 and 2 in that order.
  DATE reads slot 0. The polynomial pseudonym (PM) reads slots 1 and 0, hence
  coefficients (m₂,m₁). [The common rule](../CredProofs/Applied/RoutePacket.lean#L84)
  is `publicRule false (policy ok)`. Both sides enforce `ok` and m₁,m₂ nonzero.
  `publicRule true` would test m₂,m₃. An existing DATE result for an incompatible
  fixed policy would need separate justification. The earlier theorem here permits
  this choice. The statement says nothing about credentials previously issued under a different rule.
* [Issuance](../CredProofs/Security/Concrete/IssuePrefix.lean#L146) draws one key,
  processes up to u funded prior reads and s funded signing attempts in their actual
  order, and appends exactly successful vectors. A rejected signing request within the budget costs one
  call. A request past its budget gets no new reply and does not change the store. The private successful log, wallet state and table have the same joint law in
  the two experiments. Only the issuer public key and allowed observations go to
  the client. The prior table arises from that interaction. The event comparison also
  works for an arbitrary common prefix law.
* [Projection](../CredProofs/Applied/RouteRun.lean#L14) retains the prover tape
  and all q query positions, including any PM reads. It changes only the send
  function. [The submitted packet](../CredProofs/Applied/RoutePacket.lean#L58)
  keeps the credential, DATE, header and two supplied words. Both verifiers
  recompute the context from the same key, nonce, disclosure and commitments.
  The digest function and the commitment and predicate configuration are fixed.
  Each retained word must match the corresponding oracle answer. The third verifier
  read can write an additional cell. Final whole-table equality is unnecessary.

## Proof

1. [Run correspondence](../CredProofs/Applied/RouteRun.lean#L98) drops the last
   position from the q+3 reply tape. All prover calls use the same cursor up to
   restriction. The two verifier replies are preserved by tag separation.
   [Submitted acceptance](../CredProofs/Applied/RoutePacket.lean#L109) implies
   DATE acceptance on the same centre. The five supplied transcript observations
   are adapted in that file. [The audit](../Audit/Route.lean) also checks by
   definitional equality that `submit` is the declared-word port on any ready input.
2. [Positions and searches](../CredProofs/Applied/RouteSearch.lean#L38) preserve the
   first occurrence, including an earlier prover lookup, each local test after a
   reply replacement, the compatible partner or failure, and the number of attempts
   for a common search list. [The joint law](../CredProofs/Applied/RouteLaw.lean#L67)
   projects the two retained outputs on extended accepting originals. Prior hits,
   repeated reads and stops are kept. The reply prefix has exactly the earlier law.
   If only DATE accepts, the earlier experiment still runs its own searches.
   [Event domination](../CredProofs/Applied/RouteTransfer.lean#L43) integrates over
   the original laws, without conditioning either probability on acceptance.
3. [The PM reader](../CredProofs/Applied/RouteJoin.lean#L15) uses the PM pair on the
   actual submitted commitment vector. [Attachment](../CredProofs/Applied/RouteJoin.lean#L55)
   retains the earlier vector, authentication, disclosure, DATE and both openings.
   Either the PM coefficients agree and explain the pseudonym, or a particular
   coefficient supplies two unequal openings of the same public commitment and a
   checked zero relation. [BadLink implies the existing local event](../CredProofs/Applied/RouteEvents.lean#L73).
   The search and assembly functions never get the private log. Membership is a scoring test.
4. [Inclusion](../CredProofs/Applied/RouteEvents.lean#L88) precedes any numerical bound.
   [Logged transfer](../CredProofs/Applied/RouteEvents.lean#L114) retains the same successful row.
   [Opening transfer](../CredProofs/Applied/RouteEvents.lean#L123) drops membership from
   both scores and still recovers an authenticator, openings and witnesses.
   Its inequality permits a separate earlier opening bound. The numerical applications
   also give the opening bound by inclusion in logged miss.

## Unconditional bounds

Let W be the 384-bit reply space, N a nonempty finite nonce space, r the scalar
order, and ℓ = ⌈|W|/r⌉. Use the actual uniform nonce and reply draws and the
registered without-replacement search. Miss is acceptance without successful
recovery for that original. All plus events are measured on the extended trials.

```text
Miss+ ≤ MissDATE(πP+) + Pr+[BadPM] + Pr+[BadLink]
Pr+[BadPM] ≤ u/|N| + (q+3)ℓ/|W|
MissDATE(πP+) ≤ 2u/|N| + (q+2)ℓ/|W| + PrDATE[issuer] + PrDATE[local]
E+[complete executions, including the original] ≤ q+4
```

[BadPM](../CredProofs/Applied/RouteEvents.lean#L65) means extended acceptance
without a compatible PM partner. Prior contact is charged by the session stored
in the address. For fresh addresses [the bound](../CredProofs/Applied/RouteCost.lean#L37)
uses **all q+3 positions**, since the decisive query could be a prover query.
There is no separate extraction exception for a compatible PM pair. BadLink
is the event that on an accepted submission, the reader reports a conflict
between openings, including their randomness.
It needs a bound for the relevant comparison client to infer a small loss.

[The earlier cost](../CredProofs/Applied/RouteBound.lean#L31) uses the projected
DATE trials. Its issuer event retains authentication outside the successful log
and any registered exceptional alternative. Its local event retains the DATE
conflict. Those residuals remain assumptions for a numerical security estimate.
The numerical result also bounds unsupported acceptance by logged miss and
preserves the original law before and after the reader. It gives an expected cost,
with no hard running-time cap. A proof with a smaller bound is not claimed.

## Dependency and replay evidence

Run with the pinned Lean and packages on Linux.

```sh
bash Audit/route.sh
bash Audit/replay-route.sh
```

[Source hashes](RouteInputs.sha256) cover all ten additions. The [parent audit](../Audit/layers.py)
keeps the previous 513 build inputs exact, including 508 submodules and the root,
and checks the disjoint ten-module application. The new target is explicit.
[The dependency audit](../Audit/route.py) reads first-party type and value edges
including opaque proof bodies. Each endpoint directly calls its own
`SignedDate` theorem and `OverlapReuse.fromDate`. Cutting just the former edge
removes 16 declarations from each closure, including all five tested paths through
the general issuer and replay reduction. The prefix lemma `SignedEntries.paid`
remains for validity and prior-table coverage. The installed DATE structure itself
carries the DATE proof. The two transfer implications exclude that proof and use
the local PM reader. Neither application calls the wider independent resolution proof.

The [general comparison](../CredProofs/Applied/RouteTransfer.lean#L43) uses
only [the projection conditions](../CredProofs/Applied/RouteRun.lean#L17),
including separation of the last address. It transports an arbitrary failure
test of the earlier public outputs under extended acceptance. The step
from those outputs to a new witness is specific to the overlapping predicates.

[Both closure hashes](RouteDependencies.tsv) and the [202 new declaration records](RouteDeclarations.tsv)
match with the scoped sources. [Receipts](RouteRuns.tsv) distinguish the two builds.
Ten controls on copied reports remove the earlier call, projection or transfer, or
introduce a second reduction or the wider proof, once per scheme.
The 202 additions include 57 declarations classified as theorems by Lean,
44 of which are explicit theorem commands. The two transfer implications
reach 338 and 310 first-party declarations respectively.
Reachability checks complement review of the inequalities and program arguments.

The separate scoped source archive uses Paper A `682204c2744a894140ebb00f8338fe166dc96a47`.
The optional overlay contains just ten application sources, the four route
audit files and five evidence files. Extract it into a **copy** of the scoped
sources, then run the two commands above. Keep the unextended edition for its
own inventory checks since the exact set of 412 modules is part of that audit.
The overlay does not replace the scoped layer checker. The full development
branch additionally checks the 513 inputs of the historical parent. The route
root loads 156 first-party modules on the parent or 144 on Paper A. Both
produce identical dependency graphs at the two new endpoints. Both passed
individual replay of ten new modules and a fresh integrated root replay.

This is a fixed-layout public three-to-two role projection. It excludes disjoint
addition, changed commitments or digest conventions, keyed BBS#, multi-user
attribution, proof of primitive hardness, byte encoding and physical hashing.
It proves a shared-oracle analogue of Route B. It does not invoke S9–S11.
