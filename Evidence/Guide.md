# Scientific entry points

All names start with `CredProofs.`. Each source link points to the exact declaration range. [ClaimMap.tsv](ClaimMap.tsv) gives the premises, interpretation and inference separately. [EntryPoints.tsv](EntryPoints.tsv) covers both studies and the original results. The identifiers below are crosswalk keys, independent of manuscript numbering.

## P1 · Shared logical oracle

### R1 · Preserve the extended client and project only the submitted packet

Same phase law, oracle alphabet, nonce and q prover positions. One appended verifier slot, equal retained keys, sessions, tests and compatibility, mandatory implication.

[`ReplayExtension.Retains`](../CredProofs/Theory/Oracle/Extension/Profile.lean#L95-L100) · [`ReplayExtension.project`](../CredProofs/Theory/Oracle/Extension/Profile.lean#L92-L93) · [`ReplayExtension.Attaches`](../CredProofs/Theory/Oracle/Extension/Transfer.lean#L15-L20) · [`ReplayExtension.prover`](../CredProofs/Theory/Oracle/Extension/Run.lean#L37-L59) · [`ReplayExtension.run`](../CredProofs/Theory/Oracle/Extension/Run.lean#L108-L137) · [`ReplayExtension.accepts`](../CredProofs/Theory/Oracle/Extension/Search.lean#L28-L34)

### R2 · Preserve retained first positions, including repeated calls, and searches including failure

Common tape prefix and corresponding candidate lists under retention. No full final-table equality.

[`ReplayExtension.positions`](../CredProofs/Theory/Oracle/Extension/Search.lean#L36-L57) · [`ReplayExtension.searches`](../CredProofs/Theory/Oracle/Extension/Search.lean#L98-L127) · [`ReplayExtension.filled`](../CredProofs/Theory/Oracle/Extension/Run.lean#L69-L83) · [`ReplayExtension.finish`](../CredProofs/Theory/Oracle/Extension/Run.lean#L88-L106)

### R3 · Transport the joint law of projected optional partners and trial counts

Fixed accepted extended original and the prescribed per-role search laws. Integrate with the original draw for the one-sided bad-event comparison.

[`ReplayExtension.countedLaw`](../CredProofs/Theory/Oracle/Extension/Law.lean#L66-L89) · [`ReplayExtension.comparison`](../CredProofs/Theory/Oracle/Extension/Compare.lean#L41-L64) · [`ReplayExtension.peerLaw`](../CredProofs/Theory/Oracle/Extension/Law.lean#L91-L99) · [`ReplayExtension.countedReplies`](../CredProofs/Theory/Oracle/Extension/Search.lean#L129-L154)

### R4 · Transfer logged recovery at exact event costs

Retain and attach to the same successful row or charge the link event. Charge missing new partner. A class bound requires the actual projected client at its real budget.

[`ReplayExtension.loggedTransfer`](../CredProofs/Theory/Oracle/Extension/Transfer.lean#L107-L113) · [`ReplayExtension.transfer`](../CredProofs/Theory/Oracle/Extension/Transfer.lean#L84-L104) · [`ReplayExtension.promote`](../CredProofs/Theory/Oracle/Extension/Transfer.lean#L49-L78) · [`ReplayExtension.atBudget`](../CredProofs/Theory/Oracle/Extension/Transfer.lean#L125-L135)

### R5 · Transfer opening recovery directly from opening recovery

R4 structural conditions with membership removed from both scores. Independent of signed logged recovery.

[`ReplayExtension.openingTransfer`](../CredProofs/Theory/Oracle/Extension/Transfer.lean#L116-L121) · [`ReplayExtension.failure`](../CredProofs/Theory/Oracle/Extension/Transfer.lean#L26-L31) · [`ReplayExtension.score`](../CredProofs/Theory/Oracle/Extension/Transfer.lean#L22-L24)

### R6 · Price partner loss and complete post-nonce executions

In addition to retention and attachment require the enlarged layout, finite challenge and nonce conditions and random replay order. The link event remains.

[`ReplayExtension.priced`](../CredProofs/Theory/Oracle/Extension/Resources.lean#L50-L62) · [`ReplayExtension.resources`](../CredProofs/Theory/Oracle/Extension/Resources.lean#L26-L48) · [`ReplayExtension.price`](../CredProofs/Theory/Oracle/Extension/Resources.lean#L22-L24)

### R7 · Forward acceptance does not preserve the exact event-cost bound for the displayed reader

Fixed two-word example, two valid layouts and strengthened retained test. Earlier miss, added partner loss and link cost zero. Extended miss 1/2 for both scores. No general lower bound for other readers.

[`ReplayExtension.Example.changed`](../CredProofs/Theory/Oracle/Extension/Example.lean#L94-L105) · [`ReplayExtension.Example.finite`](../CredProofs/Theory/Oracle/Extension/Checks.lean#L40-L43) · [`ReplayExtension.Example.amounts`](../CredProofs/Theory/Oracle/Extension/Separation.lean#L117-L128) · [`ReplayExtension.Example.c3`](../CredProofs/Theory/Oracle/Extension/Separation.lean#L143-L150) · [`ReplayExtension.Example.same`](../CredProofs/Theory/Oracle/Extension/Example.lean#L55-L56) · [`ReplayExtension.Example.projection`](../CredProofs/Theory/Oracle/Extension/Example.lean#L143-L144) · [`ReplayExtension.Example.unequal`](../CredProofs/Theory/Oracle/Extension/Separation.lean#L14-L20)

### R8 · Add the linear pseudonym to signed DATE for PS and randomized BBS

Same six attributes and signed interaction, commitments to positions 1 and 2, ordered coefficients (2,1) with nonzero tests. PS base nonzero, BBS group equality decidable. Issuer and local losses remain.

[`ReplayApplications.ps`](../CredProofs/Applied/Extension/Applications.lean#L149-L157) · [`ReplayApplications.bbs`](../CredProofs/Applied/Extension/Applications.lean#L159-L167) · [`ReplayApplications.sharp`](../CredProofs/Applied/Extension/Applications.lean#L119-L123) · [`ReplayApplications.issued`](../CredProofs/Applied/Extension/Applications.lean#L131-L136) · [`ReplayApplications.logged`](../CredProofs/Applied/Extension/Applications.lean#L44-L50) · [`ReplayApplications.opening`](../CredProofs/Applied/Extension/Applications.lean#L52-L58) · [`ReplayApplications.viaGeneric`](../CredProofs/Applied/Extension/Applications.lean#L102-L117)

### R9 · Add a second signed interval to DATE for PS and randomized BBS

0 < l ≤ 40176. Both DATEs use the commitment to m₁. Keep the commitment to m₂, common external policy, issuer cap and query budgets. No polynomial admission tests. Include the tested exception and disagreement event.

[`BirthWindow.ps`](../CredProofs/Applied/Extension/TwoDates.lean#L100-L108) · [`BirthWindow.bbs`](../CredProofs/Applied/Extension/TwoDates.lean#L110-L118) · [`BirthWindow.result`](../CredProofs/Applied/Extension/TwoDates.lean#L40-L46) · [`BirthWindow.issuedConclusion`](../CredProofs/Applied/Extension/TwoDates.lean#L77-L79) · [`BirthWindow.applyEarlier`](../CredProofs/Applied/Extension/TwoDates.lean#L48-L69) · [`BirthWindow.tags`](../CredProofs/Applied/Extension/Window.lean#L59-L67) · [`BirthWindow.attaches`](../CredProofs/Applied/Extension/Window.lean#L82-L99) · [`BirthWindow.conflict`](../CredProofs/Applied/Extension/Window.lean#L44-L45) · [`BirthWindow.reconcile`](../CredProofs/Applied/Extension/Window.lean#L69-L80)

### R9-O · Obtain the two signed numerical opening bounds by inclusion

Same extended trials and reader as R9. All signed assumptions and residuals remain. Mechanized inclusion. Dropping log membership enlarges success, so opening miss is at most logged miss. No use of R5.

[`BirthWindow.psOpening`](../CredProofs/Applied/Extension/Opening.lean#L68-L75) · [`BirthWindow.bbsOpening`](../CredProofs/Applied/Extension/Opening.lean#L77-L84) · [`BirthWindow.included`](../CredProofs/Applied/Extension/Opening.lean#L32-L41) · [`BirthWindow.forgetMembership`](../CredProofs/Applied/Extension/Opening.lean#L53-L55) · [`BirthWindow.openEstimate`](../CredProofs/Applied/Extension/Opening.lean#L27-L30) · [`BirthWindow.issuedOpening`](../CredProofs/Applied/Extension/Opening.lean#L50-L51)

### R10 · Interpret the strict nonempty encoded interval intersection

Earlier interval [0,40176] and additional interval [l,l+40176] with 0 < l ≤ 40176. Explanation implies membership. Honest additional check on the interval. Calendar interpretation remains external.

[`BirthWindow.window`](../CredProofs/Applied/Extension/Window.lean#L101-L111) · [`BirthWindow.inRange`](../CredProofs/Applied/Extension/Window.lean#L113-L120) · [`BirthWindow.strict`](../CredProofs/Applied/Extension/Window.lean#L122-L124)

## P2 · Independent setup

### D1 · Characterize ordinary order versus the modular comparison

Canonical representatives in a prime field. A,B < r. Rectangle iff B ≤ D and (A = 0 or A + D < r). On [0,D]² require 2D < r.

[`DateDomain.square`](../CredProofs/Lemmas/DateDomain.lean#L54-L58) · [`DateDomain.rectangle`](../CredProofs/Lemmas/DateDomain.lean#L39-L52) · [`DateDomain.pointwise`](../CredProofs/Lemmas/DateDomain.lean#L16-L24) · [`DateDomain.sound`](../CredProofs/Lemmas/DateDomain.lean#L27-L31)

### D2 · Verify and extract DATE on the difference commitment

Typed public seeds, fixed windows, compatible responses for extraction. For honest verification equivalence require the supported square and a nonzero message generator. Extraction may expose an exceptional relation.

[`DateDomain.Window.extracted`](../CredProofs/Security/Predicates/DateDomain.lean#L115-L117) · [`DateDomain.Provider.testsOrder`](../CredProofs/Applied/DateDomain/Strict.lean#L120-L131) · [`DateDomain.Window.comparison`](../CredProofs/Security/Predicates/DateDomain.lean#L102-L106) · [`DateDomain.difference`](../CredProofs/Security/Predicates/DateDomain.lean#L31-L33)

### D3 · Lower-bound retained and enlarged standalone miss

Ordinary order and openings to both original commitments. Each reader induces its own binding client. The wrap writer has a compatible response for the retained check.

[`DateDomain.Provider.retainedBound`](../CredProofs/Applied/DateDomain/Separation.lean#L65-L70) · [`DateDomain.Provider.enlargedBound`](../CredProofs/Applied/DateDomain/Separation.lean#L58-L63) · [`DateDomain.Provider.notPairFailure`](../CredProofs/Applied/DateDomain/Checks.lean#L57-L63) · [`DateDomain.lower`](../CredProofs/Applied/DateDomain/Lower.lean#L23-L62)

### D4 · Force the actual projections under the qualification rules

Admit the displayed full writer, project to the enlarged suite and close the retained block. Admit all induced binding clients for the specified readers and require ε + β < 1.

[`DateDomain.Provider.excluded`](../CredProofs/Applied/DateDomain/Separation.lean#L79-L92) · [`DateDomain.Provider.sameProjection`](../CredProofs/Applied/DateDomain/Separation.lean#L19-L20) · [`DateDomain.Provider.contrast`](../CredProofs/Applied/DateDomain/Extension.lean#L33-L54)

### D5 · Recover the earlier presentation openings from authentication

Every authentic record at the registered key satisfies a.val + D < r. Qualified core and response routine, admissible projections and binding. No log or signing oracle.

[`DateDomain.Provider.knowledge`](../CredProofs/Applied/DateDomain/Knowledge.lean#L47-L54) · [`DateDomain.Provider.recoverBound`](../CredProofs/Applied/DateDomain/Recovery.lean#L79-L103) · [`DateDomain.Provider.Domain`](../CredProofs/Applied/DateDomain/Setup.lean#L98-L100) · [`DateDomain.Provider.agree`](../CredProofs/Applied/DateDomain/Agreement.lean#L57-L98) · [`DateDomain.Provider.byAuth`](../CredProofs/Applied/DateDomain/Knowledge.lean#L40-L45)

### D6 · Qualify the additional deadline independently

A deadline uses the later coordinate with 0 < H < D. Supply the admitted compatible-response routine and control missing and exceptional returns.

[`DateDomain.Plan.deadline`](../CredProofs/Applied/DateDomain/Deadline.lean#L91-L95) · [`DateDomain.Plan.deadlineRead`](../CredProofs/Applied/DateDomain/Deadline.lean#L31-L52) · [`DateDomain.Plan.deadlineBound`](../CredProofs/Applied/DateDomain/Deadline.lean#L63-L82)

### D7 · Preserve opening recovery by S9 while both standalone bounds fail

D4–D6 plus earlier and final reader closure and the new binding client. A conditional separation. No claim that small bounds are jointly instantiated.

[`DateDomain.Provider.survives`](../CredProofs/Applied/DateDomain/Extension.lean#L17-L29) · [`DateDomain.Provider.contrast`](../CredProofs/Applied/DateDomain/Extension.lean#L33-L54) · [`Theory.Append.Knowledge.appendOpenedKnowledge`](../CredProofs/Theory/Append/Knowledge.lean#L112-L119)

### D8 · Show that the deadline restricts a nonempty eligible domain

Registration and authentic witnesses at (0,0) and (0,D) for eligibility. Submission checks take accepting core bodies and the late rejection uses a nonzero generator.

[`DateDomain.Provider.restricts`](../CredProofs/Applied/DateDomain/Strict.lean#L47-L74) · [`DateDomain.Provider.inTime`](../CredProofs/Applied/DateDomain/Strict.lean#L102-L116) · [`DateDomain.Provider.later`](../CredProofs/Applied/DateDomain/Strict.lean#L78-L100)

### D9 · Derive earlier logged recovery from the successful-record policy

Registered key, publicVectors for unsupported inclusion, permitted requests enforce the margin, actual wallet marginal, admitted readers, signing cap and forwarded client. One forgery term.

[`DateDomain.Provider.loggedBound`](../CredProofs/Applied/DateDomain/Policy.lean#L78-L104) · [`DateDomain.Provider.issuance`](../CredProofs/Applied/DateDomain/Logged.lean#L20-L31) · [`DateDomain.Provider.loggedDomain`](../CredProofs/Applied/DateDomain/Policy.lean#L65-L69) · [`DateDomain.Provider.throughSigning`](../CredProofs/Applied/DateDomain/Policy.lean#L42-L61) · [`DateDomain.Provider.Policy`](../CredProofs/Applied/DateDomain/Policy.lean#L17-L18)

### D10 · Apply S11 to the same projected wallet and earlier reader

D9 on the projected wallet with its actual marginal. Retain all admission, deadline and binding conditions. No second issuer reduction or universal authentication-domain premise.

[`DateDomain.Provider.loggedAddition`](../CredProofs/Applied/DateDomain/Logged.lean#L33-L59) · [`Theory.Append.Logged.appendIssuedRecovery`](../CredProofs/Theory/Append/Logged.lean#L115-L122) · [`Theory.Append.Wallet.projectWalletLaw`](../CredProofs/Theory/Append/Wallet.lean#L63-L71)

### D11 · Refine the opening bound for one wallet using first-coordinate agreement

Key, policy and publicVectors. Add mismatch unless the guarded output agrees at the first coordinate with a successful explanation. This yields opening recovery only.

[`DateDomain.Provider.supportBound`](../CredProofs/Applied/DateDomain/Support.lean#L41-L64) · [`DateDomain.Provider.viaSupport`](../CredProofs/Applied/DateDomain/Support.lean#L71-L78) · [`DateDomain.Provider.firstAgreement`](../CredProofs/Applied/DateDomain/Support.lean#L66-L69)

## External obligations

### X1 · Map encoded values and public cutoffs to calendar semantics

A profile must specify encoding, cutoffs and interpretation. Only the integer interval and checked DATE conditions are mechanized.

[`BirthWindow.window`](../CredProofs/Applied/Extension/Window.lean#L101-L111)

### X2 · Supply concrete P2 components and small bounds

Independently justify the authentication, reader, binding and resource-class premises in the applicable game. No concrete PS, BBS or shared-oracle realization follows from the implication.

[`DateDomain.Provider.contrast`](../CredProofs/Applied/DateDomain/Extension.lean#L33-L54) · [`DateDomain.Provider.loggedAddition`](../CredProofs/Applied/DateDomain/Logged.lean#L33-L59)
