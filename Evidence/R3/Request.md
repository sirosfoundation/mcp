R3 verdict on 099af6f. Not ready to freeze. Fix list below. Full reviewer reports (detail, file:line citations): ./findings-{A,B,C}.md. Copy them and this message into Evidence/R3/.

Order of work: F1–F4, F16, F17 first (II–IV, quick). Then F11–F14 (V–VI, App C/D). Then F5–F10, F15 and A1–A5 (VII, App B, appendix). Re-run the sanity suite and add a negative probe for every new or changed named statement. Commit, then report the hash and a per-item status (fixed / changed approach + why / disputed + why). Dispute anything you think the reviewers got wrong; do not silently skip it. I will then send only the changed declarations to a fresh reviewer, and freeze after that.

# R3 consolidated verdict: clean-build `099af6f`, paper `7b11d992`

Three independent Claude reviewers worked from an isolated bundle: the paper, the candidate appendix, the CredProofs closure and a stripped label map. Their detailed findings are in `findings-A.md` (II–IV, App. A), `findings-B.md` (V–VI, App. C–D) and `findings-C.md` (VII, App. B, the proposed appendix).

**Verdict: not ready to freeze.**
- **II–VI:** close to ready. Nothing is vacuous and no bound term is wrong. Seven targeted fixes are needed.
- **VII and App. B:** not ready. Rows 1–3 of `prop:after-shows` are good. Row 4, the keyed residual split, the public reporter and the concrete App. B rates need rework.

## Fix before freeze (formalization is wrong or too weak)

| # | Item | Fix |
|---|---|---|
| F1 | `Th.directPrivacy`, `Lem.memberDirect` drop "𝒮 samples u honestly" | Add to the conclusion: the simulator's $u$-marginal equals honest setup. |
| F2 | `Th.issue` uses vector-log membership, not `∄ℓ Explains`. `publicVectors` is unused and `Def.explains` appears in no statement. `EditRule.changeIssuance`/`extendIssuance` omit `publicVectors`. | State the event with `Def.explains`. Add a supporting lemma `Lem.vectorExplains`: under `publicVectors`, the event equals vector-log membership. Add `publicVectors` to both edit rules. |
| F3 | The budget index does nothing, so "uniform over the class at its budget" and "recheck at the extended budget" (IV-E) can't be expressed | Make the classes and bounds functions of the budget, with the classes monotone. State the IV-E knowledge and issuance edits at a budget at least the original one. |
| F4 | `EditRule.attachPrivacy` lacks admissibility of the extended simulator (IV l. 331). `attachFailure`/`attachPrivacy` are never instantiated. | Add the admissibility premise. Add a supporting statement that every `Installation` plus an added predicate yields an `Edit` meeting the rules' premises. |
| F5 | VII row 4 is not modelled: no OVerify, and no multi-credential holders with atomic release | Model both as in VII.D, keeping writes on rejection and verify-bit-only output. Row 4 must score the (Sign, Verify) reporter interface. |
| F6 | The verification cap (`checkCount` injection) is assumed in `reporter` | Derive it. The cap $v$ is a conclusion, as $s+c$ is. |
| F7 | $\mathcal R_X$ is never pinned down: `x.win` is arbitrary, and the keyed five-term exact union has no statement | Define `win` per core as the paper does (PS/BBS: forgery by the public signing client; keyed: the five tests). State the exact union `Residuals.tests` and the split $\mathcal R_\#^{\mathrm{pair}}+\mathcal L_{\mathrm{loc}}^\#+\mathcal E_{\mathrm{core}}^\#$. |
| F8 | The reporter isn't forced to be public: BBS `auxiliary` receives the full key, and `publish` is unconstrained | Give `auxiliary` signing-oracle access only. Constrain `publish` to public data. |
| F9 | The App. B rates hold for any `Showing`; the core content sits in `guards`. `rangeInput`/`separateInput` are unused. | State the rates for the concrete PS, BBS and keyed cores at `rangeInput` and `separateInput`. The generic form can stay as support. Each `guards` instance becomes an R5 obligation. |
| F10 | `Privacy.onePass` assumes the $t/r$ bound with $m$ free | Derive $t/r$ from the one-pass simulator. |
| F11 | `Lem.supplementCap` is a +1 of `th:multiuser` | Model the pre-service auxiliary query and the halt on its refusal (V ll. 352–356). |
| F12 | `Ex.visibleFailure` and `Ex.honestOnly` state facts, not separations | State them against the §IV-E rule and against `Knowledge` respectively, as `prop:bit` does. |
| F13 | Tautologies: `Layout.commonRecord`, `Native.dateView` | Replace with the paper's content, or drop them from the surface. |
| F14 | Missing statements | `app:bridge` (A.C); the member-wise completeness sum (IV ll. 40–41); "coverage ⇒ μ = 0" (eq:coverage); joint DATE + pseudonym extraction and overlap single-opening agreement (VII.B); the prepared-holder rate $(1-1/r)^{n_C+1}$; the 256-bit nonce specialization; the capped keyed $(q_2+7)/(t+1)$ bound (C); the multi-round tree bound (V); App. C.A beyond its truth table. |
| F15 | Non-vacuity of the concrete layer | Every concrete definition (`PS.issue`, `Keyed.points`, `Transcripts`, …) is used by a statement or removed. Add probes instantiating each concrete statement at the real types. |
| F16 | `Examples.fair` = `uniformFin 1` mapped to `x = 1` | Prove `Pr[fair = true] = 1/2` in Sanity, or fix the definition. `Ex.retry` depends on it. |
| F17 | Registers | `declarations.tsv`/`Statements.tsv` lack `Paper.Def.*` and `Reuse.cell`. Fix the `Recovery.entries` doc comment (App. C, not §VII.A/B.2). |

## Accepted as is (the Lean choice is reasonable)

- `Th.complete`: pointwise stage bounds over reachable prefixes. The paper's proof averages, so pointwise is the intended reading. A paper comment is filed.
- IV models public verification with fixed keys. Keyed verification is VII.D, which matches the scope of `th:issue`.
- `Th.replay`: $\mathcal R$ and $\mathcal L_{\mathrm{loc}}$ are reader events that instantiations must bound. This matches the paper.
- Rejected direct requests spend budget for every core, as V.D says.
- `Issuers.roster` denies an over-cap release atomically. This is S21 decision A. A paper comment is filed on VII.D's "up to credential cap".
- `Installation.supply` assumes the $2/r$ and $1/r$ masses. That's acceptable as a generic premise; the BBS row must instantiate it with `BBS.supply` (U18).
- Out of scope: D.A counting-failures (illustrative) and the D.C marker distance (S23, deferred).

## Proposed appendix (`concrete-algorithms.tex`)

- A1. BBS excludes $e=0$ and rejects zero challenges and responses, which goes beyond draft-15. Either justify it in one sentence (and check the success-rate arithmetic still holds) or drop it.
- A2. The reviewer counts $14+3t$ events, not $16+3t$. List them.
- A3. Specify challenge decoding and the word space $\mathcal W$; $\kappa$ and the $2/r$ event depend on them.
- A4. State that the keyed issuer scalar is nonzero.
- A5. Define OVerify and multi-credential enrollment (needed for F5).
