# Re-review C: Section VII, Appendix B and the proposed appendix

Scope: `paper/applications.tex` (VII), `paper/annexes/cores.tex` (App. B), `concrete-algorithms.tex`, and in Lean `CredProofs/Paper/Concrete/*.lean`, `CredProofs/Schemes/*.lean` and the Model definitions they use (`Model/Service.lean`, `Model/Replay.lean`, `Model/Interleaved.lean`). I reviewed by reading only. Nothing was built.

**Overall:** most of the Section VII rework landed. Row 4 is now a real (Sign, Verify) game. The verification cap and the oracle caps are derived. The keyed five-test union and split are stated. The App. B rates are stated on concrete programs at the App. B inputs, and the one-pass t/r is derived. What is still open: the signing oracle is not tied to the scheme (this weakens F8), there are no probes or non-vacuity witnesses (F15), `dateView` is still partly a tautology (F13), the BBS filters are only half justified (A1), and three small new issues.

---

## 1. Open items (most serious first)

### 1.1 F8: PARTIAL. The signing oracle `x.issue` is unconstrained, so "public reporter" can be bypassed

- **What was fixed.**
  - `auxiliary` is now a constructed program. It uses `x.initial pk`, the signing oracle `x.issue k m` and `x.convert pk m sig`, and nothing else from the key (Schemes/Accounting.lean:88-94).
  - `publish` is now `registration.publish`, which encodes the group image of `sk k` (Schemes/Provider.lean:44-48; Accounting.lean:84).
  - `report` sees only the issuer image, the nonce, the `Run` and the attempts, never the entitled log (Accounting.lean:195; Model/Replay.lean:56).
  - `judge` is pinned to `game.verify` through `policy` (Installation.lean:17-21).
- **What is still open.**
  - `x.issue : Key → Request → Law (Option Credential)` is a free field (Accounting.lean:57), and `base.Credential` is an abstract type (Model/Service.lean:25). Nothing links `x.issue k` to `registration.sk k`, `PS.issue`, `BBS.draw` or `Keyed.issue`. Neither `fits` nor `policy` does (Provider.lean:34-40; Installation.lean:13-23).
  - So an installation whose credentials carry `k` satisfies every hypothesis. The "public" provider then reads the key through its Sign oracle, and `R_X` is not an unforgeability advantage against the scheme's signer. That is the exact concern F8 raised.
  - The same applies to the delayed signing calls inside `Multiple.fill` (Schemes/Multiple.lean:71-81).
- **Fix.** Add to `policy` (or to `Provider`) a signer field derived from `sk` (PS.issue / BBS.draw / Keyed.issue at the registered bases), with `x.issue k q = encode <$> signer (sk k) (vec (x.row q))`. Alternatively, require `Credential` to be decodable into the scheme's signature type, with no other content.

### 1.2 F15: PARTIAL. No probes and no non-vacuity witness for `afterShows`

- **What was fixed.** The orphan list is resolved. `PS.issue`, `PS.blind`, `Keyed.points/transcripts/enroll/readyCoin`, `BBS.totalDomain/coincidence`, `Auxiliary.report`, `psCheck/bbsCheck/sharpCheck`, Transcripts and `Readers.readTwice` are now reached from statements (Honest*.lean, Provider.lean, Native.lean:179-219, Issuers.lean:69-94). The dead definitions were removed (delta.tsv).
- **What is still open.**
  - No probe file instantiates any concrete statement at the real types.
  - No concrete `Installation` (PS, BBS, keyed or multiple) is constructed. So nothing shows that the hypotheses of `Prop.afterShows` are jointly satisfiable. The paper claims non-vacuity in several places:
    - "non-vacuous live signing" (applications.tex:189-190);
    - "non-vacuous support" (applications.tex:249; recovery.tex:324-325);
    - "Feasible draws" (recovery.tex:269);
    - row 4 `sampled_feasible` (recovery.tex:344).
  - The sampler lemmas are stand-alone: `Issuers.sampler`, `linkedSample`, `registeredCoin`, `bbsRefusal` and `keyedRefusal`. None is connected to the `supply` and `splitting` hypotheses of `afterShows`, which talk about `x.initial`/`x.issue` (Installation.lean:27-32, 58). The U18 link that R3 asked for ("BBS row instantiates `supply` with `BBS.supply`") is still absent.

### 1.3 F13: PARTIAL (minor). `Native.dateView` is still half tautological

- `Layout.commonRecord` was removed (delta.tsv). That half is fixed.
- `dateView` (Native.lean:44-56):
  - The first two conjuncts now say something real: the payload does not depend on the challenge. But that only repeats the second conjunct of `dateAccepted` (Native.lean:39).
  - The third conjunct follows from `decode w = decode v` by congruence.
  - The tags `left : T` and `right : U` are discarded (`ask₁.2`), so "oracle tags may differ" has no content.
  - "Given a successful BBS return" (cores.tex:46-47) is not expressed.
- The paper sentence is itself close to definitional. Either drop `dateView` or have it state that the full addresses `(tag, payload)` differ while the views agree.

### 1.4 A1: PARTIAL. The BBS e=0, zero-challenge and zero-response filters are disclosed but justified circularly

- concrete-algorithms.tex:64-69 now labels them as filters specific to this experiment, beyond draft-15, with their own charges. The arithmetic holds:
  - 14+3t events of mass 1/r, plus a zero challenge of mass at most 2/r, gives (16+3t)/r ≤ the stated (18+3t)/r. For t=1 that is 21/r ≤ 2^-250.
  - This matches `Honest.bbs`/`nonzero`/`BBS.checks` (HonestCores.lean:33-63; Transcripts.lean:76-80) and `bbsRate` (Native.lean:152-165).
- The stated reason, "to keep the corresponding scalar fields nonzero", restates the filter. It does not motivate it: e=0 is harmless for BBS. Give the real reason (for example, it matches the [bbs]/[ffl] signer, or the typed scalar encoding requires it), or drop e=0 and recompute the 2/r in cores.tex:90.
- Editorial: l.64-65 and l.66-67 list zero challenges and responses twice.

### 1.5 New, minor: fixed-key bounds are claimed but not stated

applications.tex:105-106 and the table note (l.154) say "fixed-key bounds also hold". The PS, BBS and keyed "fixed key" theorems are cited at l.179 and l.196. `afterShows` requires `uniform x.keys`, and `fits` forces `Key ≃ Fˣ` (Provider.lean:36-39), so no single-key instance exists. Either state a fixed-key variant or soften the parentheticals.

### 1.6 Previously noted and still present (low)

- In `afterShows`, `r` is a free `Nat` tied to the field only by instantiation (Attribution.lean:16). Hypotheses and conclusion use the same r, so this is consistent. No hypothesis is satisfiable only at toy parameters: `bbsRate` needs `card F ≤ 2^384` and `CharP`, which BLS r meets, and `bbsGuards` hardcodes `scalarOrder`.
- `supply` (2/r and 1/r masses) and `splitting` (per-call δ) are still per-event bounds whose sums are the summands (3+2c)/r, c/r and c_cred/r of B_X (Installation.lean:27-32, 58). R3 accepted them as sampler contracts, and they are dischargeable by the stand-alone lemmas (see 1.2). `shows` (per-display distance ≤ count/r) is the simulation contract; Δ ≤ (ku+g·C(k,2))/r is derived from it.
- `Multiple.Access` passed into the switched run contains `x.showAt k` (Accounting.lean:133). Under `sim = some …` it is never called (Multiple.lean:127-128, 147-150), so this is cosmetic. Passing a sign-only access would make publicness structural.

### 1.7 Out of scope, flagged for reviewer B: `Layout.eligible` (C.A)

`Layout.eligible` (AppendixB.lean:33-49) is close to a tautology. The completeness clause (`present` succeeds when `meets`) and the soundness clause (`explains → meets`) are hypotheses, and the conclusion instantiates them. Two hypotheses are unused (`a.2 0 = b.2 0`, `x.2 3 ≤ 3`). The C.A probability bound ("acceptance and no eligible record") is not stated.

### 1.8 Proposed appendix, editorial

- Notation: `v` is the holder secret (l.72, 122), but the paper's `v` is the OVerify cap, and the appendix also uses `v_ver` (l.137). U/I/v differ from the paper's P_u/holderBase/h_u.
- OVerify (l.136-142): say that the decision is the keyed final-verifier test (structure, binding, and the keyed check with x). This is what `policy` pins at Installation.lean:20-21.

---

## 2. Status of the earlier fixes

| Item | Status | Evidence |
|---|---|---|
| F5 row 4 | **FIXED** | (1) `Profile.multiple` runs `Multiple.execute` (Accounting.lean:132-138) with typed moves `register/enroll/display/read/corrupt/verify/direct` (Multiple.lean:36-43). (2) Shared holder secret: `register` samples once and re-registering returns the same point (Multiple.lean:114-119; Roster.lean:44-48). The index is marked spent before the policy test (Multiple.lean:123-126). (3) Release is atomic: an over-cap request releases nothing and leaves the account unchanged. Otherwise the key and all live credentials are released in reverse index order, with delayed signatures materialized in increasing order and a halt on the first refusal. The account is cached and disabled (Multiple.lean:85-97; Roster.lean:19-30, 51-52). (4) OVerify: a funded request reads all four addresses, keeps the writes on rejection and returns only `.verified bit`. An over-budget request returns `.unavailable` with the table unchanged, and the signing log is untouched (Multiple.lean:105-108; Roster.lean:33-41). (5) The switched provider calls Sign (`x.issue k` through `call`/`fill`) and Verify (`x.judge k`). `judge` is pinned to `game.structureOK ∧ binds ∧ verify` (Installation.lean:17-21). Row 4 is scored on this provider. |
| F6 verification cap | **FIXED** | `Receipt.checks := t.checks` comes from the program trace (Accounting.lean:138, 189-191). It is counted only on funded verifications against `b.verify − z.checks` (Multiple.lean:106-108). `bounded` is a conclusion (Attribution.lean:25; Accounting.lean:211-212). `reporter` is now just `provider = switched` (Installation.lean:89-90). |
| F7 win per core, keyed union and split | **FIXED** | PS/BBS: test 0 is `psCheck`/`bbsCheck` (valid signature) ∧ `vec m ∉ log`, on the provider's log (Provider.lean:61-69). Keyed: `Residuals.tests` gives pair, conflict, DATE, issuer-scalar and zero-numerator (Residuals.lean:30-45). `wins = bundled`. The conclusion states the exact union, `residual ≤ split`, and B_X with `split = risk0 + (risk1+risk2) + (risk3+risk4)` (Attribution.lean:27-31; Accounting.lean:202-208). Note: the union is true by definition (`bundled = ∃ i`). The substance is in the `survives` contract (Installation.lean:78-85), which also forces the reader's `localEvent` to be empty for keyed rows, so L_loc# lives inside the provider tests. Both are acceptable. |
| F8 public reporter | **PARTIAL** | See 1.1. |
| F9 App B rates on concrete cores | **FIXED** | `psRate`, `sharpRate` and `bbsRate` run the concrete `Honest.ps/keyed/bbs` (HonestCores.lean:13-100). `Request.eligible` pins `rangeInput` with [0,40176], or `separateInput` with distinct nonzero coefficients and a valid pseudonym (Honest.lean:103-111). Results: PS (1−1/r)^t (exact); keyed (1−1/r)^{n_C+2+t} with n_C=2+t, giving 4 and 6; BBS ≤ (18+3t)/r, and ≤ 2^-250 at `scalarOrder` (Native.lean:114-165). I checked the counts against the programs. The `Showing`/`guards` forms remain as support (Native.lean:80-108). |
| F10 one-pass t/r | **FIXED** | `Privacy.onePass` (Privacy.lean:58-74) now concludes Pr[contact] ≤ \|old\|/\|F\| and the TV bound. The hypotheses are structural: occupied cells ⊆ `old`, each asked old address pins one of two uniform blindings, and the laws agree off contact. `m` is gone. `restore` keeps the prefix writes on a late refusal and suppresses on a prefix hit (OnePass.lean:16-28). |
| F13 tautologies | **PARTIAL** | `commonRecord` was removed. `dateView` is still partly tautological (see 1.3). |
| F14 (VII.B parts) | **FIXED** | (1) Joint DATE+pseudonym extraction and overlap single-opening agreement or a tested relation: `Native.joint` (Native.lean:61-76) uses `Pseudonym.both/shared/project` and `Date.compareOpening`. (2) Prepared holder (1−1/r)^{n_C+1}: `Native.preparedRate` (Native.lean:128-134), with a generating h. (3) 256-bit nonce: the last conjunct of `afterShows` (Attribution.lean:32-34). This is just a substitution of \|N\| = 2^256, as in the paper. (4) The capped (q+7)/(t+1) bound is `Recovery.capped` (Attribution.lean:62-81); the arithmetic matches (runs = q+6). |
| F15 reachability and probes | **PARTIAL** | See 1.2. |
| A1 BBS filters | **PARTIAL** | See 1.4. |
| A2 event list | **FIXED** | concrete-algorithms.tex:162-171 lists 2 + n_C + (8+n_C) + t = 14+3t events, plus a 2/r challenge, against an allowance of (18+3t)/r. This matches `bbsRate` and the 16+3t `bbsGuards`. |
| A3 decoding and word space | **FIXED** | 𝒲 = {0..2^384−1}, c = w mod r, ℓ = ⌈2^384/r⌉, κ ≤ 1/r + 2^-384 ≤ 2/r (concrete-algorithms.tex:24-29). Lean `Honest.Word = Fin(2^384)` and `decode = w.val`, with `CharP` in `bbsRate` (Honest.lean:13-19; Native.lean:158). |
| A4 keyed x ≠ 0 | **FIXED** | concrete-algorithms.tex:72. Lean `x : Fˣ` (HonestCores.lean:74; Provider.lean:26). |
| A5 OVerify and multi-credential defined | **FIXED** | concrete-algorithms.tex:121-142 matches `Multiple`/`Roster` line by line, including the over-cap denial, empty-roster key release, increasing-order materialization, spent-before-policy and forwarded direct calls. Editorial points are in 1.8. |

Previous finding #13 ("keyed forwards direct requests") is now modelled. `single` forwards keyed direct calls under budget even when admission fails (Accounting.lean:117-120), and so does `Multiple.step .direct` (Multiple.lean:109-113).

---

## 3. Faithfulness pass

### `Paper.Prop.afterShows` (Attribution.lean:13-34): MATCHES, subject to 1.1, 1.2 and 1.5

**Hypotheses, all contracts:**
- `uniform x.keys`, with `fits` forcing a bijection to the nonzero key space: the key law.
- `policy`: the prior law equals `game.first`; admission false gives `issue = none`; the row-4 judge is pinned; successful issues are `game.issued`.
- `supply` and `splitting`: sampler contracts, already accepted.
- `shows`: growth ≤ g per display, count ≤ any cover, refusal splitting, and per-display simulation distance ≤ count/r.
- `wiring`: layout given derived provenance and capacity.
- `faithful`, `randomOrder`, `resolves`: replay contracts.
- `survives`: a deterministic implication from the issuer event to a winning report.
- `reporter`: `provider = switched`, a definitional program equality.

No hypothesis bounds miss, unsupported acceptance, a win probability, the call or check counts, or Δ.

**Conclusions:**

| Claim | Lean | Rows 1–3 | Row 4 |
|---|---|---|---|
| Chain | Fresh ⊆ unsupported ≤ miss ≤ B_X | | |
| B_X | `total` = anticipated·cells/\|N\| + (q₂+extra)κ + residual + Δ + supply (Allowances.lean:86-88) | 3Q₃/\|N\| + (q₂+3)κ + R + L_loc + Δ, plus (3+2c)/r for BBS; keyed: Q₄/\|N\| + (q₂+8)κ + split + Δ + c/r | Q₄^ver/\|N\| with Q₄^ver = u+4v+4k, + c_cred/r |
| Δ_X | `exposure ≤ (k·prior + g·C(k,2))/r` (Allowances.lean:42-52) | prior = u | prior = u+4v |
| Signing caps | `bounded` | s+c / s+c+1 / s+c | s+c_cred |
| Verification cap | `bounded` | | v |
| E[T_run] | | q₂+4 / q₂+9 | q₂+9 |

Every value in this table matches tab:three-cores.

### Added or changed declarations in `Paper/Concrete`

| Declaration | Verdict | Note |
|---|---|---|
| `Native.joint` (61) | MATCHES | Overlap ordering (m₂, m₁) agrees with `Pseudonym.nym` and `Layout.overlap`. |
| `Native.psGuardRate`, `sharpGuardRate`, `bbsGuardRate` (80-108) | MATCHES | Generic support. |
| `Native.psRate`, `sharpRate`, `bbsRate` (114-165) | MATCHES | I checked the PS image and target, the BBS T₁/T₂/T_C, the keyed validity image, and the refusal and zero events. |
| `Native.preparedRate` (128) | MATCHES | |
| `Native.dateView` (44) | PAPER-IMPRECISE | Partly a tautology (see 1.3). |
| `Native.matched` (169) | MATCHES | `change` keeps m₂ + z·m₁. |
| `Native.keyedReturn` (179) | MATCHES | The honest branch of `readCore` gives tag = (r₂⁻¹/r₁)·A = S and holder = diff − shift. |
| `Native.loggedHolder` (194) | MATCHES | |
| `Native.collection` (213) | MATCHES | |
| `Issuers.linkedSample` (69) | MATCHES | (S, M−eS) = (S, xS), with S ≠ 0 since Y₀ ≠ 0 avoids a zero numerator. Refusal is exactly 2/\|F\|. Not linked to `Installation` (see 1.2). |
| `Issuers.registeredCoin` (86) | MATCHES | Pr[e ≠ −x] = Pr[e ≠ 0] under a uniform draw. |
| `Privacy.onePass` (58) | MATCHES | |
| `Recovery.entries` (39) | MATCHES | Docstring fixed (F17). |
| `Recovery.capped` (62) | MATCHES | App. C. |
| `Layout.eligible` (AppendixB 33) | PAPER-IMPRECISE | Close to a tautology; out of scope (see 1.7). |
| Concrete algorithms vs appendix | MATCHES | `PS.issue/blind`, `BBS.response/points/respond/reconstruct/checks`, `Keyed.issue/points/reconstruct/coreChecks`, Date, Pseudonym. |
