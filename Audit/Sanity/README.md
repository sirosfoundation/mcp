# Statement exercises through CR-9

[Cases.tsv](Cases.tsv) maps every draft proposition to an example and describes the question it tests. Run `bash Audit/Sanity/run.sh` after building the library. No module in the statement closure imports these tests.

* Positive cases instantiate the binders and check consistency of the premises, or exercise the resulting proposition on a concrete input. A checked example need not cover every admitted installation. Matrix cases are reductions of the indexed definition, checked separately by the audit.
* Negative cases keep the other hypotheses and refute the selected conclusion. There are 15 for named claims with removable premises and an extra polynomial-pseudonym test. The two constructive separations have their own positive examples. [Support](Support.lean) checks that the specialization does not depend on a proof of the claim.
* The [after-shows test](Attribution.lean) drops only the random-order requirement. An empty partner search on a four-word space gives miss probability one against an allowance of three quarters. The positive example realizes the delayed provider by equality of programs.
* [Issuers](Issuers.lean) exercises a three-element instance of the BBS private supplier. The [finite checks](finite.py) independently verify arithmetic including the BLS order and the full example interval. Neither discharges the general BLS sampler claim.
* [Check](Check.lean) inspects the stored test declarations and their axiom dependencies. Build or test failures must be investigated without exempting generated declarations.

CR-9 covers 111 positive entries. The [new test](Small.lean#L127) checks the fixed submission at each public setup bit directly against the statement, independently of its proof. The CR-8 run covered 110 positive entries. Three instantiate the registration decompositions unconditionally. The R3 run covered 107 positive entries. Some are premise checks or exercise a designated projection rather than an entire conclusion. The sixteen primary drops include all fifteen named results with removable premises. Prop.bit and Prop.flag are fixed examples. The extra C17 check in Attribution drops the layout bound with self-exclusion and verifies a contradiction on a singleton word space. MultipleTest checks registration, release, rejection, a repeated read, the verification cap and split rows. Check scans all 26 imported test modules.

The optional [constructor comparison](../CompareTypes.lean) diagnoses a change of compiler settings. It is intentionally strict about compiler auxiliaries and exits nonzero on any difference. Its complete result is recorded in [the R3 report](../../Evidence/R3/Response.md). The regular audit must pass unchanged.

### Joint premise checks

[Attribution](Attribution.lean) specializes the complete premise list for PS. [RowChecks](RowChecks.lean) does the same for BBS, keyed and multiple. All four use the registered signing operation at a point mass. The PS field has order two. The BBS field has order three. The two keyed examples use distinct nonzero bases in a two-dimensional module over the field of order two.

[Rows](Rows.lean) makes one direct signing request. The final packet is the success bit in the three additional games. Successful requests put the same row in the entitled ledger. The public BBS case has three verifier reads. The keyed cases have four collection reads and four verifier reads. [RowCoins](RowCoins.lean) checks BBS admission and the supplier law, the exact splitting laws and the statistical costs. In the binary example the coin and the signing attempt succeed on opposite atoms with equal mass.

These controllers do not ask for a display. Their display routines are identical constant notices preserving any input table. [MultipleTest](MultipleTest.lean) separately exercises registration, disclosure and typed verification. None of these checks asserts a BLS instantiation or proves the general implication.
