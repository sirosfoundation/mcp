; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; DR-TOP, non-vacuity, items 2 and 3. Item 2: the transcript pairs of DR-TOP's hypothesis
; a3b-transcript-pairs-p (../envelope/verifier.lisp) on a presentation that present (A.7.1.11)
; produced. The first transcripts are the presentation's own: the BBS proof of credential k (from
; bbs_proof, A.7.1.11) and the range proof of entry p (from DateRangeProve, A.7.3.7.4); the second
; are the same provers rewound: ProofFinalize with ProofGen's ProofInit at the second challenge
; of ../../cd10/witness.lisp (cd10-rewound-proof at cd10-second-challenge), and the range proof
; with range_proof_gen's digits, openings and masks at a second challenge (rp-honest-proof,
; ../range/honest.lisp). One commitment ties them: D, the commitment of view p, is commitment
; b = position(c_idx, j) of the BBS proof of credential k.
;
; Definitions (witness constructions, no hypotheses):
;  dr-top-rewound-bbs-proof (cred, ph, states, rands, attempt-rngs)  the rewound BBS proof: the
;      attempt of bbs_proof whose ProofGen returned the proof (ev-good-attempt, ../envelope/
;      honest.lisp), its ProofInit, ProofFinalize at cd10-second-challenge;
;  dr-top-second-range-challenge (c)  1, or 2 if c = 1: a canonical challenge other than c;
;  dr-top-rewound-range-proof (input, params, rng, proof)  the honest range proof
;      (rp-honest-proof) of DateRangeProve's statement for INPUT and PARAMS, with its randomness
;      RNG, at the second challenge of PROOF's challenge;
;  dr-top-witness-bbs1, -rp1 (issuers, request, presentation, p)  the presentation's own BBS proof
;      of credential k (the credential of entry p) and its own plugin proof p, as
;      parse_presentation returns them;
;  dr-top-witness-bbs2, -rp2  their rewound twins, from present's arguments.
;
; Theorems:
;  dr-top-witness-pairs  under EV-C's hypotheses (slots from prepare_credential, date-range
;      provers, credential positions natural), whenever present returns a presentation, for every
;      plugin entry p: a3b-transcript-pairs-p holds for the presentation, p and the four
;      transcripts above; and D, the first commitment of view p, is commitment
;      position(c_idx, j) of the presentation's BBS proof of credential k (j the message index
;      of the entry's attribute);
;  dtw-bbs-pair  the BBS conjuncts for the proof of bbs_proof and its rewound twin, on the
;      ProofVerify inputs of verify_presentation (from cd10-witness and CD-9 (b)).
; Hypotheses: only EV-C's and that present returns a presentation; no hypothesis on hashes or
; points: ProofGen's and range_proof_gen's success, and so the generators', follow from
; present's.
;
; Item 3: a present call that returns a presentation, and DR-TOP's hypotheses together.
; The instance (definitions dr-witness-*): one credential with issuer parameters (pk, schema),
; the schema "example" with one attribute birth_date (Scalars, date-packed, one message of 17
; bits), messages (m), any signature; the request (audience "verifier.example", a 16-octet
; nonce, the credential request (pk, schema_digest(schema), no disclosure), one plugin entry
; ("date-range/1", 0, birth_date, params)); slots[0] = prepare_credential(credential,
; committed_attributes(request, 0, schema), rng); provers ("date-range/1"); any randomness.
; The one hypothesis on the abstract model, (P): bbs_proof(credential, ph, states,
; slot.commitment_rands, bbs_rngs[0]) returns a proof (dr-witness-bbs-proof). The success of
; ProofGen depends on hash values of abstract point encodings (the challenge must be nonzero and
; no response zero) and on the abstract pairing, which the model cannot decide (G-1); everything
; else is an input condition. Theorems:
;  dr-top-witness-present  for any 96-octet pk, any signature and randomness, params an octet
;      string that date_range_setup accepts, m a natural in [lo, hi] and min_window at most
;      hi - lo + 1: if (P), present returns a presentation (an octet string). (P) gives
;      PrecomputeCommitment's success (ProofGen's compute_commitments needs one rand per
;      committed index, which a failed prepare_credential does not supply), hence the
;      generators'; the BBS proof carries PrecomputeCommitment's commitments (CD-9 (b), CD-7
;      (c)) and has at most MAX_BBS_PROOF octets; DateRangeProve returns a proof (rp-3-date-proves);
;      the encodings stay within their limits;
;  dr-top-witness  on the same inputs, if (P): every hypothesis of dr-top holds for registry
;      ("date-range/1"), issuers (issuer_params), the request, the presentation, p = 0 and the
;      transcripts of dr-top-witness-pairs (verify_presentation accepts by EV-C);
;  dr-top-witness-age, dr-top-witness-k1  the instances with params = encode_date_params(NONE,
;      2008-11-29) ((lo, hi) = (0, 40514), k(n) = 16 digits; m = pack_date(1990-05-17) = 33620;
;      min_window 372, the default) and params = encode_date_params(2000-01-01, 2000-01-02)
;      ((lo, hi) = (37200, 37201), k(n) = 1; m = 37200; min_window 1): if (P), present returns
;      a presentation and every hypothesis of dr-top holds.
; So DR-TOP is non-vacuous relative to (P): its hypotheses are jointly satisfiable whenever the
; honest BBS prover succeeds once. An absolute witness would need a concrete instance through
; SHA-256, the envelope and ProofGen.
; Proof outline. ev-c-present-facts (../envelope/completeness.lisp) gives the parse of the
; presentation and verifier_statements on it; the loops of present give, at credential k, the
; BBS proof of bbs_proof (the attempt whose ProofGen succeeded: ev-good-attempt) and, at entry
; p, DateRangeProve's proof on committed_input of the prepared slot, whose view is view p
; (EV-3' (d)). The BBS pair is cd10-witness on that ProofGen call (its disclosed messages and
; commitments are verify_presentation's by EV-3' (b) and CD-9 (b)); the range pair is
; rp-4-witness at range_proof_gen's own challenge c (RP-6: the parse of the proof returns c)
; and at the second challenge, with C' = D - Y0 lo = Y0 (m - lo) + Y1 s (the opening of the
; committed message, ev-input-message-opens). Several lemmas local to the books used are
; restated here (dtw-*), as in ../../cd10/witness.lisp.

(in-package "ETSI-CD")

(include-book "top-witness")
(include-book "../envelope/completeness")
(include-book "../../cd10/witness")
(local (include-book "std/lists/nth" :dir :system))

(local (in-theory (disable mm-commitment-generators (:e mm-commitment-generators)
                           (:e mm-create-generators))))

;; =============================================================================================
;; Definitions
;; =============================================================================================

(defun dr-top-rewound-bbs-proof (cred ph states rands attempt-rngs)
  (let* ((ip (a7-cred-issuer-params cred))
         (pk (a7-ip-pk ip))
         (signature (a7-cred-signature cred))
         (header (a7-credential-header ip))
         (messages (a7-cred-messages cred))
         (types (a7-schema-message-types (a7-ip-schema ip)))
         (i (ev-good-attempt 1 pk signature header ph messages types states rands attempt-rngs))
         (rng (nth (- i 1) attempt-rngs))
         (c2 (cd10-second-challenge pk signature header ph messages types states rands rng)))
    (cd10-rewound-proof pk signature header messages types states rands rng c2)))

(defun dr-top-second-range-challenge (c)
  (if (equal c 1) 2 1))

(defun dr-top-rewound-range-proof (input params rng proof)
  (let* ((setup (dr-date-range-setup (a7-ci-attribute input) params))
         (lo (nth 0 setup))
         (hi (nth 1 setup))
         (msg (nth 0 (a7-ci-messages input)))
         (n (- hi lo))
         (c (nth 0 (rp-parse-proof proof (len (rp-range-bases n))))))
    (rp-honest-proof n (- (a7-cm-value msg) lo) (a7-cm-opening msg) rng
                     (dr-top-second-range-challenge c))))

(defun dr-top-witness-bbs1 (issuers request presentation p)
  (let ((k (a7-pe-credential (nth p (a7-req-plugins request)))))
    (a7-pc-bbs-proof (nth k (nth 0 (a7-parse-presentation presentation issuers request))))))

(defun dr-top-witness-rp1 (issuers request presentation p)
  (nth p (nth 1 (a7-parse-presentation presentation issuers request))))

(defun dr-top-witness-bbs2 (request credentials slots bbs-rngs p)
  (let* ((k (a7-pe-credential (nth p (a7-req-plugins request))))
         (cred (nth k credentials)))
    (dr-top-rewound-bbs-proof cred (a7-presentation-header request)
                              (a7-disclosure-states request k
                                                    (a7-ip-schema (a7-cred-issuer-params cred)))
                              (a7-slot-commitment-rands (nth k slots))
                              (nth k bbs-rngs))))

(defun dr-top-witness-rp2 (request credentials slots plugin-rngs presentation p)
  (let* ((pe (nth p (a7-req-plugins request)))
         (k (a7-pe-credential pe))
         (input (a7-committed-input (nth k slots) (nth k credentials) k (a7-pe-attribute pe))))
    (dr-top-rewound-range-proof input (a7-pe-params pe) (nth p plugin-rngs)
                                (dr-top-witness-rp1 (a7-issuers-of credentials) request
                                                    presentation p))))

;; =============================================================================================
;; The BBS pair
;; =============================================================================================

;; The attempt of bbs_proof whose ProofGen returned the proof (as honest.lisp's local
;; ev-bbs-proof-attempts-witness).
(local
 (defthm dtw-bbs-proof-attempts-witness
   (let* ((i (ev-good-attempt attempt pk signature header ph messages types states rands
                              attempt-rngs))
          (res (cd7-proof-gen pk signature header ph messages types states rands
                              (nth (- i 1) attempt-rngs))))
     (implies (not (mm-failp (a7-bbs-proof-attempts attempt pk signature header ph messages
                                                    types states rands attempt-rngs)))
              (and (not (mm-failp res))
                   (equal (a7-bbs-proof-attempts attempt pk signature header ph messages types
                                                 states rands attempt-rngs)
                          (car res)))))
   :rule-classes nil
   :hints (("Goal" :induct (ev-good-attempt attempt pk signature header ph messages types
                                            states rands attempt-rngs)
            :in-theory (e/d (mm-failp) (cd7-proof-gen))))))

;; ProofGen returned a proof, so messages_to_scalars succeeded.
(local
 (defthm dtw-proof-gen-scalars
   (implies (not (mm-failp (cd7-proof-gen pk signature header ph messages message-types
                                          message-disclosures precomputed-rands rng)))
            (not (mm-failp (mm-messages-to-scalars messages message-types *mm-api-id*))))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (cd7-proof-gen mm-failp)
                                   (cd7-core-proof-gen mm-messages-to-scalars
                                    mm-disclosure-indexes mm-create-generators))))))

;; bbs_proof returned a proof: it is ProofGen's at the good attempt.
(local
 (defthm dtw-bbs-proof-is-proof-gen
   (let* ((ip (a7-cred-issuer-params cred))
          (pk (a7-ip-pk ip))
          (signature (a7-cred-signature cred))
          (header (a7-credential-header ip))
          (messages (a7-cred-messages cred))
          (types (a7-schema-message-types (a7-ip-schema ip)))
          (i (ev-good-attempt 1 pk signature header ph messages types states rands attempt-rngs))
          (res (cd7-proof-gen pk signature header ph messages types states rands
                              (nth (- i 1) attempt-rngs))))
     (implies (not (mm-failp (a7-bbs-proof cred ph states rands attempt-rngs)))
              (and (not (mm-failp res))
                   (equal (a7-bbs-proof cred ph states rands attempt-rngs) (car res)))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance dtw-bbs-proof-attempts-witness
                             (attempt 1)
                             (pk (a7-ip-pk (a7-cred-issuer-params cred)))
                             (signature (a7-cred-signature cred))
                             (header (a7-credential-header (a7-cred-issuer-params cred)))
                             (messages (a7-cred-messages cred))
                             (types (a7-schema-message-types
                                     (a7-ip-schema (a7-cred-issuer-params cred))))))
            :in-theory (union-theories (theory 'minimal-theory) '(a7-bbs-proof))))))

;; The arguments of bbs_proof's ProofGen for CRED, as hint abbreviations.
(local (defmacro dtw-pk () '(a7-ip-pk (a7-cred-issuer-params cred))))
(local (defmacro dtw-sig () '(a7-cred-signature cred)))
(local (defmacro dtw-hdr () '(a7-credential-header (a7-cred-issuer-params cred))))
(local (defmacro dtw-msgs () '(a7-cred-messages cred)))
(local (defmacro dtw-types ()
         '(a7-schema-message-types (a7-ip-schema (a7-cred-issuer-params cred)))))
(local (defmacro dtw-rng ()
         '(nth (- (ev-good-attempt 1 (dtw-pk) (dtw-sig) (dtw-hdr) ph (dtw-msgs) (dtw-types) states
                                   rands attempt-rngs)
                  1)
               attempt-rngs)))

(local
 (defthm dtw-select-disclosed
   (implies (and (equal (len types) (len messages))
                 (equal (mm-disclosure-indexes states (len types)) (list d c)))
            (equal (mm-select messages (car (mm-disclosure-indexes states (len messages))))
                   (mm-select messages d)))
   :rule-classes nil))

;; The BBS conjuncts of a3b-transcript-pairs-p for the proof of bbs_proof and its rewound twin,
;; on the ProofVerify inputs of verify_presentation: the disclosed values select(messages, d_idx)
;; and the commitments the proof carries.
(defthm dtw-bbs-pair
  (let* ((ip (a7-cred-issuer-params cred))
         (schema (a7-ip-schema ip))
         (mi (a7-message-indexes request k schema))
         (proof (a7-bbs-proof cred ph states rands attempt-rngs))
         (proof2 (dr-top-rewound-bbs-proof cred ph states rands attempt-rngs))
         (pk (a7-ip-pk ip))
         (header (a7-credential-header ip))
         (values (mm-select (a7-cred-messages cred) (nth 1 mi)))
         (commitments (nth 8 (octets-to-proof proof)))
         (types (a7-schema-message-types schema)))
    (implies (and (equal states (a7-disclosure-states request k schema))
                  (not (mm-failp proof))
                  (a7-valid-schema schema))
             (and (cd10-checks-and-pairing pk proof header ph values commitments types states)
                  (cd10-checks-and-pairing pk proof2 header ph values commitments types states)
                  (equal (cd10-init-res pk proof header values types states)
                         (cd10-init-res pk proof2 header values types states))
                  (not (equal (nth 10 (octets-to-proof proof))
                              (nth 10 (octets-to-proof proof2)))))))
  :rule-classes nil
  :hints (("Goal"
           :use (dtw-bbs-proof-is-proof-gen
                 (:instance cd10-witness
                            (pk (dtw-pk)) (signature (dtw-sig)) (header (dtw-hdr))
                            (messages (dtw-msgs)) (message-types (dtw-types))
                            (message-disclosures states) (precomputed-rands rands)
                            (rng (dtw-rng)))
                 (:instance cd9-b-proof-gen-verify
                            (pk (dtw-pk)) (signature (dtw-sig)) (header (dtw-hdr))
                            (messages (dtw-msgs)) (message-types (dtw-types))
                            (message-disclosures states) (precomputed-rands rands)
                            (rng (dtw-rng)))
                 (:instance dtw-proof-gen-scalars
                            (pk (dtw-pk)) (signature (dtw-sig)) (header (dtw-hdr))
                            (messages (dtw-msgs)) (message-types (dtw-types))
                            (message-disclosures states) (precomputed-rands rands)
                            (rng (dtw-rng)))
                 (:instance mm-messages-to-scalars-shape
                            (messages (dtw-msgs)) (message-types (dtw-types))
                            (api-id *mm-api-id*))
                 (:instance ev-3-indexes-are-disclosure-indexes
                            (schema (a7-ip-schema (a7-cred-issuer-params cred))))
                 (:instance dtw-select-disclosed
                            (types (dtw-types)) (messages (dtw-msgs))
                            (d (nth 1 (a7-message-indexes
                                       request k (a7-ip-schema (a7-cred-issuer-params cred)))))
                            (c (nth 0 (a7-message-indexes
                                       request k (a7-ip-schema (a7-cred-issuer-params cred)))))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(dr-top-rewound-bbs-proof)))))

;; =============================================================================================
;; The range pair
;; =============================================================================================

;; DateRangeProve returned a proof: what it checked, and the proof is range_proof_gen's (as
;; ../range/completeness.lisp's local rp-3-prove-facts, with m <= hi).
(local
 (defthm dtw-prove-facts
   (let* ((setup (dr-date-range-setup (a7-ci-attribute input) params))
          (lo (nth 0 setup))
          (hi (nth 1 setup))
          (msg (nth 0 (a7-ci-messages input)))
          (m (a7-cm-value msg))
          (s (a7-cm-opening msg))
          (d (a7-cm-commitment msg))
          (proof (dr-date-range-prove mw ec input params rng)))
     (implies (not (mm-failp proof))
              (and (not (equal setup :invalid))
                   (equal (len (a7-ci-messages input)) 1)
                   (mm-canonical-scalar s)
                   (<= lo m)
                   (<= m hi)
                   (equal proof
                          (rp-range-proof-gen *dr-instance* (- hi lo) (- m lo) s
                                              (list ec (a7-attr-name (a7-ci-attribute input))
                                                    params lo hi d)
                                              rng)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable dr-date-range-setup rp-range-proof-gen)))))

;; range_proof_gen returned a proof, so the generators succeeded.
(local
 (defthm dtw-gens-ok
   (implies (not (mm-failp (rp-range-proof-gen inst n v s binding rng)))
            (not (mm-failp (mm-commitment-generators *mm-api-id*))))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable rp-range-digits rp-range-bases rp-digit-rands rp-masks
                                       rp-digit-commitments rp-a-points rp-b-points
                                       rp-range-challenge rp-responses rp-proof-to-octets)))))

;; range_proof_gen's proof is the honest proof at its own challenge.
(local
 (defthm dtw-gen-is-honest
   (let ((proof (rp-range-proof-gen inst n v s binding rng)))
     (implies (not (mm-failp proof))
              (equal proof
                     (rp-honest-proof n v s rng (nth 0 (rp-gen-tuple inst n v s binding rng))))))
   :rule-classes nil
   :hints (("Goal" :use rp-6-gen-encoding
            :in-theory (e/d (rp-honest-proof rp-gen-tuple)
                            (rp-range-proof-gen rp-range-digits rp-range-bases rp-digit-rands
                             rp-masks rp-digit-commitments rp-a-points rp-b-points
                             rp-range-challenge rp-responses rp-proof-to-octets))))))

;; C' = D - Y0 lo = Y0 (m - lo) + Y1 s for D = Y0 m + Y1 s (as rp-3-c-prime).
(local
 (defthm dtw-c-prime
   (implies (and (mm-g1p y0) (mm-g1p y1) (integerp m) (integerp s) (integerp lo)
                 (equal d (mm-g1-add (mm-g1-mul y0 m) (mm-g1-mul y1 s))))
            (equal (mm-g1-sub d (mm-g1-mul y0 lo))
                   (mm-g1-add (mm-g1-mul y0 (- m lo)) (mm-g1-mul y1 s))))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable g1-algebra-rules)))))

;; view(input): its attribute and, for one message, its commitment.
(local
 (defthm dtw-view-facts
   (implies (equal (len (a7-ci-messages input)) 1)
            (and (equal (a7-cv-attribute (a7-view input)) (a7-ci-attribute input))
                 (equal (nth 0 (a7-cv-commitments (a7-view input)))
                        (a7-cm-commitment (nth 0 (a7-ci-messages input))))
                 (consp (a7-ci-messages input))))
   :rule-classes nil
   :hints (("Goal" :expand ((a7-cm-commitments (a7-ci-messages input))
                            (a7-cm-commitments (nth 2 input)))))))

(local
 (defthm dtw-slot-not-fail-when-input
   (implies (not (equal (a7-committed-input slot credential k attribute) :invalid))
            (not (mm-failp slot)))
   :rule-classes nil
   :hints (("Goal" :in-theory (enable mm-failp)))))

(local
 (defthm dtw-second-range-challenge
   (implies (mm-canonical-scalar c)
            (and (mm-canonical-scalar (dr-top-second-range-challenge c))
                 (not (equal c (dr-top-second-range-challenge c)))))
   :rule-classes nil))

;; The core: the honest proofs at c and at the second challenge satisfy the range conjuncts,
;; for C' named and the first proof named.
(local
 (defthm dtw-range-core
   (let* ((gens (mm-commitment-generators *mm-api-id*))
          (y0 (nth 0 gens))
          (y1 (nth 1 gens))
          (kk (len (rp-range-bases n)))
          (proof2 (rp-honest-proof n v s rng (dr-top-second-range-challenge c)))
          (t1 (rp-parse-proof proof kk))
          (t2 (rp-parse-proof proof2 kk)))
     (implies (and (equal (rp-honest-proof n v s rng c) proof)
                   (equal (mm-g1-add (mm-g1-mul y0 v) (mm-g1-mul y1 s)) cp)
                   (integerp n) (<= 1 n) (< n (expt 2 32))
                   (integerp v) (<= 0 v) (<= v n)
                   (integerp s)
                   (mm-canonical-scalar c)
                   (not (mm-failp gens)))
              (and (rp-checks-but-challenge cp n proof)
                   (rp-checks-but-challenge cp n proof2)
                   (equal (nth 1 t1) (nth 1 t2))
                   (equal (rp-recompute-a (nth 1 t1) (nth 2 t1) (nth 0 t1) y0 y1)
                          (rp-recompute-a (nth 1 t2) (nth 2 t2) (nth 0 t2) y0 y1))
                   (equal (rp-recompute-b (nth 1 t1) (nth 2 t1) (nth 0 t1) y1)
                          (rp-recompute-b (nth 1 t2) (nth 2 t2) (nth 0 t2) y1))
                   (not (equal (nth 0 t1) (nth 0 t2))))))
   :rule-classes nil
   :hints (("Goal"
            :use (dtw-second-range-challenge
                  (:instance rp-4-witness (c2 (dr-top-second-range-challenge c))))
            :in-theory (theory 'minimal-theory)))))

;; range_proof_gen's challenge is the challenge of the parse of its proof.
(local
 (defthm dtw-gen-parse-challenge
   (let ((proof (rp-range-proof-gen inst n v s binding rng)))
     (implies (and (not (mm-failp proof))
                   (integerp s))
              (and (equal (nth 0 (rp-parse-proof proof (len (rp-range-bases n))))
                          (nth 0 (rp-gen-tuple inst n v s binding rng)))
                   (mm-canonical-scalar (nth 0 (rp-gen-tuple inst n v s binding rng))))))
   :rule-classes nil
   :hints (("Goal" :use (rp-6-gen-parse rp-6-gen-encoding rp-range-bases-shape)
            :in-theory (union-theories (theory 'minimal-theory) '(rp-tuple-p))))))

;; Arithmetic of DateRangeProve's values (as rp-3-date-arith-2).
(local
 (defthm dtw-arith
   (implies (and (natp lo) (natp hi) (< lo hi) (< hi (expt 2 32))
                 (integerp m) (<= lo m) (<= m hi))
            (and (integerp lo)
                 (integerp (- hi lo)) (<= 1 (- hi lo)) (< (- hi lo) (expt 2 32))
                 (integerp (- m lo)) (<= 0 (- m lo)) (<= (- m lo) (- hi lo))))
   :rule-classes nil))

(local
 (defthm dtw-integerp-when-canonical
   (implies (mm-canonical-scalar x) (integerp x))
   :rule-classes nil))

;; Abbreviations for the hints below: DateRangeProve's values on INPUT ...
(local (defmacro dtw-lo* () '(nth 0 (dr-date-range-setup (a7-ci-attribute input) params))))
(local (defmacro dtw-hi* () '(nth 1 (dr-date-range-setup (a7-ci-attribute input) params))))
(local (defmacro dtw-m* () '(a7-cm-value (nth 0 (a7-ci-messages input)))))
(local (defmacro dtw-s* () '(a7-cm-opening (nth 0 (a7-ci-messages input)))))
(local (defmacro dtw-d* () '(a7-cm-commitment (nth 0 (a7-ci-messages input)))))
(local (defmacro dtw-binding* ()
         '(list ec (a7-attr-name (a7-ci-attribute input)) params (dtw-lo*) (dtw-hi*) (dtw-d*))))
;; ... and on the committed input of a slot.
(local (defmacro dtw-in () '(a7-committed-input slot cred k attribute)))
(local (defmacro dtw-lo () '(nth 0 (dr-date-range-setup (a7-ci-attribute (dtw-in)) params))))
(local (defmacro dtw-hi () '(nth 1 (dr-date-range-setup (a7-ci-attribute (dtw-in)) params))))
(local (defmacro dtw-m () '(a7-cm-value (nth 0 (a7-ci-messages (dtw-in))))))
(local (defmacro dtw-s () '(a7-cm-opening (nth 0 (a7-ci-messages (dtw-in))))))
(local (defmacro dtw-d () '(a7-cm-commitment (nth 0 (a7-ci-messages (dtw-in))))))
(local (defmacro dtw-y0 () '(nth 0 (mm-commitment-generators *mm-api-id*))))
(local (defmacro dtw-y1 () '(nth 1 (mm-commitment-generators *mm-api-id*))))
(local (defmacro dtw-binding ()
         '(list ec (a7-attr-name (a7-ci-attribute (dtw-in))) params (dtw-lo) (dtw-hi) (dtw-d))))
;; The core with DateRangeProve's values as variables: the bounds LO, HI, the message M, its
;; opening S and commitment D, the proof and its challenge C.
(local
 (defthm dtw-range-abstract
   (let* ((gens (mm-commitment-generators *mm-api-id*))
          (y0 (nth 0 gens))
          (y1 (nth 1 gens))
          (c-prime (mm-g1-sub d (mm-g1-mul y0 lo)))
          (n (- hi lo))
          (kk (len (rp-range-bases n)))
          (proof2 (rp-honest-proof n (- m lo) s rng
                                   (dr-top-second-range-challenge
                                    (nth 0 (rp-parse-proof proof kk)))))
          (t1 (rp-parse-proof proof kk))
          (t2 (rp-parse-proof proof2 kk)))
     (implies (and (natp lo) (natp hi) (< lo hi) (< hi (expt 2 32))
                   (integerp m) (<= lo m) (<= m hi)
                   (mm-canonical-scalar s)
                   (not (mm-failp gens))
                   (equal d (mm-g1-add (mm-g1-mul y0 m) (mm-g1-mul y1 s)))
                   (equal (rp-honest-proof (- hi lo) (- m lo) s rng c) proof)
                   (equal (nth 0 (rp-parse-proof proof kk)) c)
                   (mm-canonical-scalar c))
              (and (rp-checks-but-challenge c-prime n proof)
                   (rp-checks-but-challenge c-prime n proof2)
                   (equal (nth 1 t1) (nth 1 t2))
                   (equal (rp-recompute-a (nth 1 t1) (nth 2 t1) (nth 0 t1) y0 y1)
                          (rp-recompute-a (nth 1 t2) (nth 2 t2) (nth 0 t2) y0 y1))
                   (equal (rp-recompute-b (nth 1 t1) (nth 2 t1) (nth 0 t1) y1)
                          (rp-recompute-b (nth 1 t2) (nth 2 t2) (nth 0 t2) y1))
                   (not (equal (nth 0 t1) (nth 0 t2))))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance cd3-commitment-generators-facts (api-id *mm-api-id*))
                  (:instance dtw-arith)
                  (:instance dtw-integerp-when-canonical (x s))
                  (:instance dtw-c-prime (y0 (dtw-y0)) (y1 (dtw-y1)))
                  (:instance dtw-range-core
                             (n (- hi lo)) (v (- m lo))
                             (cp (mm-g1-sub d (mm-g1-mul (dtw-y0) lo)))))
            :in-theory (theory 'minimal-theory)))))

;; DateRangeProve returned a proof: its checks, and the proof is the honest proof at its
;; challenge, which is the challenge of its parse.
(local
 (defthm dtw-date-prove-honest
   (let* ((setup (dr-date-range-setup (a7-ci-attribute input) params))
          (lo (nth 0 setup))
          (hi (nth 1 setup))
          (msg (nth 0 (a7-ci-messages input)))
          (m (a7-cm-value msg))
          (s (a7-cm-opening msg))
          (d (a7-cm-commitment msg))
          (proof (dr-date-range-prove mw ec input params rng))
          (binding (list ec (a7-attr-name (a7-ci-attribute input)) params lo hi d))
          (c (nth 0 (rp-gen-tuple *dr-instance* (- hi lo) (- m lo) s binding rng))))
     (implies (not (mm-failp proof))
              (and (not (equal setup :invalid))
                   (natp lo) (natp hi) (< lo hi) (< hi (expt 2 32))
                   (equal (len (a7-ci-messages input)) 1)
                   (mm-canonical-scalar s)
                   (<= lo m) (<= m hi)
                   (not (mm-failp (mm-commitment-generators *mm-api-id*)))
                   (equal (rp-honest-proof (- hi lo) (- m lo) s rng c) proof)
                   (equal (nth 0 (rp-parse-proof proof (len (rp-range-bases (- hi lo))))) c)
                   (mm-canonical-scalar c))))
   :rule-classes nil
   :hints (("Goal"
            :use (dtw-prove-facts
                  (:instance dt-setup-range (attr (a7-ci-attribute input)))
                  (:instance dtw-integerp-when-canonical
                             (x (a7-cm-opening (nth 0 (a7-ci-messages input)))))
                  (:instance dtw-gens-ok
                             (inst *dr-instance*) (n (- (dtw-hi*) (dtw-lo*)))
                             (v (- (dtw-m*) (dtw-lo*))) (s (dtw-s*)) (binding (dtw-binding*)))
                  (:instance dtw-gen-is-honest
                             (inst *dr-instance*) (n (- (dtw-hi*) (dtw-lo*)))
                             (v (- (dtw-m*) (dtw-lo*))) (s (dtw-s*)) (binding (dtw-binding*)))
                  (:instance dtw-gen-parse-challenge
                             (inst *dr-instance*) (n (- (dtw-hi*) (dtw-lo*)))
                             (v (- (dtw-m*) (dtw-lo*))) (s (dtw-s*)) (binding (dtw-binding*))))
            :in-theory (theory 'minimal-theory)))))

;; The committed message is an integer and opens its commitment.
(local
 (defthm dtw-input-opens
   (let* ((input (a7-committed-input slot cred k attribute))
          (msg (nth 0 (a7-ci-messages input)))
          (gens (mm-commitment-generators *mm-api-id*)))
     (implies (and (equal slot (a7-prepare-credential cred committed rng0))
                   (not (equal input :invalid))
                   (not (mm-failp (dr-date-range-prove mw ec input params rng))))
              (and (integerp (a7-cm-value msg))
                   (equal (a7-cm-commitment msg)
                          (mm-g1-add (mm-g1-mul (nth 0 gens) (a7-cm-value msg))
                                     (mm-g1-mul (nth 1 gens) (a7-cm-opening msg)))))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance dtw-prove-facts (input (dtw-in)))
                  (:instance dtw-slot-not-fail-when-input (credential cred))
                  (:instance dtw-view-facts (input (dtw-in)))
                  (:instance ev-input-message-opens (credential cred) (rng rng0)))
            :in-theory (theory 'minimal-theory)))))

;; The range conjuncts of a3b-transcript-pairs-p, in the terms of the committed input.
(local
 (defthm dtw-range-pair-input
   (let* ((input (a7-committed-input slot cred k attribute))
          (proof (dr-date-range-prove mw ec input params rng))
          (proof2 (dr-top-rewound-range-proof input params rng proof))
          (setup (dr-date-range-setup (a7-ci-attribute input) params))
          (lo (nth 0 setup))
          (hi (nth 1 setup))
          (d (a7-cm-commitment (nth 0 (a7-ci-messages input))))
          (gens (mm-commitment-generators *mm-api-id*))
          (y0 (nth 0 gens))
          (y1 (nth 1 gens))
          (c-prime (mm-g1-sub d (mm-g1-mul y0 lo)))
          (n (- hi lo))
          (kk (len (rp-range-bases n)))
          (t1 (rp-parse-proof proof kk))
          (t2 (rp-parse-proof proof2 kk)))
     (implies (and (equal slot (a7-prepare-credential cred committed rng0))
                   (not (equal input :invalid))
                   (not (mm-failp proof)))
              (and (rp-checks-but-challenge c-prime n proof)
                   (rp-checks-but-challenge c-prime n proof2)
                   (equal (nth 1 t1) (nth 1 t2))
                   (equal (rp-recompute-a (nth 1 t1) (nth 2 t1) (nth 0 t1) y0 y1)
                          (rp-recompute-a (nth 1 t2) (nth 2 t2) (nth 0 t2) y0 y1))
                   (equal (rp-recompute-b (nth 1 t1) (nth 2 t1) (nth 0 t1) y1)
                          (rp-recompute-b (nth 1 t2) (nth 2 t2) (nth 0 t2) y1))
                   (not (equal (nth 0 t1) (nth 0 t2))))))
   :rule-classes nil
   :hints (("Goal"
            :use (dtw-input-opens
                  (:instance dtw-date-prove-honest (input (dtw-in)))
                  (:instance dtw-range-abstract
                             (lo (dtw-lo)) (hi (dtw-hi)) (m (dtw-m)) (s (dtw-s)) (d (dtw-d))
                             (proof (dr-date-range-prove mw ec (dtw-in) params rng))
                             (c (nth 0 (rp-gen-tuple *dr-instance* (- (dtw-hi) (dtw-lo))
                                                     (- (dtw-m) (dtw-lo)) (dtw-s) (dtw-binding)
                                                     rng)))))
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(dr-top-rewound-range-proof))))))

;; =============================================================================================
;; present's values at credential k and entry p
;; =============================================================================================

(local
 (defun dtw-ind-1 (i a)
   (if (or (zp i) (endp a)) (list i a) (dtw-ind-1 (- i 1) (cdr a)))))

(local
 (defun dtw-ind-5 (i j a b c d)
   (if (or (zp i) (endp a))
       (list i j a b c d)
     (dtw-ind-5 (- i 1) (+ 1 j) (cdr a) (cdr b) (cdr c) (cdr d)))))

(local
 (defthm dtw-nth-issuers-of
   (implies (and (natp k) (< k (len credentials)))
            (equal (nth k (a7-issuers-of credentials))
                   (a7-cred-issuer-params (nth k credentials))))
   :hints (("Goal" :induct (dtw-ind-1 k credentials)
            :in-theory (disable a7-cred-issuer-params)))))

(local
 (defthm dtw-nth-pcs-of
   (implies (and (natp i) (< i (len bps)))
            (equal (nth i (ev-pcs-of dvs bps))
                   (list (nth i dvs) (nth i bps) (nth 8 (octets-to-proof (nth i bps))))))
   :hints (("Goal" :induct (dtw-ind-5 i i bps dvs bps bps)
            :in-theory (disable octets-to-proof)))))

(local
 (defthm dtw-nth-bbs-ok
   (implies (and (ev-bbs-ok j credentials slots request ph rngs bps)
                 (natp i) (natp j) (< i (len credentials)))
            (and (equal (nth i bps)
                        (a7-bbs-proof (nth i credentials) ph
                                      (a7-disclosure-states
                                       request (+ j i)
                                       (a7-ip-schema (a7-cred-issuer-params (nth i credentials))))
                                      (a7-slot-commitment-rands (nth i slots)) (nth i rngs)))
                 (not (mm-failp (nth i bps)))))
   :hints (("Goal" :induct (dtw-ind-5 i j credentials slots rngs bps)
            :in-theory (disable a7-bbs-proof a7-disclosure-states mm-failp)))))

(local
 (defthm dtw-nth-dvs-ok
   (implies (and (ev-dvs-ok j credentials request dvs)
                 (natp i) (natp j) (< i (len credentials)))
            (equal (nth i dvs)
                   (mm-select (a7-cred-messages (nth i credentials))
                              (nth 1 (a7-message-indexes
                                      request (+ j i)
                                      (a7-ip-schema (a7-cred-issuer-params
                                                     (nth i credentials))))))))
   :hints (("Goal" :induct (dtw-ind-5 i j credentials dvs dvs dvs)
            :in-theory (disable mm-select a7-message-indexes ev-message-indexes-offset-form)))))

(local
 (defthm dtw-nth-prepared-slots
   (implies (and (ev-prepared-slots-p j slots credentials request rngs)
                 (natp i) (natp j) (< i (len credentials)))
            (equal (nth i slots)
                   (a7-prepare-credential
                    (nth i credentials)
                    (a7-committed-attributes request (+ j i)
                                             (a7-ip-schema (a7-cred-issuer-params
                                                            (nth i credentials))))
                    (nth i rngs))))
   :hints (("Goal" :induct (dtw-ind-5 i j credentials slots rngs rngs)
            :in-theory (disable a7-prepare-credential a7-committed-attributes)))))

(local
 (defthm dtw-nth-slots-idx-ok
   (implies (and (ev-slots-idx-ok j credentials slots request)
                 (natp i) (natp j) (< i (len credentials)))
            (and (equal (a7-slot-issuer-params (nth i slots))
                        (a7-cred-issuer-params (nth i credentials)))
                 (equal (a7-slot-indexes (nth i slots))
                        (car (a7-message-indexes
                              request (+ j i)
                              (a7-ip-schema (a7-cred-issuer-params (nth i credentials))))))))
   :hints (("Goal" :induct (dtw-ind-5 i j credentials slots slots slots)
            :expand ((ev-slots-idx-ok j credentials slots request))
            :in-theory (disable a7-message-indexes ev-message-indexes-offset-form
                                ev-slots-idx-ok a7-slot-issuer-params a7-slot-indexes
                                a7-cred-issuer-params)))))

(local
 (defthm dtw-nth-bps-carry
   (implies (and (ev-bps-carry-p bps slots) (natp i) (< i (len bps)))
            (equal (nth 8 (octets-to-proof (nth i bps)))
                   (a7-slot-commitments (nth i slots))))
   :hints (("Goal" :induct (dtw-ind-5 i i bps slots slots slots)
            :in-theory (disable octets-to-proof a7-slot-commitments)))))

(local
 (defthm dtw-nth-date-provers
   (implies (and (ev-date-provers-p provers) (natp i) (< i (len provers)))
            (equal (nth i provers) *dr-plugin-id*))
   :hints (("Goal" :induct (dtw-ind-1 i provers)))))

(local
 (defun dtw-pp-ind (i p pes provers rngs)
   (if (or (zp i) (endp pes))
       (list i p pes provers rngs)
     (dtw-pp-ind (- i 1) (+ 1 p) (cdr pes) (cdr provers) (cdr rngs)))))

(local
 (defthm dtw-nth-present-plugins
   (let ((pps (a7-present-plugins mw p pes provers credentials slots nonce env rngs)))
     (implies (and (not (mm-failp pps)) (natp i) (< i (len pes)) (natp p))
              (let* ((pe (nth i pes))
                     (k (a7-pe-credential pe))
                     (input (a7-committed-input (nth k slots) (nth k credentials) k
                                                (a7-pe-attribute pe)))
                     (proof (a7-plugin-prove mw (nth i provers) (a7-env-context nonce env (+ p i))
                                             input (a7-pe-params pe) (nth i rngs))))
                (and (not (equal input :invalid))
                     (not (mm-failp proof))
                     (equal (nth i pps) proof)))))
   :hints (("Goal" :induct (dtw-pp-ind i p pes provers rngs)
            :expand ((a7-present-plugins mw p pes provers credentials slots nonce env rngs))
            :in-theory (e/d (mm-failp) (a7-committed-input a7-plugin-prove a7-env-context))))))

(local
 (defthm dtw-nth-positions-natp
   (implies (and (ev-positions-natp pes) (natp p) (< p (len pes)))
            (natp (a7-pe-credential (nth p pes))))
   :hints (("Goal" :induct (dtw-ind-1 p pes) :in-theory (disable a7-pe-credential)))))

(local
 (defthm dtw-nth-positions-below
   (implies (and (ev-positions-below pes n) (natp p) (< p (len pes)))
            (< (a7-pe-credential (nth p pes)) n))
   :hints (("Goal" :induct (dtw-ind-1 p pes) :in-theory (disable a7-pe-credential)))))

(local
 (defthm dtw-len-issuers-of
   (equal (len (a7-issuers-of credentials)) (len credentials))))

(local
 (defthm dtw-verifier-views-not-invalid
   (not (equal (a7-verifier-views pes issuers pcs request) :invalid))
   :hints (("Goal" :expand ((a7-verifier-views pes issuers pcs request))))))

;; nth of the two-element and three-element tuples (parse_presentation's and a parsed credential).
(local
 (defthm dtw-nth-of-tuple
   (and (equal (nth 0 (cons a b)) a)
        (equal (nth 1 (cons a (cons b c))) b)
        (equal (nth 2 (cons a (cons b (cons c d)))) c))))

;; nth 0 is car.
(local
 (defthm dtw-nth-0
   (equal (nth 0 x) (car x))))

;; Abbreviations for the statements below: present's values at entry p and its credential k.
(local (defmacro dtw-pres ()
         '(a7-present mw request credentials slots provers bbs-rngs plugin-rngs)))
(local (defmacro dtw-pe () '(nth p (a7-req-plugins request))))
(local (defmacro dtw-k () '(a7-pe-credential (dtw-pe))))
(local (defmacro dtw-cred () '(nth (dtw-k) credentials)))
(local (defmacro dtw-schema () '(a7-ip-schema (a7-cred-issuer-params (dtw-cred)))))
(local (defmacro dtw-states () '(a7-disclosure-states request (dtw-k) (dtw-schema))))
(local (defmacro dtw-bp ()
         '(a7-bbs-proof (dtw-cred) (a7-presentation-header request) (dtw-states)
                        (a7-slot-commitment-rands (nth (dtw-k) slots)) (nth (dtw-k) bbs-rngs))))
(local (defmacro dtw-input ()
         '(a7-committed-input (nth (dtw-k) slots) (dtw-cred) (dtw-k)
                              (a7-pe-attribute (dtw-pe)))))
(local (defmacro dtw-ec ()
         '(a7-env-context (a7-req-nonce request)
                          (nth 0 (a7-holder-statements request credentials slots)) p)))
(local (defmacro dtw-rp ()
         '(dr-date-range-prove mw (dtw-ec) (dtw-input) (a7-pe-params (dtw-pe))
                               (nth p plugin-rngs))))
(local (defmacro dtw-parsed ()
         '(a7-parse-presentation (dtw-pres) (a7-issuers-of credentials) request)))

;; ev-c-present-facts' parse and verifier_statements as rewrite rules.
(local
 (defthm dtw-parse-of-present
   (implies (and (ev-prepared-slots-p 0 slots credentials request prep-rngs)
                 (ev-date-provers-p provers)
                 (ev-positions-natp (a7-req-plugins request))
                 (not (mm-failp (dtw-pres))))
            (equal (a7-parse-presentation (dtw-pres) (a7-issuers-of credentials) request)
                   (list (ev-c-pcs) (ev-c-pps))))
   :hints (("Goal" :use ev-c-present-facts :in-theory (theory 'minimal-theory)))))

(local
 (defthm dtw-statements-of-present
   (implies (and (ev-prepared-slots-p 0 slots credentials request prep-rngs)
                 (ev-date-provers-p provers)
                 (ev-positions-natp (a7-req-plugins request))
                 (not (mm-failp (dtw-pres))))
            (equal (a7-verifier-statements (a7-issuers-of credentials) request
                                           (list (ev-c-pcs) (ev-c-pps)))
                   (list (nth 0 (ev-c-hs))
                         (a7-verifier-views (a7-req-plugins request) (a7-issuers-of credentials)
                                            (ev-c-pcs) request))))
   :hints (("Goal" :use ev-c-present-facts :in-theory (theory 'minimal-theory)))))

;; present's values at credential k = the credential of entry p.
(local
 (defthm dtw-present-values-k
   (implies (and (ev-prepared-slots-p 0 slots credentials request prep-rngs)
                 (ev-date-provers-p provers)
                 (ev-positions-natp (a7-req-plugins request))
                 (not (mm-failp (dtw-pres)))
                 (natp p) (< p (len (a7-req-plugins request))))
            (and (natp (dtw-k))
                 (< (dtw-k) (len credentials))
                 (equal (nth (dtw-k) (a7-issuers-of credentials))
                        (a7-cred-issuer-params (dtw-cred)))
                 (a7-valid-schema (dtw-schema))
                 (equal (nth (dtw-k) (nth 0 (dtw-parsed)))
                        (list (mm-select (a7-cred-messages (dtw-cred))
                                         (nth 1 (a7-message-indexes request (dtw-k) (dtw-schema))))
                              (dtw-bp)
                              (nth 8 (octets-to-proof (dtw-bp)))))
                 (not (mm-failp (dtw-bp)))
                 (equal (nth (dtw-k) slots)
                        (a7-prepare-credential (dtw-cred)
                                               (a7-committed-attributes request (dtw-k)
                                                                        (dtw-schema))
                                               (nth (dtw-k) prep-rngs)))
                 (equal (a7-slot-indexes (nth (dtw-k) slots))
                        (car (a7-message-indexes request (dtw-k) (dtw-schema))))
                 (equal (nth 8 (octets-to-proof (dtw-bp)))
                        (a7-slot-commitments (nth (dtw-k) slots)))))
   :rule-classes nil
   :hints (("Goal"
            :use (ev-c-present-facts
                  (:instance ev-valid-schemas-of-validate-request
                             (issuers (a7-issuers-of credentials)))
                  (:instance ev-valid-schemas-nth (issuers (a7-issuers-of credentials))
                             (k (dtw-k)))
                  (:instance dtw-nth-positions-natp (pes (a7-req-plugins request)))
                  (:instance dtw-nth-positions-below (pes (a7-req-plugins request))
                             (n (len credentials)))
                  (:instance dtw-nth-prepared-slots (j 0) (i (dtw-k)) (rngs prep-rngs))
                  (:instance dtw-nth-bbs-ok (i (dtw-k)) (j 0) (rngs bbs-rngs)
                             (ph (a7-presentation-header request))
                             (bps (a7-present-bbs 0 credentials slots (a7-issuers-of credentials)
                                                  request (a7-presentation-header request)
                                                  bbs-rngs)))
                  (:instance dtw-nth-bps-carry (i (dtw-k))
                             (bps (a7-present-bbs 0 credentials slots (a7-issuers-of credentials)
                                                  request (a7-presentation-header request)
                                                  bbs-rngs))))
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(dtw-len-issuers-of dtw-nth-issuers-of dtw-nth-pcs-of
                                         dtw-nth-bbs-ok dtw-nth-dvs-ok
                                         dtw-nth-slots-idx-ok
                                         dtw-nth-of-tuple dtw-parse-of-present
                                         unicity-of-0 fix (:e natp)
                                         (:compound-recognizer
                                          acl2::natp-compound-recognizer)
                                         (:e nth) (:e zp)))))))

(local
 (defthm dtw-pc-accessors-of-list
   (and (equal (a7-pc-disclosed (list a b c)) a)
        (equal (a7-pc-bbs-proof (list a b c)) b)
        (equal (a7-pc-commitments (list a b c)) c))))

;; present's values at entry p: its plugin proof is DateRangeProve's on the committed input,
;; and view p of verifier_statements is view(input).
(local
 (defthm dtw-present-values-p
   (implies (and (ev-prepared-slots-p 0 slots credentials request prep-rngs)
                 (ev-date-provers-p provers)
                 (ev-positions-natp (a7-req-plugins request))
                 (not (mm-failp (dtw-pres)))
                 (natp p) (< p (len (a7-req-plugins request))))
            (let ((views (nth 1 (a7-verifier-statements (a7-issuers-of credentials) request
                                                        (dtw-parsed)))))
              (and (not (equal (dtw-input) :invalid))
                   (equal (nth p (nth 1 (dtw-parsed))) (dtw-rp))
                   (not (mm-failp (dtw-rp)))
                   (equal (nth p views)
                          (ev-view-of-entry (dtw-pe) (a7-issuers-of credentials)
                                            (nth 0 (dtw-parsed)) request))
                   (equal (nth p views) (a7-view (dtw-input))))))
   :rule-classes nil
   :hints (("Goal"
            :use (ev-c-present-facts
                  dtw-present-values-k
                  (:instance dtw-nth-present-plugins
                             (i p) (p 0) (pes (a7-req-plugins request))
                             (nonce (a7-req-nonce request))
                             (env (nth 0 (a7-holder-statements request credentials slots)))
                             (rngs plugin-rngs))
                  (:instance dtw-nth-date-provers (i p))
                  (:instance ev-nth-verifier-views
                             (pes (a7-req-plugins request))
                             (issuers (a7-issuers-of credentials))
                             (pcs (ev-c-pcs)))
                  (:instance dtw-slot-not-fail-when-input
                             (slot (nth (dtw-k) slots)) (credential (dtw-cred)) (k (dtw-k))
                             (attribute (a7-pe-attribute (dtw-pe))))
                  (:instance ev-3-honest-view-is-verifier-view
                             (credential (dtw-cred))
                             (committed (a7-committed-attributes request (dtw-k) (dtw-schema)))
                             (rng (nth (dtw-k) prep-rngs))
                             (k (dtw-k))
                             (attribute (a7-pe-attribute (dtw-pe)))
                             (pe (dtw-pe))
                             (issuers (a7-issuers-of credentials))
                             (pcs (ev-c-pcs))))
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(dtw-parse-of-present dtw-statements-of-present
                                         dtw-nth-of-tuple dtw-nth-pcs-of dtw-pc-accessors-of-list
                                         dtw-verifier-views-not-invalid a7-plugin-prove
                                         dtw-nth-bbs-ok dtw-nth-prepared-slots dtw-nth-0
                                         car-cons cdr-cons
                                         unicity-of-0 fix (:e natp) (:e equal)
                                         (:compound-recognizer acl2::natp-compound-recognizer)
                                         (:e nth) (:e zp)))))))

;; =============================================================================================
;; Item 2: the transcript pairs on present's presentation
;; =============================================================================================

;; The BBS conjuncts with the issuer parameters IP and the parsed credential PC as variables
;; (a3b-transcript-pairs-p's terms).
(local
 (defthm dtw-bbs-pair-v
   (let* ((schema (a7-ip-schema ip))
          (states (a7-disclosure-states request k schema))
          (cstates (a7-disclosure-states request k
                                         (a7-ip-schema (a7-cred-issuer-params cred))))
          (bp (a7-bbs-proof cred ph cstates rands attempt-rngs))
          (proof2 (dr-top-rewound-bbs-proof cred ph cstates rands attempt-rngs))
          (pk (a7-ip-pk ip))
          (header (a7-credential-header ip))
          (types (a7-schema-message-types schema))
          (values (a7-pc-disclosed pc))
          (commitments (a7-pc-commitments pc)))
     (implies (and (equal (a7-cred-issuer-params cred) ip)
                   (equal (list (mm-select (a7-cred-messages cred)
                                           (nth 1 (a7-message-indexes
                                                   request k
                                                   (a7-ip-schema (a7-cred-issuer-params cred)))))
                                bp (nth 8 (octets-to-proof bp)))
                          pc)
                   (not (mm-failp bp))
                   (a7-valid-schema (a7-ip-schema (a7-cred-issuer-params cred))))
              (and (cd10-checks-and-pairing pk (a7-pc-bbs-proof pc) header ph values commitments
                                            types states)
                   (cd10-checks-and-pairing pk proof2 header ph values commitments types states)
                   (equal (cd10-init-res pk (a7-pc-bbs-proof pc) header values types states)
                          (cd10-init-res pk proof2 header values types states))
                   (not (equal (nth 10 (octets-to-proof (a7-pc-bbs-proof pc)))
                               (nth 10 (octets-to-proof proof2)))))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance dtw-bbs-pair
                             (states (a7-disclosure-states
                                      request k (a7-ip-schema (a7-cred-issuer-params cred))))))
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(dtw-pc-accessors-of-list))))))

;; The range conjuncts with the view and the first proof as variables.
(local
 (defthm dtw-range-pair-v
   (let* ((input (a7-committed-input slot cred k attribute))
          (proof2 (dr-top-rewound-range-proof input params rng rp))
          (setup (dr-date-range-setup (a7-cv-attribute view) params))
          (lo (nth 0 setup))
          (hi (nth 1 setup))
          (d (nth 0 (a7-cv-commitments view)))
          (gens (mm-commitment-generators *mm-api-id*))
          (y0 (nth 0 gens))
          (y1 (nth 1 gens))
          (c-prime (mm-g1-sub d (mm-g1-mul y0 lo)))
          (n (- hi lo))
          (kk (len (rp-range-bases n)))
          (t1 (rp-parse-proof rp kk))
          (t2 (rp-parse-proof proof2 kk)))
     (implies (and (equal (a7-view input) view)
                   (equal (dr-date-range-prove mw ec input params rng) rp)
                   (equal slot (a7-prepare-credential cred committed rng0))
                   (not (equal input :invalid))
                   (not (mm-failp (dr-date-range-prove mw ec input params rng))))
              (and (rp-checks-but-challenge c-prime n rp)
                   (rp-checks-but-challenge c-prime n proof2)
                   (equal (nth 1 t1) (nth 1 t2))
                   (equal (rp-recompute-a (nth 1 t1) (nth 2 t1) (nth 0 t1) y0 y1)
                          (rp-recompute-a (nth 1 t2) (nth 2 t2) (nth 0 t2) y0 y1))
                   (equal (rp-recompute-b (nth 1 t1) (nth 2 t1) (nth 0 t1) y1)
                          (rp-recompute-b (nth 1 t2) (nth 2 t2) (nth 0 t2) y1))
                   (not (equal (nth 0 t1) (nth 0 t2))))))
   :rule-classes nil
   :hints (("Goal"
            :use (dtw-range-pair-input
                  (:instance dtw-prove-facts (input (dtw-in)))
                  (:instance dtw-view-facts (input (dtw-in))))
            :in-theory (theory 'minimal-theory)))))

;; The tie: the first commitment of the view is commitment position(c_idx, j) of the parsed
;; credential's commitments, j the first message index of the entry's attribute.
(local
 (defthm dtw-car-view-commitments
   (implies (consp idx)
            (equal (car (a7-view-commitments idx c cs))
                   (nth (cd7-position c (car idx)) cs)))))

(local
 (defthm dtw-consp-cm-indexes
   (equal (consp (a7-cm-indexes cms)) (consp cms))))

(local
 (defthm dtw-view-indexes-consp
   (implies (and (equal (a7-view input) view)
                 (consp (a7-ci-messages input)))
            (consp (a7-cv-indexes view)))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (a7-view a7-cv-indexes) (a7-cm-indexes))))))

(local
 (defthm dtw-tie
   (let* ((k (a7-pe-credential pe))
          (schema (a7-ip-schema (nth k issuers)))
          (j (car (a7-found-idx (a7-find-attribute schema (a7-pe-attribute pe)))))
          (c-idx (nth 0 (a7-message-indexes request k schema))))
     (implies (and (equal (ev-view-of-entry pe issuers pcs request) view)
                   (consp (a7-cv-indexes view)))
              (equal (nth 0 (a7-cv-commitments view))
                     (nth (cd7-position c-idx j) (a7-pc-commitments (nth k pcs))))))
   :rule-classes nil
   :hints (("Goal"
            :in-theory (e/d (ev-view-of-entry a7-cv-commitments a7-cv-indexes)
                            (a7-find-attribute a7-message-indexes a7-view-commitments
                             cd7-position ev-message-indexes-offset-form))))))

(local
 (defthm dtw-pc-commitments-of-bbs
   (implies (equal (list a b (nth 8 (octets-to-proof b))) pc)
            (equal (a7-pc-commitments pc) (nth 8 (octets-to-proof (a7-pc-bbs-proof pc)))))
   :rule-classes nil))

;; Item 2 (DR-TOP non-vacuity): under EV-C's hypotheses, whenever present returns a
;; presentation, for every plugin entry p the presentation's own BBS proof of credential k and
;; range proof of entry p, with their rewound twins, satisfy a3b-transcript-pairs-p; and D, the
;; first commitment of view p, is commitment position(c_idx, j) of that BBS proof.
(defthm dr-top-witness-pairs
  (let* ((issuers (a7-issuers-of credentials))
         (pres (a7-present mw request credentials slots provers bbs-rngs plugin-rngs))
         (bbs1 (dr-top-witness-bbs1 issuers request pres p))
         (bbs2 (dr-top-witness-bbs2 request credentials slots bbs-rngs p))
         (rp1 (dr-top-witness-rp1 issuers request pres p))
         (rp2 (dr-top-witness-rp2 request credentials slots plugin-rngs pres p))
         (parsed (a7-parse-presentation pres issuers request))
         (pe (nth p (a7-req-plugins request)))
         (k (a7-pe-credential pe))
         (schema (a7-ip-schema (nth k issuers)))
         (view (nth p (nth 1 (a7-verifier-statements issuers request parsed))))
         (j (car (a7-found-idx (a7-find-attribute schema (a7-pe-attribute pe)))))
         (c-idx (nth 0 (a7-message-indexes request k schema))))
    (implies (and (ev-prepared-slots-p 0 slots credentials request prep-rngs)
                  (ev-date-provers-p provers)
                  (ev-positions-natp (a7-req-plugins request))
                  (not (mm-failp pres))
                  (natp p)
                  (< p (len (a7-req-plugins request))))
             (and (a3b-transcript-pairs-p issuers request pres p bbs1 bbs2 rp1 rp2)
                  (equal (nth 0 (a7-cv-commitments view))
                         (nth (cd7-position c-idx j) (nth 8 (octets-to-proof bbs1)))))))
  :rule-classes nil
  :hints (("Goal"
           :use (dtw-present-values-k
                 dtw-present-values-p
                 (:instance dtw-bbs-pair-v
                            (cred (dtw-cred)) (ip (nth (dtw-k) (a7-issuers-of credentials)))
                            (pc (nth (dtw-k) (nth 0 (dtw-parsed)))) (k (dtw-k))
                            (ph (a7-presentation-header request))
                            (rands (a7-slot-commitment-rands (nth (dtw-k) slots)))
                            (attempt-rngs (nth (dtw-k) bbs-rngs)))
                 (:instance dtw-range-pair-v
                            (slot (nth (dtw-k) slots)) (cred (dtw-cred)) (k (dtw-k))
                            (attribute (a7-pe-attribute (dtw-pe)))
                            (params (a7-pe-params (dtw-pe))) (rng (nth p plugin-rngs))
                            (rp (nth p (nth 1 (dtw-parsed))))
                            (view (nth p (nth 1 (a7-verifier-statements
                                                 (a7-issuers-of credentials) request
                                                 (dtw-parsed)))))
                            (ec (dtw-ec))
                            (committed (a7-committed-attributes request (dtw-k) (dtw-schema)))
                            (rng0 (nth (dtw-k) prep-rngs)))
                 (:instance dtw-prove-facts (input (dtw-input)) (ec (dtw-ec))
                            (params (a7-pe-params (dtw-pe))) (rng (nth p plugin-rngs)))
                 (:instance dtw-view-facts (input (dtw-input)))
                 (:instance dtw-view-indexes-consp
                            (input (dtw-input))
                            (view (nth p (nth 1 (a7-verifier-statements
                                                 (a7-issuers-of credentials) request
                                                 (dtw-parsed))))))
                 (:instance dtw-tie
                            (pe (dtw-pe)) (issuers (a7-issuers-of credentials))
                            (pcs (nth 0 (dtw-parsed)))
                            (view (nth p (nth 1 (a7-verifier-statements
                                                 (a7-issuers-of credentials) request
                                                 (dtw-parsed))))))
                 (:instance dtw-pc-commitments-of-bbs
                            (pc (nth (dtw-k) (nth 0 (dtw-parsed))))
                            (a (mm-select (a7-cred-messages (dtw-cred))
                                          (nth 1 (a7-message-indexes request (dtw-k)
                                                                     (dtw-schema)))))
                            (b (dtw-bp))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(a3b-transcript-pairs-p dr-top-witness-bbs1
                                        dr-top-witness-bbs2 dr-top-witness-rp1
                                        dr-top-witness-rp2)))))

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/len" :dir :system))

;; =============================================================================================
;; Item 3: a present call that returns a presentation
;; =============================================================================================

;; The instance: one credential whose schema has one date attribute birth_date (Scalars,
;; date-packed, one message of 17 bits), nothing disclosed; one date-range/1 entry on it.
(defconst *dr-witness-attr-name* (mm-ascii "birth_date"))
(defconst *dr-witness-attr* (list *dr-witness-attr-name* :scalars *dr-type-date* 1 17 0))
(defconst *dr-witness-schema* (list (mm-ascii "example") (list *dr-witness-attr*)))
(defconst *dr-witness-audience* (mm-ascii "verifier.example"))
(defconst *dr-witness-nonce* (mm-ascii "nonce-0123456789"))

(defun dr-witness-issuer-params (pk) (list pk *dr-witness-schema*))

(defun dr-witness-credential (pk signature m)
  (list (dr-witness-issuer-params pk) signature (list m)))

(defun dr-witness-request (pk params)
  (list *dr-witness-audience* *dr-witness-nonce*
        (list (list pk (a7-schema-digest *dr-witness-schema*) nil))
        (list (list *dr-plugin-id* 0 *dr-witness-attr-name* params))))

;; slots[0] = prepare_credential(credential, committed_attributes(request, 0, schema), rng).
(defun dr-witness-slot (pk signature m params rng)
  (a7-prepare-credential (dr-witness-credential pk signature m)
                         (a7-committed-attributes (dr-witness-request pk params) 0
                                                  *dr-witness-schema*)
                         rng))

(defun dr-witness-presentation (mw pk signature m params prep-rng bbs-rngs plugin-rngs)
  (a7-present mw (dr-witness-request pk params)
              (list (dr-witness-credential pk signature m))
              (list (dr-witness-slot pk signature m params prep-rng))
              (list *dr-plugin-id*) bbs-rngs plugin-rngs))

;; The hypothesis (P): bbs_proof(credential, ph, states, slot.commitment_rands, bbs_rngs[0])
;; returns a proof.
(defun dr-witness-bbs-proof (pk signature m params prep-rng bbs-rngs)
  (let ((request (dr-witness-request pk params)))
    (a7-bbs-proof (dr-witness-credential pk signature m) (a7-presentation-header request)
                  (a7-disclosure-states request 0 *dr-witness-schema*)
                  (a7-slot-commitment-rands (dr-witness-slot pk signature m params prep-rng))
                  (car bbs-rngs))))

;; ---------------------------------------------------------------------------------------------
;; prepare_credential and (P)

(local
 (defthm dtw-ubl-of-i2osp
   (acl2::unsigned-byte-listp 8 (mm-i2osp x n))
   :hints (("Goal" :use mm-octetsp-of-i2osp
            :in-theory (e/d (mm-octetsp) (mm-octetsp-of-i2osp))))))

;; The PrecomputeCommitment call of prepare_credential.
(local (defmacro dtw-pre () '(mm-precompute-commitment (list m) '(0) '(:scalar) rng)))

(local
 (defthm dtw-slot-value
   (equal (dr-witness-slot pk signature m params rng)
          (if (mm-failp (dtw-pre))
              (dtw-pre)
            (if (or (not (equal (len (car (dtw-pre))) 1))
                    (not (equal (len (cadr (dtw-pre))) 1)))
                :invalid
              (list (dr-witness-issuer-params pk) (list *dr-witness-attr-name*) '(0)
                    (car (dtw-pre)) (cadr (dtw-pre))))))
   :hints (("Goal" :in-theory (disable mm-precompute-commitment)))))

;; CoreProofGen returned a proof: its compute_commitments succeeded on the precomputed rands.
(local
 (defthm dtw-core-proof-gen-commitments
   (let ((res (cd7-core-proof-gen pk signature generators header ph messages disclosed-indexes
                                  commitment-indexes precomputed-rands api-id rng)))
     (implies (and (not (mm-failp res))
                   (not (eq precomputed-rands :none)))
              (not (mm-failp (mm-compute-commitments (mm-select messages commitment-indexes)
                                                     precomputed-rands api-id)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable mm-core-verify mm-compute-commitments
                                       mm-octets-to-signature cd7-proof-init
                                       cd7-proof-challenge-calculate cd7-proof-finalize
                                       mm-calculate-random-scalars mm-complement mm-select
                                       mm-valid-generators mm-valid-indexes
                                       mm-valid-message-vector)))))

(local
 (defthm dtw-compute-commitments-len
   (implies (not (mm-failp (mm-compute-commitments scalars rands api-id)))
            (equal (len rands) (len scalars)))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (mm-compute-commitments mm-failp)
                                   (mm-compute-commitments-loop))))))

;; bbs_proof returned a proof: the precomputed rands have one entry per committed index.
(local
 (defthm dtw-bbs-proof-rands-len
   (implies (and (not (mm-failp (a7-bbs-proof cred ph states rands attempt-rngs)))
                 (not (eq rands :none)))
            (equal (len rands)
                   (len (cadr (mm-disclosure-indexes states (len (a7-cred-messages cred)))))))
   :rule-classes nil
   :hints (("Goal"
            :use (dtw-bbs-proof-is-proof-gen
                  (:instance cd7-proof-gen-is-core-proof-gen
                             (pk (dtw-pk)) (signature (dtw-sig)) (header (dtw-hdr))
                             (messages (dtw-msgs)) (message-types (dtw-types))
                             (message-disclosures states) (precomputed-rands rands)
                             (rng (dtw-rng)))
                  (:instance dtw-core-proof-gen-commitments
                             (pk (dtw-pk)) (signature (dtw-sig)) (header (dtw-hdr))
                             (generators (mm-create-generators (+ (len (dtw-msgs)) 1)
                                                               *mm-api-id*))
                             (messages (mm-messages-to-scalars (dtw-msgs) (dtw-types)
                                                               *mm-api-id*))
                             (disclosed-indexes
                              (car (mm-disclosure-indexes states (len (dtw-msgs)))))
                             (commitment-indexes
                              (cadr (mm-disclosure-indexes states (len (dtw-msgs)))))
                             (precomputed-rands rands) (api-id *mm-api-id*)
                             (rng (dtw-rng)))
                  (:instance dtw-compute-commitments-len
                             (scalars (mm-select (mm-messages-to-scalars (dtw-msgs) (dtw-types)
                                                                         *mm-api-id*)
                                                 (cadr (mm-disclosure-indexes
                                                        states (len (dtw-msgs))))))
                             (api-id *mm-api-id*))
                  (:instance mm-len-of-select
                             (x (mm-messages-to-scalars (dtw-msgs) (dtw-types) *mm-api-id*))
                             (i (cadr (mm-disclosure-indexes states (len (dtw-msgs)))))))
            :in-theory (theory 'minimal-theory)))))

(local
 (defthm dtw-pre-rands-true-listp
   (let ((pre (mm-precompute-commitment msgs idx types rng)))
     (implies (not (mm-failp pre))
              (true-listp (cadr pre))))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (mm-precompute-commitment mm-failp)
                                   (mm-compute-commitments mm-messages-to-scalars))))))

(local
 (defthm dtw-witness-states
   (equal (a7-disclosure-states (dr-witness-request pk params) 0 *dr-witness-schema*)
          '(:commit))))

;; (P) gives the slot: PrecomputeCommitment succeeded and prepare_credential returned its slot.
(local
 (defthm dtw-slot-of-p
   (let ((pre (mm-precompute-commitment (list m) '(0) '(:scalar) rng)))
     (implies (not (mm-failp (dr-witness-bbs-proof pk signature m params rng bbs-rngs)))
              (and (not (mm-failp pre))
                   (equal (len (car pre)) 1)
                   (equal (len (cadr pre)) 1)
                   (equal (dr-witness-slot pk signature m params rng)
                          (list (dr-witness-issuer-params pk) (list *dr-witness-attr-name*) '(0)
                                (car pre) (cadr pre))))))
   :rule-classes nil
   :hints (("Goal"
            :use (dtw-slot-value
                  (:instance dtw-pre-rands-true-listp
                             (msgs (list m)) (idx '(0)) (types '(:scalar)))
                  (:instance dtw-bbs-proof-rands-len
                             (cred (dr-witness-credential pk signature m))
                             (ph (a7-presentation-header (dr-witness-request pk params)))
                             (states '(:commit))
                             (rands (a7-slot-commitment-rands
                                     (dr-witness-slot pk signature m params rng)))
                             (attempt-rngs (car bbs-rngs))))
            :in-theory (e/d (dr-witness-bbs-proof dtw-witness-states mm-failp
                             a7-slot-commitment-rands)
                            (dr-witness-slot a7-bbs-proof mm-precompute-commitment
                             a7-presentation-header))))))

;; ---------------------------------------------------------------------------------------------
;; holder_statements, request_context, presentation_header

(local (in-theory (enable curve-g1-encode-octets curve-g1-encode-len)))

;; The length of Tr(dst, fields) within its limits.
(local
 (defun dtw-fields-len (fields)
   (if (endp fields)
       0
     (+ 5 (len (car (car fields))) (len (cadr (car fields))) (dtw-fields-len (cdr fields))))))

(local
 (defthm dtw-len-of-tr-loop
   (implies (a7-tr-fields-ok fields)
            (equal (len (a7-tr-loop fields)) (dtw-fields-len fields)))
   :hints (("Goal" :in-theory (e/d (a7-cat-list a7-fail-in a7-u8 a7-u32 a7-uint mm-failp)
                                   (mm-octetsp))))))

(local
 (defthm dtw-len-of-tr
   (implies (a7-tr-args-ok dst fields)
            (equal (len (a7-tr dst fields)) (+ 1 (len dst) (dtw-fields-len fields))))
   :hints (("Goal" :use (ev-tr-not-fail-when-ok)
            :in-theory (e/d (a7-tr a7-cat-list a7-fail-in a7-u8 a7-uint mm-failp)
                            (ev-tr-not-fail-when-ok mm-octetsp a7-tr-loop))))))

(defconst *dr-witness-header* (a7-credential-header (list nil *dr-witness-schema*)))

(local
 (defthm dtw-issuer-params-fields
   (and (equal (a7-ip-pk (dr-witness-issuer-params pk)) pk)
        (equal (a7-ip-schema (dr-witness-issuer-params pk)) *dr-witness-schema*))))

(local (in-theory (disable dr-witness-issuer-params)))


(local
 (defthm dtw-header
   (equal (a7-credential-header (dr-witness-issuer-params pk)) *dr-witness-header*)))

(local (in-theory (disable a7-tr a7-credential-header ev-header-is-tr ev-request-context-is-tr
                           ev-env-is-tr ev-cstmt-is-tr)))

(local
 (defthm dtw-d-octets
   (and (mm-octetsp (a7-d-octets cms))
        (equal (len (a7-d-octets cms)) (* 48 (len cms))))
   :hints (("Goal" :in-theory (enable mm-octetsp)))))

(local (in-theory (disable mm-octetsp)))

(local
 (defthm dtw-cstmt
   (let ((c (a7-credential-statement (dr-witness-issuer-params pk) nil nil '(0) cms)))
     (implies (and (mm-octetsp pk) (equal (len pk) 96)
                   (true-listp cms) (equal (len cms) 1))
              (and (mm-octetsp c)
                   (not (mm-failp c))
                   (< (len c) 1000))))
   :rule-classes (:rewrite (:linear :corollary
                                    (implies (and (mm-octetsp pk) (equal (len pk) 96)
                                                  (true-listp cms) (equal (len cms) 1))
                                             (< (len (a7-credential-statement
                                                      (dr-witness-issuer-params pk) nil nil
                                                      '(0) cms))
                                                1000))))
   :hints (("Goal" :in-theory (enable a7-u16 a7-uint)))))

(local (in-theory (disable a7-credential-statement)))

(local
 (defthm dtw-request-context
   (let ((c (a7-request-context (dr-witness-request pk params))))
     (implies (and (mm-octetsp pk) (equal (len pk) 96)
                   (mm-octetsp params) (<= (len params) 9))
              (and (mm-octetsp c)
                   (not (mm-failp c))
                   (< (len c) 1000))))
   :rule-classes (:rewrite (:linear :corollary
                                    (implies (and (mm-octetsp pk) (equal (len pk) 96)
                                                  (mm-octetsp params) (<= (len params) 9))
                                             (< (len (a7-request-context
                                                      (dr-witness-request pk params)))
                                                1000))))
   :hints (("Goal" :in-theory (enable a7-cat-list a7-fail-in a7-var8 a7-var16 a7-u8 a7-u16
                                      a7-uint)))))

(local
 (defthm dtw-request-fields
   (and (equal (a7-req-audience (dr-witness-request pk params)) *dr-witness-audience*)
        (equal (a7-req-nonce (dr-witness-request pk params)) *dr-witness-nonce*)
        (equal (a7-req-credentials (dr-witness-request pk params))
               (list (list pk (a7-schema-digest *dr-witness-schema*) nil)))
        (equal (a7-req-plugins (dr-witness-request pk params))
               (list (list *dr-plugin-id* 0 *dr-witness-attr-name* params)))
        (equal (nth 0 (dr-witness-request pk params)) *dr-witness-audience*)
        (equal (nth 1 (dr-witness-request pk params)) *dr-witness-nonce*)
        (equal (nth 2 (dr-witness-request pk params))
               (list (list pk (a7-schema-digest *dr-witness-schema*) nil)))
        (equal (nth 3 (dr-witness-request pk params))
               (list (list *dr-plugin-id* 0 *dr-witness-attr-name* params))))))

(local (in-theory (disable a7-request-context dr-witness-request)))

(local
 (defthm dtw-presentation-header
   (let ((ph (a7-presentation-header (dr-witness-request pk params))))
     (implies (and (mm-octetsp pk) (equal (len pk) 96)
                   (mm-octetsp params) (<= (len params) 9))
              (and (mm-octetsp ph)
                   (not (mm-failp ph)))))))

(local
 (defthm dtw-env
   (let ((env (a7-envelope-statement
               (a7-request-context (dr-witness-request pk params))
               (list (a7-credential-statement (dr-witness-issuer-params pk) nil nil '(0) cms)))))
     (implies (and (mm-octetsp pk) (equal (len pk) 96)
                   (mm-octetsp params) (<= (len params) 9)
                   (true-listp cms) (equal (len cms) 1))
              (and (mm-octetsp env)
                   (not (mm-failp env))
                   (< (len env) (expt 2 32)))))
   :rule-classes (:rewrite
                  (:linear :corollary
                           (implies (and (mm-octetsp pk) (equal (len pk) 96)
                                         (mm-octetsp params) (<= (len params) 9)
                                         (true-listp cms) (equal (len cms) 1))
                                    (< (len (a7-envelope-statement
                                             (a7-request-context (dr-witness-request pk params))
                                             (list (a7-credential-statement
                                                    (dr-witness-issuer-params pk) nil nil '(0)
                                                    cms))))
                                       (expt 2 32)))))
   :hints (("Goal" :in-theory (enable a7-u8)))))

(local
 (defthm dtw-holder-statements
   (let* ((request (dr-witness-request pk params))
          (slot (list (dr-witness-issuer-params pk) (list *dr-witness-attr-name*) '(0) cms rands))
          (hs (a7-holder-statements request (list (dr-witness-credential pk signature m))
                                    (list slot))))
     (implies (and (mm-octetsp pk) (equal (len pk) 96)
                   (mm-octetsp params) (<= (len params) 9)
                   (true-listp cms) (equal (len cms) 1))
              (and (not (mm-failp hs))
                   (equal hs
                          (list (a7-envelope-statement
                                 (a7-request-context request)
                                 (list (a7-credential-statement (dr-witness-issuer-params pk)
                                                                nil nil '(0) cms)))
                                '(nil)))
                   (mm-octetsp (nth 0 hs))
                   (< (len (nth 0 hs)) (expt 2 32)))))
   :hints (("Goal" :in-theory (e/d (a7-u8) (a7-credential-statement))))))

;; ---------------------------------------------------------------------------------------------
;; PrecomputeCommitment's values

(local
 (defthm dtw-car-random-scalars-canonical
   (implies (posp n)
            (mm-canonical-scalar (car (mm-calculate-random-scalars n rng))))
   :hints (("Goal" :expand ((mm-calculate-random-scalars n rng))
            :in-theory (enable mm-canonical-scalar)))))

(local
 (defthm dtw-true-listp-of-commitments-loop
   (implies (not (equal (mm-compute-commitments-loop s r y0 y1) :invalid))
            (true-listp (mm-compute-commitments-loop s r y0 y1)))))

(local
 (defthm dtw-pre-facts
   (let ((pre (mm-precompute-commitment (list m) '(0) '(:scalar) rng)))
     (implies (not (mm-failp pre))
              (and (not (mm-failp (mm-commitment-generators *mm-api-id*)))
                   (mm-canonical-scalar (car (cadr pre)))
                   (true-listp (car pre)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (mm-precompute-commitment mm-compute-commitments mm-failp)
                                   (mm-messages-to-scalars mm-compute-commitments-loop
                                    mm-calculate-random-scalars mm-canonical-scalar))))))

;; ---------------------------------------------------------------------------------------------
;; bbs_proof's proof (CD-9 (b) with PrecomputeCommitment, EV-C's honest.lisp)

(local
 (defthm dtw-bbs-proof-facts
   (let* ((ip (a7-cred-issuer-params cred))
          (schema (a7-ip-schema ip))
          (messages (a7-cred-messages cred))
          (types (a7-schema-message-types schema))
          (c-idx (cadr (mm-disclosure-indexes states (len messages))))
          (pre (mm-precompute-commitment (mm-select messages c-idx) c-idx types rng0))
          (bp (a7-bbs-proof cred ph states (cadr pre) attempt-rngs)))
     (implies (and (equal states (a7-disclosure-states request k schema))
                   (<= (len states) 128)
                   (a7-valid-schema schema)
                   (not (mm-failp pre))
                   (not (mm-failp bp)))
              (and (mm-octetsp bp)
                   (not (equal (octets-to-proof bp) :invalid))
                   (equal (nth 8 (octets-to-proof bp)) (car pre))
                   (<= (len bp) *a7-max-bbs-proof*))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance dtw-bbs-proof-is-proof-gen
                             (rands (cadr (mm-precompute-commitment
                                           (mm-select (dtw-msgs)
                                                      (cadr (mm-disclosure-indexes
                                                             states (len (dtw-msgs)))))
                                           (cadr (mm-disclosure-indexes states (len (dtw-msgs))))
                                           (dtw-types) rng0))))
                  (:instance cd7-precompute-then-proof-gen
                             (pk (dtw-pk)) (signature (dtw-sig)) (header (dtw-hdr))
                             (messages (dtw-msgs)) (message-types (dtw-types))
                             (message-disclosures states) (random-octets rng0)
                             (rng (nth (- (ev-good-attempt
                                           1 (dtw-pk) (dtw-sig) (dtw-hdr) ph (dtw-msgs)
                                           (dtw-types) states
                                           (cadr (mm-precompute-commitment
                                                  (mm-select (dtw-msgs)
                                                             (cadr (mm-disclosure-indexes
                                                                    states (len (dtw-msgs)))))
                                                  (cadr (mm-disclosure-indexes
                                                         states (len (dtw-msgs))))
                                                  (dtw-types) rng0))
                                           attempt-rngs)
                                          1)
                                       attempt-rngs)))
                  (:instance ev-bbs-proof-valid
                             (rands (cadr (mm-precompute-commitment
                                           (mm-select (dtw-msgs)
                                                      (cadr (mm-disclosure-indexes
                                                             states (len (dtw-msgs)))))
                                           (cadr (mm-disclosure-indexes states (len (dtw-msgs))))
                                           (dtw-types) rng0))))
                  (:instance ev-bbs-proof-length
                             (proof (a7-bbs-proof
                                     cred ph states
                                     (cadr (mm-precompute-commitment
                                            (mm-select (dtw-msgs)
                                                       (cadr (mm-disclosure-indexes
                                                              states (len (dtw-msgs)))))
                                            (cadr (mm-disclosure-indexes states (len (dtw-msgs))))
                                            (dtw-types) rng0))
                                     attempt-rngs))
                             (pk (dtw-pk)) (header (dtw-hdr))
                             (values (mm-select (dtw-msgs)
                                                (nth 1 (a7-message-indexes
                                                        request k
                                                        (a7-ip-schema (a7-cred-issuer-params
                                                                       cred))))))
                             (cms (nth 8 (octets-to-proof
                                          (a7-bbs-proof
                                           cred ph states
                                           (cadr (mm-precompute-commitment
                                                  (mm-select (dtw-msgs)
                                                             (cadr (mm-disclosure-indexes
                                                                    states (len (dtw-msgs)))))
                                                  (cadr (mm-disclosure-indexes
                                                         states (len (dtw-msgs))))
                                                  (dtw-types) rng0))
                                           attempt-rngs))))
                             (types (dtw-types))))
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(ev-proof-octets-p mm-octetsp))))))

;; ---------------------------------------------------------------------------------------------
;; present's plugin loop: DateRangeProve on the committed input (RP-3's witness)

(local
 (encapsulate
   ()
   (local (include-book "kestrel/arithmetic-light/integer-length" :dir :system))
   (defthm dtw-integer-length-bound
     (implies (and (integerp n) (<= 1 n) (< n (expt 2 32)))
              (<= (integer-length n) 32))
     :rule-classes (:rewrite :linear))))

(local
 (defthm dtw-present-plugins
   (let* ((request (dr-witness-request pk params))
          (cred (dr-witness-credential pk signature m))
          (slot (list (dr-witness-issuer-params pk) (list *dr-witness-attr-name*) '(0) cms rands))
          (input (a7-committed-input slot cred 0 *dr-witness-attr-name*))
          (ec (a7-env-context *dr-witness-nonce* env 0))
          (rp (dr-date-range-prove mw ec input params (car plugin-rngs)))
          (setup (dr-date-range-setup *dr-witness-attr* params))
          (lo (nth 0 setup))
          (hi (nth 1 setup))
          (gens (mm-commitment-generators *mm-api-id*)))
     (implies (and (mm-octetsp params) (<= (len params) 9)
                   (not (equal setup :invalid))
                   (<= mw (+ (- hi lo) 1))
                   (natp m) (<= lo m) (<= m hi)
                   (mm-canonical-scalar (car rands))
                   (not (mm-failp gens))
                   (equal (car cms) (mm-g1-add (mm-g1-mul (nth 0 gens) m)
                                               (mm-g1-mul (nth 1 gens) (car rands))))
                   (mm-octetsp env) (< (len env) (expt 2 32)))
              (and (not (equal input :invalid))
                   (equal (a7-present-plugins mw 0 (a7-req-plugins request) (list *dr-plugin-id*)
                                              (list cred) (list slot) *dr-witness-nonce* env
                                              plugin-rngs)
                          (list rp))
                   (not (mm-failp rp))
                   (mm-octetsp rp)
                   (<= (len rp) (+ 36 (* 144 32))))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance rp-3-date-proves
                             (input (a7-committed-input
                                     (list (dr-witness-issuer-params pk)
                                           (list *dr-witness-attr-name*) '(0) cms rands)
                                     (dr-witness-credential pk signature m) 0
                                     *dr-witness-attr-name*))
                             (ec (a7-env-context *dr-witness-nonce* env 0))
                             (rng (car plugin-rngs)))
                  (:instance dt-setup-range (attr *dr-witness-attr*)))
            :in-theory (e/d (rp-field-octets-p mm-octetsp)
                            (dr-date-range-prove dr-date-range-setup
                             mm-commitment-generators))))))

;; ---------------------------------------------------------------------------------------------
;; encode_presentation, validate_request, date_range_setup's params

(local
 (defthm dtw-encode
   (let ((pres (a7-encode-presentation (list nil) (list bp) (list *dr-plugin-id*) (list rp))))
     (implies (and (mm-octetsp bp) (<= (len bp) *a7-max-bbs-proof*)
                   (mm-octetsp rp) (<= (len rp) (+ 36 (* 144 32))))
              (and (not (mm-failp pres))
                   (mm-octetsp pres))))
   :hints (("Goal" :in-theory (enable a7-cat-list a7-fail-in a7-var8 a7-var32 a7-u8 a7-u16
                                      a7-u32 a7-uint)))))

(local
 (defthm dtw-validate
   (implies (<= (len params) 1024)
            (equal (a7-validate-request (dr-witness-request pk params)
                                        (list (dr-witness-issuer-params pk)))
                   :valid))))

(local
 (defthm dtw-setup-params-len
   (implies (not (equal (dr-date-range-setup attr params) :invalid))
            (<= (len params) 9))
   :rule-classes nil
   :hints (("Goal" :in-theory (enable dr-date-range-setup dr-decode-date-params)))))

;; ---------------------------------------------------------------------------------------------
;; present on the instance, for a slot of the shape prepare_credential returns

(local
 (defthm dtw-credential-fields
   (and (equal (a7-cred-issuer-params (dr-witness-credential pk signature m))
               (dr-witness-issuer-params pk))
        (equal (a7-cred-signature (dr-witness-credential pk signature m)) signature)
        (equal (a7-cred-messages (dr-witness-credential pk signature m)) (list m))
        (equal (nth 0 (dr-witness-credential pk signature m)) (dr-witness-issuer-params pk))
        (equal (nth 1 (dr-witness-credential pk signature m)) signature)
        (equal (nth 2 (dr-witness-credential pk signature m)) (list m)))))

(local (in-theory (disable dr-witness-credential)))

;; dtw-present-plugins as a rewrite rule, in the normal form of its left-hand side.
(local
 (defthm dtw-present-plugins-rw
   (let* ((cred (dr-witness-credential pk signature m))
          (slot (list (dr-witness-issuer-params pk) (list *dr-witness-attr-name*) '(0) cms rands))
          (input (a7-committed-input slot cred 0 *dr-witness-attr-name*))
          (ec (a7-env-context *dr-witness-nonce* env 0))
          (rp (dr-date-range-prove mw ec input params (car plugin-rngs)))
          (setup (dr-date-range-setup *dr-witness-attr* params))
          (lo (nth 0 setup))
          (hi (nth 1 setup))
          (gens (mm-commitment-generators *mm-api-id*)))
     (implies (and (mm-octetsp params) (<= (len params) 9)
                   (not (equal setup :invalid))
                   (<= mw (+ (- hi lo) 1))
                   (natp m) (<= lo m) (<= m hi)
                   (mm-canonical-scalar (car rands))
                   (not (mm-failp gens))
                   (equal (car cms) (mm-g1-add (mm-g1-mul (nth 0 gens) m)
                                               (mm-g1-mul (nth 1 gens) (car rands))))
                   (mm-octetsp env) (< (len env) (expt 2 32)))
              (equal (a7-present-plugins mw 0
                                         (list (list *dr-plugin-id* 0 *dr-witness-attr-name*
                                                     params))
                                         (list *dr-plugin-id*)
                                         (list cred) (list slot) *dr-witness-nonce* env
                                         plugin-rngs)
                     (list rp))))
   :hints (("Goal" :use dtw-present-plugins
            :in-theory (union-theories (theory 'minimal-theory) '(dtw-request-fields))))))

(local
 (defthm dtw-present-plugins-facts
   (let* ((cred (dr-witness-credential pk signature m))
          (slot (list (dr-witness-issuer-params pk) (list *dr-witness-attr-name*) '(0) cms rands))
          (input (a7-committed-input slot cred 0 *dr-witness-attr-name*))
          (ec (a7-env-context *dr-witness-nonce* env 0))
          (rp (dr-date-range-prove mw ec input params (car plugin-rngs)))
          (setup (dr-date-range-setup *dr-witness-attr* params))
          (lo (nth 0 setup))
          (hi (nth 1 setup))
          (gens (mm-commitment-generators *mm-api-id*)))
     (implies (and (mm-octetsp params) (<= (len params) 9)
                   (not (equal setup :invalid))
                   (<= mw (+ (- hi lo) 1))
                   (natp m) (<= lo m) (<= m hi)
                   (mm-canonical-scalar (car rands))
                   (not (mm-failp gens))
                   (equal (car cms) (mm-g1-add (mm-g1-mul (nth 0 gens) m)
                                               (mm-g1-mul (nth 1 gens) (car rands))))
                   (mm-octetsp env) (< (len env) (expt 2 32)))
              (and (mm-octetsp rp)
                   (<= (len rp) (+ 36 (* 144 32))))))
   :hints (("Goal" :use dtw-present-plugins
            :in-theory (theory 'minimal-theory)))))

(local (in-theory (disable a7-holder-statements a7-presentation-header a7-encode-presentation
                           a7-present-plugins a7-bbs-proof octets-to-proof dr-date-range-prove
                           a7-committed-input a7-envelope-statement a7-credential-statement
                           dr-date-range-setup)))

(local
 (defthm dtw-present-of-slot
   (let* ((request (dr-witness-request pk params))
          (cred (dr-witness-credential pk signature m))
          (setup (dr-date-range-setup *dr-witness-attr* params))
          (lo (nth 0 setup))
          (hi (nth 1 setup))
          (gens (mm-commitment-generators *mm-api-id*))
          (bp (a7-bbs-proof cred (a7-presentation-header request) '(:commit) rands
                            (car bbs-rngs)))
          (pres (a7-present mw request (list cred) (list slot) (list *dr-plugin-id*) bbs-rngs
                            plugin-rngs)))
     (implies (and (equal slot (list (dr-witness-issuer-params pk) (list *dr-witness-attr-name*)
                                     '(0) cms rands))
                   (mm-octetsp pk) (equal (len pk) 96)
                   (mm-octetsp params) (not (equal setup :invalid))
                   (natp m) (<= lo m) (<= m hi) (<= mw (+ (- hi lo) 1))
                   (true-listp cms) (equal (len cms) 1)
                   (mm-canonical-scalar (car rands))
                   (not (mm-failp gens))
                   (equal (car cms) (mm-g1-add (mm-g1-mul (nth 0 gens) m)
                                               (mm-g1-mul (nth 1 gens) (car rands))))
                   (not (mm-failp bp))
                   (mm-octetsp bp)
                   (not (equal (octets-to-proof bp) :invalid))
                   (equal (nth 8 (octets-to-proof bp)) cms)
                   (<= (len bp) *a7-max-bbs-proof*))
              (and (not (mm-failp pres))
                   (mm-octetsp pres))))
   :rule-classes nil
   :hints (("Goal" :use ((:instance dtw-setup-params-len (attr *dr-witness-attr*))
                         (:instance dtw-present-plugins-facts
                                    (env (a7-envelope-statement
                                          (a7-request-context (dr-witness-request pk params))
                                          (list (a7-credential-statement
                                                 (dr-witness-issuer-params pk)
                                                 nil nil '(0) cms))))))))))

;; ---------------------------------------------------------------------------------------------
;; Item 3: present returns a presentation, relative to (P)

(local
 (defthm dtw-witness-bbs-facts
   (let* ((pre (mm-precompute-commitment (list m) '(0) '(:scalar) rng))
          (request (dr-witness-request pk params))
          (cred (dr-witness-credential pk signature m))
          (bp (a7-bbs-proof cred (a7-presentation-header request) '(:commit) (cadr pre)
                            attempt-rngs)))
     (implies (and (not (mm-failp pre))
                   (not (mm-failp bp)))
              (and (mm-octetsp bp)
                   (not (equal (octets-to-proof bp) :invalid))
                   (equal (nth 8 (octets-to-proof bp)) (car pre))
                   (<= (len bp) *a7-max-bbs-proof*))))
   :rule-classes nil
   :hints (("Goal" :use ((:instance dtw-bbs-proof-facts
                                    (cred (dr-witness-credential pk signature m))
                                    (ph (a7-presentation-header (dr-witness-request pk params)))
                                    (states '(:commit))
                                    (request (dr-witness-request pk params)) (k 0)
                                    (rng0 rng)))
            :in-theory (disable mm-precompute-commitment)))))

;; Variable form: (P) on the slot's rands is (P) on the rands of a slot of that shape.
(local
 (defthm dtw-p-on-rands
   (implies (and (equal slot (list ip names idx cms rands))
                 (not (mm-failp (a7-bbs-proof cred ph states (a7-slot-commitment-rands slot)
                                              attempt-rngs))))
            (not (mm-failp (a7-bbs-proof cred ph states rands attempt-rngs))))
   :rule-classes nil
   :hints (("Goal" :in-theory (enable a7-slot-commitment-rands)))))

(local
 (defthm dtw-natp-not-octets
   (implies (natp m) (not (mm-octetsp m)))
   :hints (("Goal" :in-theory (enable mm-octetsp)))))

;; Item 3 (DR-TOP non-vacuity): on the instance (any 96-octet pk, any signature and randomness,
;; params with date_range_setup accepting them, m in [lo, hi], min_window at most hi - lo + 1),
;; if bbs_proof returns a proof (P), present returns a presentation, an octet string.
(defthm dr-top-witness-present
  (let* ((setup (dr-date-range-setup *dr-witness-attr* params))
         (lo (nth 0 setup))
         (hi (nth 1 setup))
         (pres (dr-witness-presentation mw pk signature m params rng bbs-rngs plugin-rngs)))
    (implies (and (mm-octetsp pk) (equal (len pk) 96)
                  (mm-octetsp params) (not (equal setup :invalid))
                  (natp m) (<= lo m) (<= m hi)
                  (<= mw (+ (- hi lo) 1))
                  (not (mm-failp (dr-witness-bbs-proof pk signature m params rng bbs-rngs))))
             (and (not (mm-failp pres))
                  (mm-octetsp pres))))
  :rule-classes nil
  :hints (("Goal"
           :use (dtw-slot-of-p
                 dtw-pre-facts
                 (:instance ev-precompute-opens
                            (msgs (list m)) (idx '(0)) (types '(:scalar)) (b 0))
                 (:instance dtw-p-on-rands
                            (slot (dr-witness-slot pk signature m params rng))
                            (ip (dr-witness-issuer-params pk))
                            (names (list *dr-witness-attr-name*)) (idx '(0))
                            (cms (car (mm-precompute-commitment (list m) '(0) '(:scalar) rng)))
                            (rands (cadr (mm-precompute-commitment (list m) '(0) '(:scalar)
                                                                   rng)))
                            (cred (dr-witness-credential pk signature m))
                            (ph (a7-presentation-header (dr-witness-request pk params)))
                            (states '(:commit))
                            (attempt-rngs (car bbs-rngs)))
                 (:instance dtw-witness-bbs-facts (attempt-rngs (car bbs-rngs)))
                 (:instance dtw-present-of-slot
                            (slot (dr-witness-slot pk signature m params rng))
                            (cms (car (mm-precompute-commitment (list m) '(0) '(:scalar) rng)))
                            (rands (cadr (mm-precompute-commitment (list m) '(0) '(:scalar)
                                                                   rng)))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(dr-witness-presentation dr-witness-bbs-proof
                                        dtw-witness-states dtw-natp-not-octets
                                        dtw-nth-0 dtw-nth-of-tuple
                                        (:e len) (:e <) (:e natp) car-cons cdr-cons)))))

;; ---------------------------------------------------------------------------------------------
;; DR-TOP's hypotheses together (relative to (P))

(local
 (defthm dtw-prepared-slots-of-witness
   (ev-prepared-slots-p 0 (list (dr-witness-slot pk signature m params rng))
                        (list (dr-witness-credential pk signature m))
                        (dr-witness-request pk params) (list rng))
   :hints (("Goal" :in-theory (enable dr-witness-slot)))))

(local
 (defthm dtw-issuers-of-witness
   (equal (a7-issuers-of (list (dr-witness-credential pk signature m)))
          (list (dr-witness-issuer-params pk)))))

;; Every hypothesis of dr-top holds on the instance, with registry ("date-range/1"),
;; issuers = (issuer_params), the presentation of dr-top-witness-present, p = 0 and the
;; transcripts of dr-top-witness-pairs, whenever (P) holds.
(defthm dr-top-witness
  (let* ((setup (dr-date-range-setup *dr-witness-attr* params))
         (lo (nth 0 setup))
         (hi (nth 1 setup))
         (registry (list *dr-plugin-id*))
         (credentials (list (dr-witness-credential pk signature m)))
         (slots (list (dr-witness-slot pk signature m params rng)))
         (issuers (list (dr-witness-issuer-params pk)))
         (request (dr-witness-request pk params))
         (presentation (dr-witness-presentation mw pk signature m params rng bbs-rngs
                                                plugin-rngs))
         (p 0)
         (pe (nth p (a7-req-plugins request)))
         (bbs1 (dr-top-witness-bbs1 issuers request presentation p))
         (bbs2 (dr-top-witness-bbs2 request credentials slots bbs-rngs p))
         (rp1 (dr-top-witness-rp1 issuers request presentation p))
         (rp2 (dr-top-witness-rp2 request credentials slots plugin-rngs presentation p)))
    (implies (and (mm-octetsp pk) (equal (len pk) 96)
                  (mm-octetsp params) (not (equal setup :invalid))
                  (natp m) (<= lo m) (<= m hi)
                  (<= mw (+ (- hi lo) 1))
                  (not (mm-failp (dr-witness-bbs-proof pk signature m params rng bbs-rngs))))
             (and (member-equal *dr-plugin-id* registry)
                  (not (mm-failp (a7-verify-presentation registry issuers request presentation)))
                  (natp p)
                  (< p (len (a7-req-plugins request)))
                  (equal (a7-pe-plugin-id pe) *dr-plugin-id*)
                  (a3b-transcript-pairs-p issuers request presentation p bbs1 bbs2 rp1 rp2))))
  :rule-classes nil
  :hints (("Goal"
           :use (dr-top-witness-present
                 (:instance ev-c-completeness
                            (request (dr-witness-request pk params))
                            (credentials (list (dr-witness-credential pk signature m)))
                            (slots (list (dr-witness-slot pk signature m params rng)))
                            (provers (list *dr-plugin-id*))
                            (registry (list *dr-plugin-id*))
                            (prep-rngs (list rng)))
                 (:instance dr-top-witness-pairs
                            (request (dr-witness-request pk params))
                            (credentials (list (dr-witness-credential pk signature m)))
                            (slots (list (dr-witness-slot pk signature m params rng)))
                            (provers (list *dr-plugin-id*))
                            (prep-rngs (list rng))
                            (p 0)))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(dr-witness-presentation dtw-prepared-slots-of-witness
                                        dtw-issuers-of-witness dtw-request-fields
                                        ev-date-provers-p ev-positions-natp
                                        (:e ev-date-provers-p) (:e ev-positions-natp)
                                        (:e member-equal) (:e natp) (:e len) (:e <)
                                        (:e a7-pe-plugin-id) (:e nth) (:e mm-failp)
                                        mm-failp car-cons cdr-cons a7-pe-credential
                                        a7-pe-plugin-id dtw-nth-0 dtw-nth-of-tuple len)))))

;; ---------------------------------------------------------------------------------------------
;; The instances: k = 16 digits (an age check) and k = 1

;; "Born on or before 2008-11-29" (18 years before 2026-11-29): params = encode_date_params(NONE,
;; 2008-11-29), so (lo, hi) = (0, pack_date(2008-11-29)) = (0, 40514), n = 40514, k(n) = 16; the
;; date of birth 1990-05-17 (pack_date 33620); min_window the default 372.
(defconst *dr-witness-age-params* (dr-encode-date-params :none '(2008 11 29)))
(defconst *dr-witness-age-m* (dr-pack-date 1990 5 17))

(defthm dr-top-witness-age
  (let* ((params *dr-witness-age-params*)
         (m *dr-witness-age-m*)
         (mw *dr-default-min-window*)
         (registry (list *dr-plugin-id*))
         (credentials (list (dr-witness-credential pk signature m)))
         (slots (list (dr-witness-slot pk signature m params rng)))
         (issuers (list (dr-witness-issuer-params pk)))
         (request (dr-witness-request pk params))
         (presentation (dr-witness-presentation mw pk signature m params rng bbs-rngs
                                                plugin-rngs))
         (p 0)
         (pe (nth p (a7-req-plugins request)))
         (bbs1 (dr-top-witness-bbs1 issuers request presentation p))
         (bbs2 (dr-top-witness-bbs2 request credentials slots bbs-rngs p))
         (rp1 (dr-top-witness-rp1 issuers request presentation p))
         (rp2 (dr-top-witness-rp2 request credentials slots plugin-rngs presentation p)))
    (implies (and (mm-octetsp pk) (equal (len pk) 96)
                  (not (mm-failp (dr-witness-bbs-proof pk signature m params rng bbs-rngs))))
             (and (equal (dr-date-range-setup *dr-witness-attr* params) '(0 40514))
                  (equal m 33620)
                  (equal (len (rp-range-bases 40514)) 16)
                  (not (mm-failp presentation))
                  (member-equal *dr-plugin-id* registry)
                  (not (mm-failp (a7-verify-presentation registry issuers request presentation)))
                  (natp p)
                  (< p (len (a7-req-plugins request)))
                  (equal (a7-pe-plugin-id pe) *dr-plugin-id*)
                  (a3b-transcript-pairs-p issuers request presentation p bbs1 bbs2 rp1 rp2))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance dr-top-witness (params *dr-witness-age-params*)
                            (m *dr-witness-age-m*) (mw *dr-default-min-window*))
                 (:instance dr-top-witness-present (params *dr-witness-age-params*)
                            (m *dr-witness-age-m*) (mw *dr-default-min-window*)))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '((:e dr-date-range-setup) (:e mm-octetsp) (:e natp)
                                        (:e nth) (:e <) (:e binary-+) (:e unary--)
                                        (:e rp-range-bases) (:e len) (:e equal))))))

;; k = 1: params = encode_date_params(2000-01-01, 2000-01-02), (lo, hi) = (37200, 37201), n = 1;
;; the date 2000-01-01; min_window 1.
(defconst *dr-witness-k1-params* (dr-encode-date-params '(2000 1 1) '(2000 1 2)))
(defconst *dr-witness-k1-m* (dr-pack-date 2000 1 1))

(defthm dr-top-witness-k1
  (let* ((params *dr-witness-k1-params*)
         (m *dr-witness-k1-m*)
         (mw 1)
         (registry (list *dr-plugin-id*))
         (credentials (list (dr-witness-credential pk signature m)))
         (slots (list (dr-witness-slot pk signature m params rng)))
         (issuers (list (dr-witness-issuer-params pk)))
         (request (dr-witness-request pk params))
         (presentation (dr-witness-presentation mw pk signature m params rng bbs-rngs
                                                plugin-rngs))
         (p 0)
         (pe (nth p (a7-req-plugins request)))
         (bbs1 (dr-top-witness-bbs1 issuers request presentation p))
         (bbs2 (dr-top-witness-bbs2 request credentials slots bbs-rngs p))
         (rp1 (dr-top-witness-rp1 issuers request presentation p))
         (rp2 (dr-top-witness-rp2 request credentials slots plugin-rngs presentation p)))
    (implies (and (mm-octetsp pk) (equal (len pk) 96)
                  (not (mm-failp (dr-witness-bbs-proof pk signature m params rng bbs-rngs))))
             (and (equal (dr-date-range-setup *dr-witness-attr* params) '(37200 37201))
                  (equal m 37200)
                  (equal (len (rp-range-bases 1)) 1)
                  (not (mm-failp presentation))
                  (member-equal *dr-plugin-id* registry)
                  (not (mm-failp (a7-verify-presentation registry issuers request presentation)))
                  (natp p)
                  (< p (len (a7-req-plugins request)))
                  (equal (a7-pe-plugin-id pe) *dr-plugin-id*)
                  (a3b-transcript-pairs-p issuers request presentation p bbs1 bbs2 rp1 rp2))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance dr-top-witness (params *dr-witness-k1-params*)
                            (m *dr-witness-k1-m*) (mw 1))
                 (:instance dr-top-witness-present (params *dr-witness-k1-params*)
                            (m *dr-witness-k1-m*) (mw 1)))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '((:e dr-date-range-setup) (:e mm-octetsp) (:e natp)
                                        (:e nth) (:e <) (:e binary-+) (:e unary--)
                                        (:e rp-range-bases) (:e len) (:e equal))))))
