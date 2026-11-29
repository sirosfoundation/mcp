; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; CD-7 (a): the verifier's pseudocode of the ETSI profile "BBS with Committed Disclosures"
; (TS 119 476-2 Annex A): ProofVerify (A.5.5.5), CoreProofVerify (A.5.6.5), ProofVerifyInit
; (A.5.7.4) and ProofChallengeCalculate (A.5.7.5), SHA-256 suite (api_id = *mm-api-id*).
;
; Theorems:
;  - cd7-proof-verify-accepts: ProofVerify returns VALID exactly when
;      (1) the checks of cd7-verify-checks pass: ProofVerify's own validation and parse
;          checks (A.5.5.5), create_generators(L + 1, api_id) succeeds, octets_to_pubkey(PK)
;          succeeds (A.5.6.5), Length(header) <= 2^64 - 1 (calculate_domain does not ABORT,
;          A.6.2.3), commitment_generators(api_id) succeeds (A.5.7.4), Length(ph) <= 2^64 - 1
;          (A.5.7.5 does not ABORT);
;      (2) the pairing check holds on (A_bar, B_bar, W) (A.5.6.5, cd7-pairing-ok);
;      (3) the proof's challenge equals hash_to_scalar(c_octs, proof_challenge_dst), where
;          proof_challenge_dst = api_id || "COM_DIS_ETSI_PROOF_V1_H2S_" (A.5.2.1), with
;          c_octs = serialize(c_arr) || ctx of A.5.7.5 (proof-challenge-octets, CD-6) on the
;          statement (disclosed indexes and scalars, A_bar, B_bar, D, domain, commitment
;          indexes and commitments, ph) and the recomputed (T1, T2, C_tildes) =
;          cd7-recompute(...) (Recompute, recompute.lisp).
;    Every other check of the four procedures is implied by these (the lemmas below say
;    which): valid_proof_tuple (by octets_to_proof, CD-5), valid_generators (by
;    create_generators), valid_indexes, disjoint, the lengths, valid_message_vector of the
;    disclosed scalars, nonidentity(commitments), the range of domain, and every check of
;    ProofChallengeCalculate (in_g1 of T1, T2, C_tildes by closure of the operations).
;  - cd7-verify-challenge-input: under (1) and for an octet-string ph, c_octs is an octet
;    string and the inputs of ProofChallengeCalculate have the shape CD-6 needs, so
;    cd6-challenge-octets-injective applies to the c_octs of (3).
;  - cd7-proof-dst-is-mm4-entry: the DST of (3) is MM-4's (:etsi-proof-challenge :sha256).
;
; Error results: the text says "IF x is INVALID RETURN INVALID"; an ABORT of a subroutine
; ends the caller too (A.2.1), so the model returns ABORT where a subroutine aborts. Neither
; is VALID. calculate_domain's result is not checked by the text; the model returns its
; INVALID, which cannot occur after valid_generators (mm-calculate-domain-valid).

(in-package "ETSI-CD")

(include-book "indexes")
(include-book "../etsi/proof-encoding")
(include-book "../etsi/challenge-input")
(include-book "../etsi/dst-bridge")
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/len" :dir :system))

;; ---------------------------------------------------------------------------------------------
;; The proof challenge DST (A.5.2.1, A.5.7.5)

;; A.5.7.5: hash_to_scalar(c_octs, proof_challenge_dst), with the parameter proof_challenge_dst
;; "formed from the input api_id" (A.5.2.1): api_id || "COM_DIS_ETSI_PROOF_V1_H2S_".
(defun cd7-proof-dst (api-id)
  (append api-id (mm-ascii "COM_DIS_ETSI_PROOF_V1_H2S_")))

;; The DST of the model is MM-4's entry (:etsi-proof-challenge :sha256) (dst-bridge.lisp), so
;; MM-4's distinctness theorems are about the tag this model hashes with.
(defthm cd7-proof-dst-is-mm4-entry
  (equal (cd7-proof-dst *mm-api-id*)
         (all-dsts-entry '(:etsi-proof-challenge :sha256)))
  :rule-classes nil)

;; ---------------------------------------------------------------------------------------------
;; The pairing check (A.5.6.5)
;;
;; (cd7-pairing-ok A_bar B_bar W): h(A_bar, W) * h(B_bar, -BP2) = Identity_GT, as A.5.6.5
;; writes it ("IF h(proof_result.A_bar, W) * h(proof_result.B_bar, -BP2) != Identity_GT
;; RETURN INVALID"), with the pairing, GT and G2 of the curve model (../curve/model.lisp, G-1).
;; Disabled: the CD-7 theorems are about the procedure and treat it as a boolean predicate;
;; the pairing's properties are used through the theory CURVE-LAWS (curve/pairing.lisp).

(defun cd7-pairing-ok (a-bar b-bar w)
  (equal (mm-gt-mul (mm-pairing a-bar w)
                    (mm-pairing b-bar (mm-g2-neg (mm-g2-bp2))))
         (mm-gt-identity)))

(defthm booleanp-of-cd7-pairing-ok
  (booleanp (cd7-pairing-ok a-bar b-bar w))
  :rule-classes :type-prescription)

(in-theory (disable cd7-pairing-ok))

;; ---------------------------------------------------------------------------------------------
;; The procedures

;; A.5.7.4 ProofVerifyInit(PK, proof, generators, header, disclosed_messages,
;; disclosed_indexes, commitment_indexes, api_id). PROOF is the parsed tuple of A.6.2.4.5.
;; Returns init_res = (A_bar, B_bar, D, T1, T2, domain, C_tildes), :INVALID or :ABORT.
(defun cd7-proof-verify-init (pk proof generators header disclosed-messages disclosed-indexes
                                 commitment-indexes api-id)
  (if (not (valid-proof-tuple proof))
      :invalid
    (let* ((a-bar (nth 0 proof))
           (b-bar (nth 1 proof))
           (d (nth 2 proof))
           (m-hats (nth 6 proof))
           (n (nth 7 proof))
           (u (len m-hats))
           (r (len disclosed-indexes))
           (l (+ r u)))
      (cond ((not (mm-valid-generators generators l)) :invalid)
            ((or (not (mm-valid-indexes disclosed-indexes l))
                 (not (mm-valid-indexes commitment-indexes l))
                 (not (mm-disjoint disclosed-indexes commitment-indexes)))
             :invalid)
            ((or (not (equal (len disclosed-messages) r))
                 (not (mm-valid-message-vector disclosed-messages))
                 (not (equal (len commitment-indexes) n)))
             :invalid)
            (t
             (let* ((q1 (nth 0 generators))
                    (msg-generators (mm-slice generators 1 l))
                    (domain (mm-calculate-domain pk q1 msg-generators header api-id)))
               (if (mm-failp domain)
                   domain
                 ;; T1, Bv, T2 here; commitment_generators; C_tildes. The model computes
                 ;; the three together after commitment_generators (no step between them
                 ;; can fail).
                 (let ((commitment-gens (mm-commitment-generators api-id)))
                   (if (mm-failp commitment-gens)
                       commitment-gens
                     (let ((rec (cd7-recompute (mm-g1-p1) q1 msg-generators
                                               (nth 0 commitment-gens)
                                               (nth 1 commitment-gens)
                                               domain disclosed-messages disclosed-indexes
                                               commitment-indexes proof)))
                       (list a-bar b-bar d (nth 0 rec) (nth 1 rec) domain
                             (nth 2 rec))))))))))))

;; A.5.7.5 ProofChallengeCalculate(init_res, disclosed_messages, disclosed_indexes,
;; commitments, commitment_indexes, ph, api_id): c_octs (proof-challenge-octets,
;; challenge-input.lisp, CD-6) hashed with the proof DST.
(defun cd7-proof-challenge-calculate (init-res disclosed-messages disclosed-indexes
                                               commitments commitment-indexes ph api-id)
  (let ((c-octs (proof-challenge-octets init-res disclosed-messages disclosed-indexes
                                        commitments commitment-indexes ph)))
    (if (mm-failp c-octs)
        c-octs
      (mm-hash-to-scalar c-octs (cd7-proof-dst api-id)))))

;; A.5.6.5 CoreProofVerify(PK, proof, generators, header, ph, disclosed_messages,
;; disclosed_indexes, commitment_indexes, commitments, api_id). octets_to_proof is CD-5's
;; (proof-encoding.lisp); proof_result.F is (nth i proof-result) for the i-th field of
;; A.6.2.4.5.
(defun cd7-core-proof-verify (pk proof generators header ph disclosed-messages
                                 disclosed-indexes commitment-indexes commitments api-id)
  (let ((proof-result (octets-to-proof proof)))
    (if (eq proof-result :invalid)
        :invalid
      (let ((w (mm-octets-to-pubkey pk)))
        (if (eq w :invalid)
            :invalid
          (let* ((r (len disclosed-indexes))
                 (l (+ (len (nth 6 proof-result)) r))
                 (n (nth 7 proof-result)))
            (cond ((or (> l *mm-max-l*)
                       (not (mm-valid-generators generators l)))
                   :invalid)
                  ((or (not (mm-valid-indexes disclosed-indexes l))
                       (not (mm-valid-indexes commitment-indexes l))
                       (not (mm-disjoint disclosed-indexes commitment-indexes)))
                   :invalid)
                  ((or (not (equal (len disclosed-messages) r))
                       (not (mm-valid-message-vector disclosed-messages)))
                   :invalid)
                  ((or (not (equal (len commitment-indexes) n))
                       (not (equal (len commitments) n)))
                   :invalid)
                  ((or (not (equal commitments (nth 8 proof-result)))
                       (not (nonidentity commitments)))
                   :invalid)
                  (t
                   (let ((init-res (cd7-proof-verify-init pk proof-result generators header
                                                          disclosed-messages
                                                          disclosed-indexes
                                                          commitment-indexes api-id)))
                     (if (mm-failp init-res)
                         init-res
                       (let ((c (cd7-proof-challenge-calculate
                                 init-res disclosed-messages disclosed-indexes commitments
                                 commitment-indexes ph api-id)))
                         (cond ((mm-failp c) c)
                               ((not (equal c (nth 10 proof-result))) :invalid)
                               ((not (cd7-pairing-ok (nth 0 proof-result) (nth 1 proof-result)
                                                     w))
                                :invalid)
                               (t :valid)))))))))))))

;; A.5.5.5 ProofVerify(PK, proof, header, ph, disclosed_messages, commitments, message_types,
;; message_disclosures), with the profile's api_id (A.5.2.1). The same as mm-proof-verify
;; (mm/interface.lisp, MM-1b) with CD-5's octets_to_proof and the CoreProofVerify above.
(defun cd7-proof-verify (pk proof header ph disclosed-messages commitments message-types
                            message-disclosures)
  (let ((l (len message-disclosures)))
    (if (or (not (equal (len message-types) l))
            (not (mm-valid-message-types message-types)))
        :invalid
      (let ((indexes (mm-disclosure-indexes message-disclosures l)))
        (if (eq indexes :invalid)
            :invalid
          (let* ((disclosed-indexes (car indexes))
                 (commitment-indexes (cadr indexes))
                 (r (len disclosed-indexes))
                 (n (len commitment-indexes)))
            (if (or (not (equal (len disclosed-messages) r))
                    (not (equal (len commitments) n)))
                :invalid
              (let* ((disclosed-types (mm-select message-types disclosed-indexes))
                     (disclosed-scalars (mm-messages-to-scalars disclosed-messages
                                                                disclosed-types *mm-api-id*)))
                (if (mm-failp disclosed-scalars)
                    disclosed-scalars
                  (let ((proof-result (octets-to-proof proof)))
                    (cond ((eq proof-result :invalid) :invalid)
                          ((or (not (equal (len (nth 6 proof-result)) (- l r)))
                               (not (equal (nth 7 proof-result) n)))
                           :invalid)
                          ((not (equal (nth 8 proof-result) commitments))
                           :invalid)
                          (t
                           (let ((generators (mm-create-generators (+ l 1) *mm-api-id*)))
                             (if (mm-failp generators)
                                 generators
                               (cd7-core-proof-verify pk proof generators header ph
                                                      disclosed-scalars disclosed-indexes
                                                      commitment-indexes commitments
                                                      *mm-api-id*)))))))))))))))

;; ---------------------------------------------------------------------------------------------
;; The checks that remain (CD-7 (a), condition (1))

(defun cd7-verify-checks (pk proof header ph disclosed-messages commitments message-types
                             message-disclosures)
  (let* ((l (len message-disclosures))
         (indexes (mm-disclosure-indexes message-disclosures l))
         (disclosed-indexes (car indexes))
         (commitment-indexes (cadr indexes))
         (r (len disclosed-indexes))
         (n (len commitment-indexes))
         (disclosed-scalars (mm-messages-to-scalars disclosed-messages
                                                    (mm-select message-types disclosed-indexes)
                                                    *mm-api-id*))
         (proof-result (octets-to-proof proof)))
    (and
     ;; A.5.5.5, "// Input Validation"
     (equal (len message-types) l)
     (mm-valid-message-types message-types)
     (not (eq indexes :invalid))
     (equal (len disclosed-messages) r)
     (equal (len commitments) n)
     (not (mm-failp disclosed-scalars))
     ;; A.5.5.5, "// Proof Parsing"
     (not (eq proof-result :invalid))
     (equal (len (nth 6 proof-result)) (- l r))
     (equal (nth 7 proof-result) n)
     (equal (nth 8 proof-result) commitments)
     ;; A.5.5.5, "// Proof Verification": create_generators(L + 1, api_id)
     (not (mm-failp (mm-create-generators (+ l 1) *mm-api-id*)))
     ;; A.5.6.5: octets_to_pubkey(PK)
     (not (eq (mm-octets-to-pubkey pk) :invalid))
     ;; A.5.7.4 calculate_domain (A.6.2.3: ABORT if Length(header) > 2^64 - 1)
     (<= (len header) *u64-max*)
     ;; A.5.7.4: commitment_generators(api_id)
     (not (mm-failp (mm-commitment-generators *mm-api-id*)))
     ;; A.5.7.5: ABORT if Length(ph) > 2^64 - 1
     (<= (len ph) *u64-max*))))

;; ---------------------------------------------------------------------------------------------
;; Lemmas: the two models' predicates

(local
 (defthm valid-indexes-loop-is-mm
   (equal (valid-indexes-loop i l)
          (mm-valid-indexes-loop i l))))

(local
 (defthm mm-valid-indexes-loop-weaken
   (implies (and (mm-valid-indexes-loop i l)
                 (<= l l2))
            (mm-valid-indexes-loop i l2))))

(local
 (defthm canonical-scalar-is-mm
   (equal (canonical-scalar x)
          (mm-canonical-scalar x))))

(local
 (defthm valid-scalars-is-mm
   (equal (valid-scalars x)
          (mm-valid-scalars x))))

(local
 (defthm disjoint-is-mm
   (equal (disjoint i j)
          (mm-disjoint i j))))

;; The two models' point predicates are one (the curve model, G-1): in_g1 and nonidentity of
;; etsi/encoding.lisp are mm/core.lisp's, and the two decode_G1 models agree (each reading of
;; octets_to_point_E1's INVALID is rejected by the subgroup check). Disabled; for CD-9.
(defthm in-g1-is-mm
  (equal (in-g1 ps)
         (mm-in-g1 ps)))

(defthm nonidentity-is-mm
  (equal (nonidentity ps)
         (mm-nonidentity ps)))

(defthm decode-g1-is-mm
  (equal (decode-g1 octets allow-identity)
         (if (eq (mm-decode-g1 octets allow-identity) :invalid)
             nil
           (mm-decode-g1 octets allow-identity)))
  :hints (("Goal" :in-theory (enable decode-g1 curve-g1-subgroup-check curve-g1p-not-invalid))))

(in-theory (disable in-g1-is-mm nonidentity-is-mm decode-g1-is-mm))

;; ---------------------------------------------------------------------------------------------
;; Lemmas: create_generators returns valid generators (A.6.1.1, A.6.1.4)

(local
 (defthm mm-in-g1-of-append
   (equal (mm-in-g1 (append a b))
          (and (mm-in-g1 a) (mm-in-g1 b)))))

(local
 (defthm mm-nonidentity-of-append
   (equal (mm-nonidentity (append a b))
          (and (mm-nonidentity a) (mm-nonidentity b)))))

(local
 (defthm member-equal-of-append
   (iff (member-equal x (append a b))
        (or (member-equal x a) (member-equal x b)))))

(local
 (defthm no-duplicatesp-equal-of-append-singleton
   (implies (true-listp a)
            (equal (no-duplicatesp-equal (append a (list g)))
                   (and (no-duplicatesp-equal a)
                        (not (member-equal g a)))))))

(local
 (defthm intersectp-equal-singleton
   (iff (intersectp-equal a (list g))
        (member-equal g a))))

(local
 (defthm create-generators-loop-valid
   (let ((res (mm-create-generators-loop i count v gens seed-dst gen-dst)))
     (implies (and (not (mm-failp res))
                   (true-listp gens)
                   (mm-in-g1 gens)
                   (mm-nonidentity gens)
                   (not (member-equal (mm-g1-p1) gens))
                   (no-duplicatesp-equal gens)
                   (natp i)
                   (natp count)
                   (<= i (+ 1 count)))
              (and (true-listp res)
                   (mm-in-g1 res)
                   (mm-nonidentity res)
                   (not (member-equal (mm-g1-p1) res))
                   (no-duplicatesp-equal res)
                   (equal (len res) (+ (len gens) (- (+ 1 count) i))))))
   :hints (("Goal" :induct (mm-create-generators-loop i count v gens seed-dst gen-dst)))))

;; create_generators(L + 1, api_id) succeeds only with L + 1 distinct points of G1, none the
;; identity or P1: valid_generators(generators, L).
(defthm cd7-create-generators-valid
  (implies (and (not (mm-failp (mm-create-generators (+ l 1) api-id)))
                (natp l))
           (mm-valid-generators (mm-create-generators (+ l 1) api-id) l))
  :rule-classes nil
  :hints (("Goal" :use (:instance create-generators-loop-valid
                                  (i 1) (count (+ 1 l)) (gens nil)
                                  (seed-dst (append api-id (mm-ascii "SIG_GENERATOR_SEED_")))
                                  (gen-dst (append api-id (mm-ascii "SIG_GENERATOR_DST_")))
                                  (v (mm-expand-message-xmd
                                      (append api-id (mm-ascii "MESSAGE_GENERATOR_SEED"))
                                      (append api-id (mm-ascii "SIG_GENERATOR_SEED_"))
                                      *mm-expand-len*)))
           :in-theory (e/d (mm-valid-generators)
                           (create-generators-loop-valid mm-create-generators-loop
                                                         (:e mm-ascii))))))

(defthm cd7-valid-generators-bound
  (implies (mm-valid-generators generators l)
           (<= l *mm-max-l*))
  :rule-classes :forward-chaining
  :hints (("Goal" :in-theory (enable mm-valid-generators))))

;; ---------------------------------------------------------------------------------------------
;; Lemmas: calculate_domain with the profile's api_id (A.6.2.3)

(defthm cd7-calculate-domain-profile
  (implies (and (mm-g1p q1)
                (mm-in-g1 h-points)
                (<= (len h-points) *mm-max-l*))
           (let ((domain (mm-calculate-domain pk q1 h-points header *mm-api-id*)))
             (and (iff (mm-failp domain)
                       (> (len header) *u64-max*))
                  (implies (not (mm-failp domain))
                           (mm-canonical-scalar domain)))))
  :rule-classes nil
  :hints (("Goal" :use (mm-calculate-domain-valid mm-calculate-domain-range)
           :in-theory (e/d (mm-calculate-domain mm-hash-to-scalar-abort)
                           (mm-calculate-domain-valid mm-calculate-domain-range)))))

;; ---------------------------------------------------------------------------------------------
;; Lemmas: a parsed proof (valid_proof_tuple, A.6.2.4.5)

(defthm cd7-valid-proof-tuple-facts
  (implies (valid-proof-tuple pr)
           (and (true-listp pr)
                (equal (len pr) 11)
                (natp (nth 7 pr))
                (true-listp (nth 6 pr))
                (true-listp (nth 8 pr))
                (true-listp (nth 9 pr))
                (equal (len (nth 8 pr)) (nth 7 pr))
                (equal (len (nth 9 pr)) (nth 7 pr))
                (<= (nth 7 pr) (len (nth 6 pr)))
                (<= (len (nth 6 pr)) (- (expt 2 64) 2))
                (g1-pointp (car pr))
                (g1-pointp (nth 1 pr))
                (g1-pointp (nth 2 pr))
                (in-g1 (nth 8 pr))
                (not (equal (car pr) (identity-g1)))
                (not (equal (nth 1 pr) (identity-g1)))
                (not (equal (nth 2 pr) (identity-g1)))
                (nonidentity (nth 8 pr))))
  :rule-classes ((:forward-chaining :trigger-terms ((valid-proof-tuple pr)))))

;; ---------------------------------------------------------------------------------------------
;; Lemmas: c_octs (A.5.7.5, A.6.1.5) is an octet string once the checks pass

(local
 (defun u64-listp (x)
   (if (endp x)
       t
     (and (natp (car x))
          (<= (car x) *u64-max*)
          (u64-listp (cdr x))))))

(local
 (defthm u64-listp-when-mm-valid-indexes-loop
   (implies (and (mm-valid-indexes-loop i l)
                 (<= l (expt 2 64)))
            (u64-listp i))))

(local
 (defthm serialize-of-disclosed-fields-ok
   (implies (and (u64-listp is)
                 (mm-valid-scalars ms)
                 (equal (len ms) (len is)))
            (not (equal (serialize (disclosed-fields is ms)) :invalid)))))

(local
 (defthm serialize-of-commitment-fields-ok
   (implies (and (u64-listp js)
                 (in-g1 cs)
                 (in-g1 cts)
                 (equal (len cs) (len js))
                 (equal (len cts) (len js)))
            (not (equal (serialize (commitment-fields js cs cts)) :invalid)))))

(local
 (defthm equal-of-append-and-abort
   (equal (equal (append a b) :abort)
          (and (atom a) (equal b :abort)))))

(local
 (defthm consp-of-presentation-context
   (implies (and (<= (len ph) *u64-max*)
                 (<= (len commitments) *u64-max*)
                 (in-g1 commitments)
                 (nonidentity commitments))
            (and (consp (presentation-context ph commitments))
                 (not (equal (presentation-context ph commitments) :invalid))
                 (not (equal (presentation-context ph commitments) :abort))))))

(local
 (defthm consp-of-append-right
   (implies (consp b) (consp (append a b)))))

(defthm cd7-proof-challenge-octets-ok
  (let ((res (proof-challenge-octets (list a-bar b-bar d t1 t2 domain c-tildes)
                                     disclosed-messages disclosed-indexes commitments
                                     commitment-indexes ph)))
    (implies (and (mm-valid-indexes disclosed-indexes l)
                  (natp l)
                  (mm-valid-indexes commitment-indexes l)
                  (mm-disjoint disclosed-indexes commitment-indexes)
                  (equal (len disclosed-messages) (len disclosed-indexes))
                  (mm-valid-scalars disclosed-messages)
                  (mm-canonical-scalar domain)
                  (equal (len commitments) (len commitment-indexes))
                  (equal (len c-tildes) (len commitment-indexes))
                  (in-g1 commitments)
                  (in-g1 c-tildes)
                  (nonidentity commitments)
                  (g1-pointp a-bar) (g1-pointp b-bar) (g1-pointp d)
                  (g1-pointp t1) (g1-pointp t2)
                  (not (equal a-bar (identity-g1)))
                  (not (equal b-bar (identity-g1)))
                  (not (equal d (identity-g1)))
                  (<= (len ph) *u64-max*))
             (consp res)))
  :rule-classes nil
  :hints (("Goal" :use ((:instance mm-valid-indexes-len (idx disclosed-indexes))
                        (:instance mm-valid-indexes-len (idx commitment-indexes)))
           :in-theory (disable presentation-context mm-valid-indexes-len))))

(defthm cd7-proof-challenge-octets-long-ph
  (implies (> (len ph) *u64-max*)
           (equal (proof-challenge-octets init-res disclosed-messages disclosed-indexes
                                          commitments commitment-indexes ph)
                  :abort)))

;; hash_to_scalar with the proof DST (74 octets) returns a scalar.
(defthm cd7-hash-proof-dst
  (and (natp (mm-hash-to-scalar msg (cd7-proof-dst *mm-api-id*)))
       (not (mm-failp (mm-hash-to-scalar msg (cd7-proof-dst *mm-api-id*))))))

;; ---------------------------------------------------------------------------------------------
;; ProofVerifyInit and CoreProofVerify after their checks

(defthm cd7-proof-verify-init-value
  (let ((l (+ (len disclosed-indexes) (len (nth 6 pr)))))
    (implies (and (valid-proof-tuple pr)
                  (mm-valid-generators generators l)
                  (mm-valid-indexes disclosed-indexes l)
                  (mm-valid-indexes commitment-indexes l)
                  (mm-disjoint disclosed-indexes commitment-indexes)
                  (equal (len disclosed-messages) (len disclosed-indexes))
                  (mm-valid-message-vector disclosed-messages)
                  (equal (len commitment-indexes) (nth 7 pr)))
             (equal (cd7-proof-verify-init pk pr generators header disclosed-messages
                                           disclosed-indexes commitment-indexes api-id)
                    (let* ((q1 (nth 0 generators))
                           (msg-generators (mm-slice generators 1 l))
                           (domain (mm-calculate-domain pk q1 msg-generators header api-id))
                           (commitment-gens (mm-commitment-generators api-id)))
                      (cond ((mm-failp domain) domain)
                            ((mm-failp commitment-gens) commitment-gens)
                            (t (let ((rec (cd7-recompute (mm-g1-p1) q1 msg-generators
                                                         (nth 0 commitment-gens)
                                                         (nth 1 commitment-gens)
                                                         domain disclosed-messages
                                                         disclosed-indexes commitment-indexes
                                                         pr)))
                                 (list (nth 0 pr) (nth 1 pr) (nth 2 pr) (nth 0 rec) (nth 1 rec)
                                       domain (nth 2 rec)))))))))
  :hints (("Goal" :in-theory (disable mm-calculate-domain mm-commitment-generators
                                      (:e mm-commitment-generators) cd7-recompute
                                      valid-proof-tuple mm-valid-generators mm-valid-indexes
                                      mm-valid-message-vector mm-slice))))

(local
 (defmacro cd7-rec-terms (l)
  `(cd7-recompute (mm-g1-p1) (nth 0 generators) (mm-slice generators 1 ,l)
                  (nth 0 (mm-commitment-generators *mm-api-id*))
                  (nth 1 (mm-commitment-generators *mm-api-id*))
                  (mm-calculate-domain pk (nth 0 generators) (mm-slice generators 1 ,l) header
                                       *mm-api-id*)
                  disclosed-messages disclosed-indexes commitment-indexes (octets-to-proof proof))))

(defthm cd7-core-proof-verify-value
  (let* ((pr (octets-to-proof proof))
         (w (mm-octets-to-pubkey pk))
         (q1 (nth 0 generators))
         (msg-generators (mm-slice generators 1 l))
         (domain (mm-calculate-domain pk q1 msg-generators header *mm-api-id*))
         (cg (mm-commitment-generators *mm-api-id*))
         (rec (cd7-recompute (mm-g1-p1) q1 msg-generators (nth 0 cg) (nth 1 cg) domain
                             disclosed-messages disclosed-indexes commitment-indexes pr))
         (c-octs (proof-challenge-octets (list (nth 0 pr) (nth 1 pr) (nth 2 pr)
                                               (nth 0 rec) (nth 1 rec) domain (nth 2 rec))
                                         disclosed-messages disclosed-indexes commitments
                                         commitment-indexes ph)))
    (implies (and (not (equal pr :invalid))
                  (equal (len (nth 6 pr)) (- l (len disclosed-indexes)))
                  (natp l)
                  (not (equal w :invalid))
                  (mm-valid-generators generators l)
                  (mm-valid-indexes disclosed-indexes l)
                  (mm-valid-indexes commitment-indexes l)
                  (mm-disjoint disclosed-indexes commitment-indexes)
                  (equal (len disclosed-messages) (len disclosed-indexes))
                  (mm-valid-message-vector disclosed-messages)
                  (equal (nth 7 pr) (len commitment-indexes))
                  (equal (nth 8 pr) commitments))
             (equal (cd7-core-proof-verify pk proof generators header ph disclosed-messages
                                           disclosed-indexes commitment-indexes commitments
                                           *mm-api-id*)
                    (cond ((> (len header) *u64-max*) :abort)
                          ((mm-failp cg) cg)
                          ((> (len ph) *u64-max*) :abort)
                          ((not (equal (nth 10 pr)
                                       (mm-hash-to-scalar c-octs (cd7-proof-dst *mm-api-id*))))
                           :invalid)
                          ((not (cd7-pairing-ok (nth 0 pr) (nth 1 pr) w)) :invalid)
                          (t :valid)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance cd5-decode-valid (s proof))
                        (:instance cd7-calculate-domain-profile
                                   (q1 (nth 0 generators))
                                   (h-points (mm-slice generators 1 l)))
                        (:instance cd7-proof-challenge-octets-ok
                                   (a-bar (nth 0 (octets-to-proof proof)))
                                   (b-bar (nth 1 (octets-to-proof proof)))
                                   (d (nth 2 (octets-to-proof proof)))
                                   (commitments (nth 8 (octets-to-proof proof)))
                                   (t1 (nth 0 (cd7-rec-terms l)))
                                   (t2 (nth 1 (cd7-rec-terms l)))
                                   (c-tildes (nth 2 (cd7-rec-terms l)))
                                   (domain (mm-calculate-domain pk (nth 0 generators) (mm-slice generators 1 l) header *mm-api-id*))))
           :in-theory (e/d (cd7-proof-verify-init-value)
                           (cd5-decode-valid
                            cd5-decode-count mm-1-octets-to-pubkey-extra-rejections
                            mm-calculate-domain mm-commitment-generators
                            (:e mm-commitment-generators) cd7-recompute
                            valid-proof-tuple mm-valid-generators mm-valid-indexes
                            mm-valid-message-vector mm-slice octets-to-proof
                            mm-octets-to-pubkey proof-challenge-octets mm-hash-to-scalar
                            cd7-proof-verify-init mm-complement)))))

(defthm cd7-core-proof-verify-not-valid
  (implies (or (equal (octets-to-proof proof) :invalid)
               (equal (mm-octets-to-pubkey pk) :invalid))
           (not (equal (cd7-core-proof-verify pk proof generators header ph disclosed-messages
                                              disclosed-indexes commitment-indexes commitments
                                              api-id)
                       :valid)))
  :hints (("Goal" :in-theory (disable octets-to-proof mm-octets-to-pubkey cd7-proof-verify-init
                                      cd7-proof-challenge-calculate mm-valid-generators
                                      mm-valid-indexes mm-valid-message-vector))))

(local
(defmacro cd7-verifier-values (&rest body)
  `(let* ((l (len message-disclosures))
          (indexes (mm-disclosure-indexes message-disclosures l))
          (disclosed-indexes (car indexes))
          (commitment-indexes (cadr indexes))
          (disclosed-scalars (mm-messages-to-scalars disclosed-messages
                                                     (mm-select message-types disclosed-indexes)
                                                     *mm-api-id*))
          (proof-result (octets-to-proof proof))
          (w (mm-octets-to-pubkey pk))
          (generators (mm-create-generators (+ l 1) *mm-api-id*))
          (q1 (nth 0 generators))
          (msg-generators (mm-slice generators 1 l))
          (domain (mm-calculate-domain pk q1 msg-generators header *mm-api-id*))
          (commitment-gens (mm-commitment-generators *mm-api-id*))
          (rec (cd7-recompute (mm-g1-p1) q1 msg-generators
                              (nth 0 commitment-gens) (nth 1 commitment-gens)
                              domain disclosed-scalars disclosed-indexes commitment-indexes
                              proof-result))
          (c-octs (proof-challenge-octets
                   (list (nth 0 proof-result) (nth 1 proof-result) (nth 2 proof-result)
                         (nth 0 rec) (nth 1 rec) domain (nth 2 rec))
                   disclosed-scalars disclosed-indexes commitments commitment-indexes ph)))
     (declare (ignorable l indexes disclosed-indexes commitment-indexes disclosed-scalars
                         proof-result w generators q1 msg-generators domain commitment-gens
                         rec c-octs))
     ,@body)))

;; CD-7 (a). ProofVerify accepts exactly when the remaining checks pass, the pairing predicate
;; holds, and the proof's challenge is the hash of c_octs of the statement and the recomputed
;; (T1, T2, C_tildes).
(defthm cd7-proof-verify-accepts
  (let* ((l (len message-disclosures))
         (indexes (mm-disclosure-indexes message-disclosures l))
         (disclosed-indexes (car indexes))
         (commitment-indexes (cadr indexes))
         (disclosed-scalars (mm-messages-to-scalars disclosed-messages
                                                    (mm-select message-types disclosed-indexes)
                                                    *mm-api-id*))
         (proof-result (octets-to-proof proof))
         (w (mm-octets-to-pubkey pk))
         (generators (mm-create-generators (+ l 1) *mm-api-id*))
         (q1 (nth 0 generators))
         (msg-generators (mm-slice generators 1 l))
         (domain (mm-calculate-domain pk q1 msg-generators header *mm-api-id*))
         (commitment-gens (mm-commitment-generators *mm-api-id*))
         ;; Recompute
         (rec (cd7-recompute (mm-g1-p1) q1 msg-generators
                             (nth 0 commitment-gens) (nth 1 commitment-gens)
                             domain disclosed-scalars disclosed-indexes commitment-indexes
                             proof-result))
         ;; c_octs = serialize(c_arr) || ctx (A.5.7.5, CD-6)
         (c-octs (proof-challenge-octets
                  (list (nth 0 proof-result) (nth 1 proof-result) (nth 2 proof-result)
                        (nth 0 rec) (nth 1 rec) domain (nth 2 rec))
                  disclosed-scalars disclosed-indexes commitments commitment-indexes ph)))
    (declare (ignorable c-octs))
    (iff (equal (cd7-proof-verify pk proof header ph disclosed-messages commitments
                                  message-types message-disclosures)
                :valid)
         (and (cd7-verify-checks pk proof header ph disclosed-messages commitments
                                 message-types message-disclosures)
              (cd7-pairing-ok (nth 0 proof-result) (nth 1 proof-result) w)
              (equal (nth 10 proof-result)
                     (mm-hash-to-scalar c-octs (cd7-proof-dst *mm-api-id*))))))
  :rule-classes nil
  :hints (("Goal" :do-not-induct t
           :use ((:instance cd7-create-generators-valid (l (len message-disclosures)) (api-id *mm-api-id*))
                 (:instance cd7-core-proof-verify-value
                            (l (len message-disclosures))
                            (generators (mm-create-generators (+ 1 (len message-disclosures)) *mm-api-id*))
                            (disclosed-messages (mm-messages-to-scalars disclosed-messages
                                                  (mm-select message-types (car (mm-disclosure-indexes message-disclosures (len message-disclosures))))
                                                  *mm-api-id*))
                            (disclosed-indexes (car (mm-disclosure-indexes message-disclosures (len message-disclosures))))
                            (commitment-indexes (cadr (mm-disclosure-indexes message-disclosures (len message-disclosures)))))
                        (:instance mm-disclosure-indexes-valid (l (len message-disclosures)))
                        (:instance mm-disclosure-indexes-bound (l (len message-disclosures)))
                        (:instance mm-messages-to-scalars-shape
                                   (messages disclosed-messages)
                                   (message-types (mm-select message-types (car (mm-disclosure-indexes message-disclosures (len message-disclosures)))))
                                   (api-id *mm-api-id*)))
           :in-theory (disable mm-disclosure-indexes mm-messages-to-scalars octets-to-proof
                               mm-octets-to-pubkey mm-create-generators mm-commitment-generators
                               (:e mm-commitment-generators) (:e mm-create-generators)
                               mm-calculate-domain cd7-recompute proof-challenge-octets
                               mm-hash-to-scalar valid-proof-tuple mm-valid-generators
                               mm-disclosure-indexes-valid
                               mm-valid-indexes
                               mm-valid-message-vector mm-slice cd5-decode-count
                               cd7-core-proof-verify mm-messages-to-scalars-shape
                               mm-1-octets-to-pubkey-extra-rejections))))

;; CD-7 (a), the encoding. Under the checks (and for an octet-string ph, its type in A.5.5.5),
;; c_octs is an octet string and the inputs of ProofChallengeCalculate have the shape of
;; cd6-challenge-octets-injective (CD-6): the challenge binds the statement and the
;; recomputed values up to collisions of hash_to_scalar.
(defthm cd7-verify-challenge-input
  (let* ((l (len message-disclosures))
         (indexes (mm-disclosure-indexes message-disclosures l))
         (disclosed-indexes (car indexes))
         (commitment-indexes (cadr indexes))
         (disclosed-scalars (mm-messages-to-scalars disclosed-messages
                                                    (mm-select message-types disclosed-indexes)
                                                    *mm-api-id*))
         (proof-result (octets-to-proof proof))
         (w (mm-octets-to-pubkey pk))
         (generators (mm-create-generators (+ l 1) *mm-api-id*))
         (q1 (nth 0 generators))
         (msg-generators (mm-slice generators 1 l))
         (domain (mm-calculate-domain pk q1 msg-generators header *mm-api-id*))
         (commitment-gens (mm-commitment-generators *mm-api-id*))
         ;; Recompute
         (rec (cd7-recompute (mm-g1-p1) q1 msg-generators
                             (nth 0 commitment-gens) (nth 1 commitment-gens)
                             domain disclosed-scalars disclosed-indexes commitment-indexes
                             proof-result))
         ;; c_octs = serialize(c_arr) || ctx (A.5.7.5, CD-6)
         (c-octs (proof-challenge-octets
                  (list (nth 0 proof-result) (nth 1 proof-result) (nth 2 proof-result)
                        (nth 0 rec) (nth 1 rec) domain (nth 2 rec))
                  disclosed-scalars disclosed-indexes commitments commitment-indexes ph)))
    (declare (ignorable w))
    (let ((init-res (list (nth 0 proof-result) (nth 1 proof-result) (nth 2 proof-result)
                          (nth 0 rec) (nth 1 rec) domain (nth 2 rec))))
      (implies (and (cd7-verify-checks pk proof header ph disclosed-messages commitments
                                       message-types message-disclosures)
                    (acl2::unsigned-byte-listp 8 ph))
               (and (challenge-input-shape init-res disclosed-scalars disclosed-indexes
                                           commitments commitment-indexes ph)
                    (not (equal c-octs :abort))
                    (not (equal c-octs :invalid))
                    (acl2::unsigned-byte-listp 8 c-octs)))))
  :rule-classes nil
  :hints (("Goal" :do-not-induct t
           :use ((:instance cd7-create-generators-valid (l (len message-disclosures)) (api-id *mm-api-id*))
                 (:instance mm-disclosure-indexes-valid (l (len message-disclosures)))
                 (:instance mm-disclosure-indexes-bound (l (len message-disclosures)))
                 (:instance cd5-decode-valid (s proof))
                 (:instance mm-messages-to-scalars-shape
                            (messages disclosed-messages)
                            (message-types (mm-select message-types (car (mm-disclosure-indexes message-disclosures (len message-disclosures)))))
                            (api-id *mm-api-id*))
                 (:instance cd7-calculate-domain-profile
                            (q1 (nth 0 (mm-create-generators (+ 1 (len message-disclosures)) *mm-api-id*)))
                            (h-points (mm-slice (mm-create-generators (+ 1 (len message-disclosures)) *mm-api-id*) 1 (len message-disclosures))))
                 (:instance cd7-proof-challenge-octets-ok
                            (l (len message-disclosures))
                            (disclosed-messages (mm-messages-to-scalars disclosed-messages
                                                  (mm-select message-types (car (mm-disclosure-indexes message-disclosures (len message-disclosures))))
                                                  *mm-api-id*))
                            (disclosed-indexes (car (mm-disclosure-indexes message-disclosures (len message-disclosures))))
                            (commitment-indexes (cadr (mm-disclosure-indexes message-disclosures (len message-disclosures))))
                            (a-bar (nth 0 (octets-to-proof proof)))
                            (b-bar (nth 1 (octets-to-proof proof)))
                            (d (nth 2 (octets-to-proof proof)))
                            (t1 (nth 0 (cd7-verifier-values rec)))
                            (t2 (nth 1 (cd7-verifier-values rec)))
                            (c-tildes (nth 2 (cd7-verifier-values rec)))
                            (domain (cd7-verifier-values domain)))
                 (:instance challenge-octets-parts-valid
                            (init-res (cd7-verifier-values (list (nth 0 proof-result) (nth 1 proof-result) (nth 2 proof-result)
                                                                 (nth 0 rec) (nth 1 rec) domain (nth 2 rec))))
                            (disclosed-messages (cd7-verifier-values disclosed-scalars))
                            (disclosed-indexes (cd7-verifier-values disclosed-indexes))
                            (commitment-indexes (cd7-verifier-values commitment-indexes))))
           :in-theory (disable mm-disclosure-indexes mm-messages-to-scalars octets-to-proof
                               mm-octets-to-pubkey mm-create-generators mm-commitment-generators
                               (:e mm-commitment-generators) (:e mm-create-generators)
                               mm-calculate-domain cd7-recompute proof-challenge-octets
                               mm-hash-to-scalar valid-proof-tuple mm-valid-generators
                               mm-disclosure-indexes-valid
                               mm-valid-indexes
                               mm-valid-message-vector mm-slice cd5-decode-count
                               cd7-core-proof-verify mm-messages-to-scalars-shape
                               mm-1-octets-to-pubkey-extra-rejections cd5-decode-valid
                               challenge-octets-parts-valid))))
