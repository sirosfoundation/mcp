; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; NP-9: malicious-issuer provenance for the ETSI profile "BBS with Committed Disclosures"
; (TS 119 476-2 Annex A). CoreProofGen's checks (A.5.6.4) establish the hypotheses of the
; privacy argument (A != 0, B != 0, (x + e) A = B; NP-2) for every proof it outputs, whoever
; generated the public key.
;
; The plain-language statement (NP-9):
;   "If CoreProofGen (A.5.6.4) returns neither INVALID nor ABORT on (PK, signature, generators,
;    header, ph, messages, disclosed_indexes, commitment_indexes, precomputed_rands, api_id) and
;    randomness rng, then, with W = octets_to_pubkey(PK), (A, e) = octets_to_signature(signature)
;    and B = P1 + Q_1·domain + dot(msg_generators, messages) (CoreVerify's B, A.5.6.3;
;    domain = calculate_domain(PK, Q_1, msg_generators, header, api_id)): W is a point of G2
;    other than Identity_G2; A is a point of G1 other than Identity_G1; e is in [1, r−1];
;    B ≠ Identity_G1 (otherwise ProofInit's D = B·r2 is the identity and ProofInit returns
;    INVALID); x = dlog2(W) satisfies W = BP2·x (G2 cyclic, G-1's extension); and for every
;    integer x with W = BP2·x, (x + e)·A = B (from CoreVerify's pairing check, by bilinearity and
;    nondegeneracy at BP2); and Y_1 of commitment_generators(api_id) is a point other than
;    Identity_G1 (compute_commitments succeeded; the commitments hide only if Y_1 ≠ 0). No hypothesis on
;    the issuer: PK need not come from KeyGen."
;
; Theorems:
;  - np9-core-equation-extract (curve facts): CoreVerify's pairing equation for (A, e), B and
;    W = BP2 * x gives A * (x + e) = B (the converse of core-equation-of-extracted,
;    curve/pairing.lisp);
;  - np9-octets-to-pubkey-facts, np9-octets-to-signature-facts, np9-core-verify-valid,
;    np9-proof-init-body-b, np9-proof-init-b, np9-compute-commitments-gens,
;    np9-commitment-generators-y1, np9-core-proof-gen-steps: what CoreProofGen's checks give;
;  - np9-provenance: the statement.

(in-package "ETSI-CD")

(include-book "../cd7/proof-gen")
(include-book "../curve/pairing")

;; ---------------------------------------------------------------------------------------------
;; Curve facts: CoreVerify's equation with W = BP2 * x gives A * (x + e) = B

;; h(A, BP2 * x) h(A e - B, BP2) = h(A x + (A e - B), BP2)
(local
 (defthm np9-core-equation-as-one-pairing
   (implies (and (mm-g1p a) (mm-g1p b) (integerp x) (integerp e))
            (equal (mm-gt-mul (mm-pairing a (mm-g2-mul (mm-g2-bp2) x))
                              (mm-pairing (mm-g1-sub (mm-g1-mul a e) b) (mm-g2-bp2)))
                   (mm-pairing (mm-g1-add (mm-g1-mul a x) (mm-g1-sub (mm-g1-mul a e) b))
                               (mm-g2-bp2))))
   :hints (("Goal" :in-theory (union-theories
                               (theory 'minimal-theory)
                               '(pairing-mul-right-to-left pairing-add-left-collect
                                 curve-g1p-of-add curve-g1p-of-neg curve-g1p-of-mul
                                 curve-g2p-of-bp2 curve-gtp-of-pairing
                                 curve-g1p-booleanp curve-g2p-booleanp curve-gtp-booleanp))))))

;; A (x + e) - B = A x + (A e - B) (the normalizer)
(local
 (defthm np9-difference-form
   (implies (and (mm-g1p a) (mm-g1p b) (integerp x) (integerp e))
            (equal (mm-g1-add (mm-g1-mul a (+ x e)) (mm-g1-neg b))
                   (mm-g1-add (mm-g1-mul a x) (mm-g1-sub (mm-g1-mul a e) b))))))

(local (in-theory (disable np9-core-equation-as-one-pairing np9-difference-form)))

;; CoreVerify's pairing equation (A.5.6.3, as mm/core.lisp writes it) for (A, e), B and a
;; public-key point W = BP2 * x gives A * (x + e) = B (bilinearity, nondegeneracy at BP2). The
;; converse of core-equation-of-extracted (curve/pairing.lisp).
(defthm np9-core-equation-extract
  (implies (and (mm-g1p a) (mm-g1p b) (integerp x) (integerp e)
                (equal w (mm-g2-mul (mm-g2-bp2) x))
                (equal (mm-gt-mul (mm-pairing a w)
                                  (mm-pairing (mm-g1-sub (mm-g1-mul a e) b) (mm-g2-bp2)))
                       (mm-gt-identity)))
           (equal (mm-g1-mul a (+ x e)) b))
  :rule-classes nil
  :hints (("Goal" :use (np9-core-equation-as-one-pairing
                        np9-difference-form
                        (:instance curve-pairing-nondegenerate
                                   (p (mm-g1-add (mm-g1-mul a x)
                                                 (mm-g1-sub (mm-g1-mul a e) b))))
                        (:instance g1-equal-iff-difference
                                   (x (mm-g1-mul a (+ x e))) (y b)))
           :in-theory (union-theories
                       (theory 'minimal-theory)
                       '(curve-g1p-of-add curve-g1p-of-neg curve-g1p-of-mul
                         curve-g1p-booleanp)))))

;; ---------------------------------------------------------------------------------------------
;; The decoders (A.6.2.4.4, A.6.2.4.7)

;; octets_to_pubkey: a point of G2 other than Identity_G2, or INVALID.
(defthm np9-octets-to-pubkey-facts
  (implies (not (equal (mm-octets-to-pubkey pk) :invalid))
           (and (mm-g2p (mm-octets-to-pubkey pk))
                (not (equal (mm-octets-to-pubkey pk) (mm-g2-identity)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable mm-octets-to-pubkey curve-g2-subgroup-check))))

;; octets_to_signature: (A, e) with A a point of G1 other than Identity_G1 and e in [1, r-1],
;; or INVALID.
(defthm np9-octets-to-signature-facts
  (let ((sig (mm-octets-to-signature signature)))
    (implies (not (equal sig :invalid))
             (and (mm-g1p (nth 0 sig))
                  (not (equal (nth 0 sig) (mm-g1-identity)))
                  (integerp (nth 1 sig))
                  (< 0 (nth 1 sig))
                  (< (nth 1 sig) *mm-r*))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable mm-octets-to-signature mm-decode-g1
                                     curve-g1-subgroup-check))))

;; ---------------------------------------------------------------------------------------------
;; CoreVerify (A.5.6.3) and ProofInit (A.5.7.2)

;; CoreVerify returns VALID: both decoders succeeded and the pairing equation holds.
(defthm np9-core-verify-valid
  (let* ((sig (mm-octets-to-signature signature))
         (a (nth 0 sig))
         (e (nth 1 sig))
         (w (mm-octets-to-pubkey pk))
         (l (len messages))
         (q1 (nth 0 generators))
         (msg-generators (mm-slice generators 1 l))
         (domain (mm-calculate-domain pk q1 msg-generators header api-id))
         (b (mm-g1-add (mm-g1-add (mm-g1-p1) (mm-g1-mul q1 domain))
                       (mm-dot msg-generators messages))))
    (implies (equal (mm-core-verify pk signature generators header messages api-id) :valid)
             (and (not (equal sig :invalid))
                  (not (equal w :invalid))
                  (equal (mm-gt-mul (mm-pairing a w)
                                    (mm-pairing (mm-g1-sub (mm-g1-mul a e) b) (mm-g2-bp2)))
                         (mm-gt-identity)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable mm-octets-to-signature mm-octets-to-pubkey
                                      mm-calculate-domain mm-valid-generators
                                      mm-valid-message-vector mm-dot mm-slice
                                      g1-mm-dot-is-dot))))

;; ProofInit's body: B = Identity_G1 makes D = B * r2 the identity, so the body returns INVALID.
(defthm np9-proof-init-body-b
  (implies (not (mm-failp (cd7-proof-init-body p1 q1 msg-generators domain messages
                                               undisclosed-indexes commitment-indexes a e
                                               random-scalars s-tildes commitment-gens)))
           (not (equal (mm-g1-add (mm-g1-add p1 (mm-g1-mul q1 domain))
                                  (cd7-recompute-dot msg-generators messages))
                       (mm-g1-identity))))
  :rule-classes nil
  :hints (("Goal" :in-theory (e/d (g1-smul-of-m-id)
                                  (cd7-proof-init-c-tildes cd7-recompute-dot mm-slice
                                                           mm-select)))))

;; ProofInit (A.5.7.2) did not fail: its B (CoreVerify's) is not the identity.
(defthm np9-proof-init-b
  (let* ((l (len messages))
         (q1 (nth 0 generators))
         (msg-generators (mm-slice generators 1 l))
         (domain (mm-calculate-domain pk q1 msg-generators header api-id)))
    (implies (not (mm-failp (cd7-proof-init pk signature-result generators random-scalars header
                                            messages undisclosed-indexes commitment-indexes
                                            s-tildes api-id)))
             (not (equal (mm-g1-add (mm-g1-add (mm-g1-p1) (mm-g1-mul q1 domain))
                                    (cd7-recompute-dot msg-generators messages))
                         (mm-g1-identity)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance np9-proof-init-body-b
                                   (p1 (mm-g1-p1))
                                   (q1 (nth 0 generators))
                                   (msg-generators (mm-slice generators 1 (len messages)))
                                   (domain (mm-calculate-domain pk (nth 0 generators)
                                                                (mm-slice generators 1
                                                                          (len messages))
                                                                header api-id))
                                   (a (nth 0 signature-result))
                                   (e (nth 1 signature-result))
                                   (commitment-gens (mm-commitment-generators api-id))))
           :in-theory (disable cd7-proof-init-body mm-calculate-domain mm-valid-generators
                               mm-valid-message-vector mm-valid-indexes mm-valid-scalars
                               mm-commitment-generators cd7-recompute-dot mm-slice))))

;; ---------------------------------------------------------------------------------------------
;; commitment_generators (A.6.1.1)

(local
 (defthm np9-nonidentity-nth
   (implies (and (mm-nonidentity x) (natp i) (< i (len x)))
            (not (equal (nth i x) (mm-g1-identity))))
   :hints (("Goal" :in-theory (enable nth)))))

;; compute_commitments succeeded, so commitment_generators did.
(defthm np9-compute-commitments-gens
  (implies (not (mm-failp (mm-compute-commitments committed-scalars commitment-rands api-id)))
           (not (mm-failp (mm-commitment-generators api-id))))
  :rule-classes nil
  :hints (("Goal" :in-theory (e/d (mm-compute-commitments)
                                  (mm-commitment-generators mm-compute-commitments-loop)))))

;; commitment_generators succeeded: Y_1 is a point of G1 other than Identity_G1
;; (create_generators' checks, A.6.1.1).
(defthm np9-commitment-generators-y1
  (implies (not (mm-failp (mm-commitment-generators api-id)))
           (and (mm-g1p (nth 1 (mm-commitment-generators api-id)))
                (not (equal (nth 1 (mm-commitment-generators api-id)) (mm-g1-identity)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance cd7-create-generators-valid
                                   (l 1) (api-id (append (mm-ascii "COM_DIS_") api-id)))
                        (:instance mm-g1p-of-nth-when-mm-in-g1
                                   (k 1) (h (mm-create-generators
                                             2 (append (mm-ascii "COM_DIS_") api-id))))
                        (:instance np9-nonidentity-nth
                                   (i 1) (x (mm-create-generators
                                            2 (append (mm-ascii "COM_DIS_") api-id)))))
           :in-theory (e/d (mm-commitment-generators mm-valid-generators)
                           (mm-create-generators mm-g1p-of-nth-when-mm-in-g1
                                                 np9-nonidentity-nth)))))

;; CoreProofGen (A.5.6.4) returned a proof: CoreVerify returned VALID, compute_commitments and
;; ProofInit did not fail.
(defthm np9-core-proof-gen-steps
  (let ((res (cd7-core-proof-gen pk signature generators header ph messages disclosed-indexes
                                 commitment-indexes precomputed-rands api-id rng)))
    (implies
     (not (mm-failp res))
     (let* ((l (len messages))
            (signature-result (mm-octets-to-signature signature))
            (undisclosed-indexes (mm-complement disclosed-indexes l))
            (u (len undisclosed-indexes))
            (n (len commitment-indexes))
            (random-scalars (mm-calculate-random-scalars (+ 5 u) (nth 1 rng)))
            (s-tildes (mm-calculate-random-scalars n (nth 2 rng))))
       (and (equal (mm-core-verify pk signature generators header messages api-id) :valid)
            (not (mm-failp (mm-compute-commitments
                            (mm-select messages commitment-indexes)
                            (if (eq precomputed-rands :none)
                                (mm-calculate-random-scalars n (nth 0 rng))
                              precomputed-rands)
                            api-id)))
            (not (mm-failp (cd7-proof-init pk signature-result generators random-scalars
                                           header messages undisclosed-indexes
                                           commitment-indexes s-tildes api-id)))))))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable mm-core-verify mm-compute-commitments
                                      mm-octets-to-signature cd7-proof-init
                                      cd7-proof-challenge-calculate cd7-proof-finalize
                                      mm-calculate-random-scalars mm-complement mm-select
                                      octets-to-proof mm-valid-generators mm-valid-indexes
                                      mm-valid-message-vector))))

;; NP-9.
(defthm np9-provenance
  (let* ((res (cd7-core-proof-gen pk signature generators header ph messages disclosed-indexes
                                  commitment-indexes precomputed-rands api-id rng))
         (sig (mm-octets-to-signature signature))
         (a (nth 0 sig))
         (e (nth 1 sig))
         (w (mm-octets-to-pubkey pk))
         (l (len messages))
         (q1 (nth 0 generators))
         (msg-generators (mm-slice generators 1 l))
         (domain (mm-calculate-domain pk q1 msg-generators header api-id))
         ;; CoreVerify's B (A.5.6.3), the B ProofInit computes (A.5.7.2)
         (b (mm-g1-add (mm-g1-add (mm-g1-p1) (mm-g1-mul q1 domain))
                       (mm-dot msg-generators messages))))
    (implies (not (mm-failp res))
             (and
              ;; W = octets_to_pubkey(PK): a point of G2, not the identity
              (mm-g2p w)
              (not (equal w (mm-g2-identity)))
              ;; (A, e) = octets_to_signature(signature)
              (mm-g1p a)
              (not (equal a (mm-g1-identity)))
              (integerp e) (< 0 e) (< e *mm-r*)
              ;; B is not the identity
              (not (equal b (mm-g1-identity)))
              ;; Y_1 of commitment_generators(api_id) is a point other than the identity
              ;; (the commitments hide only if Y_1 != 0)
              (mm-g1p (nth 1 (mm-commitment-generators api-id)))
              (not (equal (nth 1 (mm-commitment-generators api-id)) (mm-g1-identity)))
              ;; x = dlog2(W) is a discrete logarithm of W (G2 cyclic) ...
              (equal (mm-g2-mul (mm-g2-bp2) (dlog2 w)) w)
              (equal (mm-g1-mul a (+ (dlog2 w) e)) b)
              ;; ... and every discrete logarithm x of W gives (x + e) A = B
              (implies (and (integerp x)
                            (equal w (mm-g2-mul (mm-g2-bp2) x)))
                       (equal (mm-g1-mul a (+ x e)) b)))))
  :rule-classes nil
  :hints (("Goal" :use (np9-core-proof-gen-steps
                        (:instance np9-core-verify-valid)
                        (:instance np9-octets-to-pubkey-facts)
                        (:instance np9-octets-to-signature-facts)
                        (:instance np9-proof-init-b
                                   (signature-result (mm-octets-to-signature signature))
                                   (random-scalars
                                    (mm-calculate-random-scalars
                                     (+ 5 (len (mm-complement disclosed-indexes (len messages))))
                                     (nth 1 rng)))
                                   (undisclosed-indexes
                                    (mm-complement disclosed-indexes (len messages)))
                                   (s-tildes (mm-calculate-random-scalars
                                              (len commitment-indexes) (nth 2 rng))))
                        (:instance curve-g2-cyclic (w (mm-octets-to-pubkey pk)))
                        (:instance np9-compute-commitments-gens
                                   (committed-scalars (mm-select messages commitment-indexes))
                                   (commitment-rands
                                    (if (eq precomputed-rands :none)
                                        (mm-calculate-random-scalars (len commitment-indexes)
                                                                     (nth 0 rng))
                                      precomputed-rands)))
                        np9-commitment-generators-y1
                        (:instance np9-core-equation-extract
                                   (a (nth 0 (mm-octets-to-signature signature)))
                                   (e (nth 1 (mm-octets-to-signature signature)))
                                   (w (mm-octets-to-pubkey pk))
                                   (b (mm-g1-add (mm-g1-add (mm-g1-p1)
                                                            (mm-g1-mul (nth 0 generators)
                                                                       (mm-calculate-domain
                                                                        pk (nth 0 generators)
                                                                        (mm-slice generators 1 (len messages))
                                                                        header api-id)))
                                                 (mm-dot (mm-slice generators 1 (len messages))
                                                         messages)))
                                   (x (dlog2 (mm-octets-to-pubkey pk))))
                        (:instance np9-core-equation-extract
                                   (a (nth 0 (mm-octets-to-signature signature)))
                                   (e (nth 1 (mm-octets-to-signature signature)))
                                   (w (mm-octets-to-pubkey pk))
                                   (b (mm-g1-add (mm-g1-add (mm-g1-p1)
                                                            (mm-g1-mul (nth 0 generators)
                                                                       (mm-calculate-domain
                                                                        pk (nth 0 generators)
                                                                        (mm-slice generators 1 (len messages))
                                                                        header api-id)))
                                                 (mm-dot (mm-slice generators 1 (len messages))
                                                         messages)))))
           :in-theory (union-theories
                       (theory 'minimal-theory)
                       '(g1-mm-dot-is-dot curve-g1p-of-add curve-g1p-of-mul
                         curve-g1p-booleanp curve-g2p-booleanp curve-dlog2-range)))))
