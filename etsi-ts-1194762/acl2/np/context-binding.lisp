; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; NP-4: presentation-context binding of the ETSI profile "BBS with
; Committed Disclosures" (TS 119 476-2 Annex A, clause 5 PR-5.2-05): a proof that ProofVerify
; (A.5.5.5) accepts for two presentation headers ph != ph' (everything else equal) gives an
; explicit collision of the challenge hash (A.5.7.5); likewise for two headers and for two
; public keys, which enter through domain (A.6.2.3); and a proof is never accepted for two
; different commitment vectors.
;
; The plain-language statement (NP-4):
;   "(a) If ProofVerify (A.5.5.5) returns VALID for the same (PK, proof, header,
;    disclosed_messages, commitments, message_types, message_disclosures) with two octet
;    strings ph ≠ ph′, then the two challenge inputs c_octs, c_octs′ of A.5.7.5 (CD-6) are
;    distinct octet strings with hash_to_scalar(c_octs, api_id ‖ "COM_DIS_ETSI_PROOF_V1_H2S_") =
;    hash_to_scalar(c_octs′, …): an explicit collision of the challenge hash (the recomputed
;    T1, T2, C̃ do not depend on ph). (b) The same for header ≠ header′ and for PK ≠ PK′ (all
;    else equal), which enter through domain: either the two calculate_domain inputs are
;    distinct and hash_to_scalar collides on them under api_id ‖ "H2S_", or c_octs ≠ c_octs′
;    and the challenge hash collides on them. (c) ProofVerify never returns VALID for one proof
;    with two different commitment vectors (the proof carries them; no hash involved)."
;
; Functions (not part of the specification; they name values of ProofVerify's computation):
;   np4-challenge-octets   c_octs of A.5.7.5 as ProofVerify computes it on its inputs (the
;                          term of cd7-proof-verify-accepts, CD-7);
;   np4-domain-input       the octet string calculate_domain (A.6.2.3) hashes:
;                          PK || serialize((L, Q_1) || H_Points) || api_id || I2OSP(Length(header), 8)
;                          || header.
; Theorems:
;  - np4-ph-binding (a);
;  - np4-header-binding, np4-pk-binding (b);
;  - np4-commitments-binding (c).

(in-package "ETSI-CD")

(include-book "../cd7/verify")

;; c_octs = serialize(c_arr) || ctx (A.5.7.5) on ProofVerify's inputs: the statement
;; (disclosed indexes and scalars, A_bar, B_bar, D, domain, commitment indexes and
;; commitments, ph) and the recomputed (T1, T2, C_tildes) = cd7-recompute(...), exactly the
;; term of cd7-proof-verify-accepts.
(defun np4-challenge-octets (pk proof header ph disclosed-messages commitments message-types
                                message-disclosures)
  (let* ((l (len message-disclosures))
         (indexes (mm-disclosure-indexes message-disclosures l))
         (disclosed-indexes (car indexes))
         (commitment-indexes (cadr indexes))
         (disclosed-scalars (mm-messages-to-scalars disclosed-messages
                                                    (mm-select message-types disclosed-indexes)
                                                    *mm-api-id*))
         (proof-result (octets-to-proof proof))
         (generators (mm-create-generators (+ l 1) *mm-api-id*))
         (q1 (nth 0 generators))
         (msg-generators (mm-slice generators 1 l))
         (domain (mm-calculate-domain pk q1 msg-generators header *mm-api-id*))
         (commitment-gens (mm-commitment-generators *mm-api-id*))
         (rec (cd7-recompute (mm-g1-p1) q1 msg-generators
                             (nth 0 commitment-gens) (nth 1 commitment-gens)
                             domain disclosed-scalars disclosed-indexes commitment-indexes
                             proof-result)))
    (proof-challenge-octets
     (list (nth 0 proof-result) (nth 1 proof-result) (nth 2 proof-result)
           (nth 0 rec) (nth 1 rec) domain (nth 2 rec))
     disclosed-scalars disclosed-indexes commitments commitment-indexes ph)))

;; A.6.2.3 calculate_domain(PK, Q_1, H_Points, header, api_id): the octet string it hashes,
;; dom_input = PK || dom_octs || I2OSP(Length(header), 8) || header with
;; dom_octs = serialize(concat((L, Q_1), H_Points)) || api_id (mm-calculate-domain,
;; mm/core.lisp).
(defun np4-domain-input (pk q1 h-points header api-id)
  (let ((ser (mm-serialize (append (list (cons :uint (len h-points)) (cons :g1 q1))
                                   (mm-g1-fields h-points)))))
    (append pk (append ser api-id) (mm-i2osp (len header) 8) header)))

;; ---------------------------------------------------------------------------------------------
;; Lemmas: ProofVerify's acceptance in the terms of this book

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/len" :dir :system))

;; The parts of c_octs: init_res as ProofVerify recomputes it, the disclosed scalars and the
;; index vectors (the terms of cd7-proof-verify-accepts).
(local
 (defun np4-init-res (pk proof header disclosed-messages message-types message-disclosures)
   (let* ((l (len message-disclosures))
          (indexes (mm-disclosure-indexes message-disclosures l))
          (disclosed-indexes (car indexes))
          (commitment-indexes (cadr indexes))
          (disclosed-scalars (mm-messages-to-scalars disclosed-messages
                                                     (mm-select message-types disclosed-indexes)
                                                     *mm-api-id*))
          (proof-result (octets-to-proof proof))
          (generators (mm-create-generators (+ l 1) *mm-api-id*))
          (q1 (nth 0 generators))
          (msg-generators (mm-slice generators 1 l))
          (domain (mm-calculate-domain pk q1 msg-generators header *mm-api-id*))
          (commitment-gens (mm-commitment-generators *mm-api-id*))
          (rec (cd7-recompute (mm-g1-p1) q1 msg-generators
                              (nth 0 commitment-gens) (nth 1 commitment-gens)
                              domain disclosed-scalars disclosed-indexes commitment-indexes
                              proof-result)))
     (list (nth 0 proof-result) (nth 1 proof-result) (nth 2 proof-result)
           (nth 0 rec) (nth 1 rec) domain (nth 2 rec)))))

(local
 (defun np4-disclosed-scalars (disclosed-messages message-types message-disclosures)
   (mm-messages-to-scalars disclosed-messages
                           (mm-select message-types
                                      (car (mm-disclosure-indexes message-disclosures
                                                                  (len message-disclosures))))
                           *mm-api-id*)))

(local
 (defun np4-disclosed-indexes (message-disclosures)
   (car (mm-disclosure-indexes message-disclosures (len message-disclosures)))))

(local
 (defun np4-commitment-indexes (message-disclosures)
   (cadr (mm-disclosure-indexes message-disclosures (len message-disclosures)))))

(local
 (defthm np4-challenge-octets-split
   (equal (np4-challenge-octets pk proof header ph disclosed-messages commitments
                                message-types message-disclosures)
          (proof-challenge-octets
           (np4-init-res pk proof header disclosed-messages message-types message-disclosures)
           (np4-disclosed-scalars disclosed-messages message-types message-disclosures)
           (np4-disclosed-indexes message-disclosures)
           commitments
           (np4-commitment-indexes message-disclosures)
           ph))
   :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
                                              '(np4-challenge-octets np4-init-res
                                                np4-disclosed-scalars np4-disclosed-indexes
                                                np4-commitment-indexes))))))

(local
 (defthm np4-nth-5-of-init-res
   (equal (nth 5 (np4-init-res pk proof header disclosed-messages message-types
                               message-disclosures))
          (let* ((l (len message-disclosures))
                 (generators (mm-create-generators (+ l 1) *mm-api-id*)))
            (mm-calculate-domain pk (nth 0 generators) (mm-slice generators 1 l) header
                                 *mm-api-id*)))
   :hints (("Goal" :in-theory (e/d (np4-init-res)
                                   (mm-create-generators (:e mm-create-generators)
                                    mm-commitment-generators (:e mm-commitment-generators)
                                    mm-calculate-domain cd7-recompute octets-to-proof
                                    mm-messages-to-scalars mm-disclosure-indexes mm-slice))))))

;; Facts of ProofVerify's checks used below.
(local
 (defthm np4-checks-facts
   (implies (cd7-verify-checks pk proof header ph disclosed-messages commitments
                               message-types message-disclosures)
            (and (<= (len header) *u64-max*)
                 (not (equal (mm-octets-to-pubkey pk) :invalid))
                 (equal (nth 8 (octets-to-proof proof)) commitments)))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (cd7-verify-checks)
                                   (mm-create-generators (:e mm-create-generators)
                                    mm-commitment-generators (:e mm-commitment-generators)
                                    octets-to-proof mm-messages-to-scalars
                                    mm-disclosure-indexes mm-octets-to-pubkey))))))

;; cd7-proof-verify-accepts (CD-7) with np4-challenge-octets.
(local
 (defthm np4-accepts
   (iff (equal (cd7-proof-verify pk proof header ph disclosed-messages commitments
                                 message-types message-disclosures)
               :valid)
        (and (cd7-verify-checks pk proof header ph disclosed-messages commitments
                                message-types message-disclosures)
             (cd7-pairing-ok (nth 0 (octets-to-proof proof)) (nth 1 (octets-to-proof proof))
                             (mm-octets-to-pubkey pk))
             (equal (nth 10 (octets-to-proof proof))
                    (mm-hash-to-scalar (np4-challenge-octets pk proof header ph
                                                             disclosed-messages commitments
                                                             message-types message-disclosures)
                                       (cd7-proof-dst *mm-api-id*)))))
   :rule-classes nil
   :hints (("Goal" :use cd7-proof-verify-accepts
            :in-theory (union-theories (theory 'minimal-theory) '(np4-challenge-octets))))))

;; cd7-verify-challenge-input (CD-7) with the parts above.
(local
 (defthm np4-challenge-input
   (implies (and (cd7-verify-checks pk proof header ph disclosed-messages commitments
                                    message-types message-disclosures)
                 (acl2::unsigned-byte-listp 8 ph))
            (and (challenge-input-shape
                  (np4-init-res pk proof header disclosed-messages message-types
                                message-disclosures)
                  (np4-disclosed-scalars disclosed-messages message-types message-disclosures)
                  (np4-disclosed-indexes message-disclosures)
                  commitments
                  (np4-commitment-indexes message-disclosures)
                  ph)
                 (acl2::unsigned-byte-listp 8 (np4-challenge-octets pk proof header ph
                                                                    disclosed-messages
                                                                    commitments message-types
                                                                    message-disclosures))))
   :rule-classes nil
   :hints (("Goal" :use cd7-verify-challenge-input
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(np4-challenge-octets np4-init-res
                                         np4-disclosed-scalars np4-disclosed-indexes
                                         np4-commitment-indexes))))))

;; Two accepted c_octs with distinct parts are distinct (CD-6, cd6-challenge-octets-injective).
(local
 (defthm np4-distinct-challenge-octets
   (implies (and (challenge-input-shape ir1 ds di cs ci ph1)
                 (challenge-input-shape ir2 ds di cs ci ph2)
                 (acl2::unsigned-byte-listp 8 (proof-challenge-octets ir1 ds di cs ci ph1))
                 (or (not (equal ir1 ir2))
                     (not (equal ph1 ph2))))
            (not (equal (proof-challenge-octets ir1 ds di cs ci ph1)
                        (proof-challenge-octets ir2 ds di cs ci ph2))))
   :rule-classes nil
   :hints (("Goal" :use (:instance cd6-challenge-octets-injective
                                   (init-res1 ir1) (init-res2 ir2)
                                   (disclosed-messages1 ds) (disclosed-messages2 ds)
                                   (disclosed-indexes1 di) (disclosed-indexes2 di)
                                   (commitments1 cs) (commitments2 cs)
                                   (commitment-indexes1 ci) (commitment-indexes2 ci))
            :in-theory (disable proof-challenge-octets challenge-input-shape)))))

;; Two accepted c_octs whose init_res differ in domain are distinct.
(local
 (defthm np4-distinct-by-domain
   (implies (and (challenge-input-shape ir1 ds di cs ci ph)
                 (challenge-input-shape ir2 ds di cs ci ph)
                 (acl2::unsigned-byte-listp 8 (proof-challenge-octets ir1 ds di cs ci ph))
                 (not (equal (nth 5 ir1) (nth 5 ir2))))
            (not (equal (proof-challenge-octets ir1 ds di cs ci ph)
                        (proof-challenge-octets ir2 ds di cs ci ph))))
   :rule-classes nil
   :hints (("Goal" :use (:instance np4-distinct-challenge-octets (ph1 ph) (ph2 ph))
            :in-theory (disable proof-challenge-octets challenge-input-shape)))))

;; ---------------------------------------------------------------------------------------------
;; Lemmas: calculate_domain's input

;; calculate_domain is the hash of np4-domain-input when it does not fail.
(local
 (defthm np4-calculate-domain-is-hash
   (implies (not (mm-failp (mm-calculate-domain pk q1 h-points header api-id)))
            (equal (mm-calculate-domain pk q1 h-points header api-id)
                   (mm-hash-to-scalar (np4-domain-input pk q1 h-points header api-id)
                                      (mm-h2s-dst api-id))))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (mm-calculate-domain) (mm-serialize mm-hash-to-scalar
                                                                       mm-h2s-dst))))))

;; serialize returns an octet string or INVALID (A.6.2.4.2).
(local
 (defthm np4-i2osp-octets
   (acl2::unsigned-byte-listp 8 (mm-i2osp x n))
   :hints (("Goal" :use mm-octetsp-of-i2osp
            :in-theory (e/d (mm-octetsp) (mm-octetsp-of-i2osp))))))

(local
 (defthm np4-serialize-octets
   (implies (not (equal (mm-serialize fields) :invalid))
            (acl2::unsigned-byte-listp 8 (mm-serialize fields)))
   :hints (("Goal" :in-theory (enable mm-serialize mm-serialize-element
                                      curve-g1-encode-octets curve-g2-encode-octets)))))

;; The domain input is an octet string when PK, header and api_id are and calculate_domain
;; does not fail.
(local
 (defthm np4-domain-input-octets
   (implies (and (acl2::unsigned-byte-listp 8 pk)
                 (acl2::unsigned-byte-listp 8 header)
                 (acl2::unsigned-byte-listp 8 api-id)
                 (not (mm-failp (mm-calculate-domain pk q1 h-points header api-id))))
            (acl2::unsigned-byte-listp 8 (np4-domain-input pk q1 h-points header api-id)))
   :rule-classes nil
   :hints (("Goal" :use (:instance np4-serialize-octets
                                   (fields (append (list (cons :uint (len h-points))
                                                         (cons :g1 q1))
                                                   (mm-g1-fields h-points))))
            :in-theory (e/d (mm-calculate-domain np4-domain-input mm-octetsp)
                            (mm-serialize mm-hash-to-scalar mm-h2s-dst np4-serialize-octets))))))

;; Under ProofVerify's checks calculate_domain does not fail.
(local
 (defthm np4-domain-ok
   (implies (cd7-verify-checks pk proof header ph disclosed-messages commitments
                               message-types message-disclosures)
            (let* ((l (len message-disclosures))
                   (generators (mm-create-generators (+ l 1) *mm-api-id*)))
              (not (mm-failp (mm-calculate-domain pk (nth 0 generators)
                                                  (mm-slice generators 1 l)
                                                  header *mm-api-id*)))))
   :rule-classes nil
   :hints (("Goal" :use ((:instance cd7-create-generators-valid
                                    (l (len message-disclosures)) (api-id *mm-api-id*))
                         (:instance cd7-calculate-domain-profile
                                    (q1 (nth 0 (mm-create-generators
                                                (+ 1 (len message-disclosures)) *mm-api-id*)))
                                    (h-points (mm-slice (mm-create-generators
                                                         (+ 1 (len message-disclosures))
                                                         *mm-api-id*)
                                                        1 (len message-disclosures)))))
            :in-theory (e/d (mm-slice)
                            (mm-create-generators (:e mm-create-generators)
                                                  mm-calculate-domain mm-valid-generators
                                                  octets-to-proof mm-disclosure-indexes
                                                  mm-messages-to-scalars
                                                  mm-octets-to-pubkey))))))

;; Appends with prefixes of the same length are equal only for equal prefixes and suffixes.
(local
 (defun np4-cdr-cdr-induct (a b)
   (if (or (endp a) (endp b))
       (list a b)
     (np4-cdr-cdr-induct (cdr a) (cdr b)))))

(local
 (defthm np4-equal-of-appends-same-len
   (implies (and (true-listp a) (true-listp b)
                 (equal (len a) (len b)))
            (equal (equal (append a x) (append b y))
                   (and (equal a b) (equal x y))))
   :hints (("Goal" :induct (np4-cdr-cdr-induct a b)))))

(local
 (defthm np4-equal-of-appends-same-prefix
   (equal (equal (append a x) (append a y))
          (equal x y))))

;; I2OSP(n, 8) is injective on 0..2^64 - 1.
(local
 (defthm np4-i2osp-injective
   (implies (and (natp n1) (natp n2)
                 (< n1 (expt 2 64)) (< n2 (expt 2 64)))
            (equal (equal (mm-i2osp n1 8) (mm-i2osp n2 8))
                   (equal n1 n2)))
   :hints (("Goal" :use ((:instance os2ip-of-i2osp (x n1) (n 8))
                         (:instance os2ip-of-i2osp (x n2) (n 8)))
            :in-theory (e/d (mm-i2osp i2osp) (os2ip-of-i2osp))))))

;; The domain input is injective in header (lengths below 2^64) ...
(local
 (defthm np4-domain-input-header
   (implies (and (<= (len header) *u64-max*)
                 (<= (len header2) *u64-max*)
                 (not (equal header header2)))
            (not (equal (np4-domain-input pk q1 h-points header api-id)
                        (np4-domain-input pk q1 h-points header2 api-id))))
   :hints (("Goal" :in-theory (e/d (np4-domain-input) (mm-serialize mm-i2osp))
            :use ((:instance np4-equal-of-appends-same-len
                             (a (mm-i2osp (len header) 8)) (b (mm-i2osp (len header2) 8))
                             (x header) (y header2)))))))

;; ... and in PK, among the strings octets_to_pubkey accepts (96 octets).
(local
 (defthm np4-pubkey-octets
   (implies (not (equal (mm-octets-to-pubkey pk) :invalid))
            (and (acl2::unsigned-byte-listp 8 pk)
                 (true-listp pk)
                 (equal (len pk) 96)))
   :rule-classes nil
   :hints (("Goal" :use (:instance mm-octetsp-of-point-to-octets-e2
                                   (p (mm-octets-to-point-e2 pk)))
            :in-theory (e/d (mm-octets-to-pubkey mm-octetsp)
                            (mm-octetsp-of-point-to-octets-e2))))))

(local
 (defthm np4-domain-input-pk
   (implies (and (true-listp pk) (true-listp pk2)
                 (equal (len pk) (len pk2))
                 (not (equal pk pk2)))
            (not (equal (np4-domain-input pk q1 h-points header api-id)
                        (np4-domain-input pk2 q1 h-points header api-id))))
   :hints (("Goal" :in-theory (e/d (np4-domain-input) (mm-serialize mm-i2osp))))))

;; (a) ph.
(defthm np4-ph-binding
  (let ((c-octs (np4-challenge-octets pk proof header ph disclosed-messages commitments
                                      message-types message-disclosures))
        (c-octs2 (np4-challenge-octets pk proof header ph2 disclosed-messages commitments
                                       message-types message-disclosures)))
    (implies (and (equal (cd7-proof-verify pk proof header ph disclosed-messages commitments
                                           message-types message-disclosures)
                         :valid)
                  (equal (cd7-proof-verify pk proof header ph2 disclosed-messages commitments
                                           message-types message-disclosures)
                         :valid)
                  (acl2::unsigned-byte-listp 8 ph)
                  (acl2::unsigned-byte-listp 8 ph2)
                  (not (equal ph ph2)))
             (and (acl2::unsigned-byte-listp 8 c-octs)
                  (acl2::unsigned-byte-listp 8 c-octs2)
                  (not (equal c-octs c-octs2))
                  (equal (mm-hash-to-scalar c-octs (cd7-proof-dst *mm-api-id*))
                         (mm-hash-to-scalar c-octs2 (cd7-proof-dst *mm-api-id*))))))
  :rule-classes nil
  :hints (("Goal" :use (np4-accepts
                        (:instance np4-accepts (ph ph2))
                        np4-challenge-input
                        (:instance np4-challenge-input (ph ph2))
                        (:instance np4-distinct-challenge-octets
                                   (ir1 (np4-init-res pk proof header disclosed-messages message-types message-disclosures)) (ir2 (np4-init-res pk proof header disclosed-messages message-types message-disclosures))
                                   (ds (np4-disclosed-scalars disclosed-messages message-types message-disclosures)) (di (np4-disclosed-indexes message-disclosures)) (cs commitments) (ci (np4-commitment-indexes message-disclosures))
                                   (ph1 ph) (ph2 ph2)))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(np4-challenge-octets-split np4-nth-5-of-init-res
                                        (:e acl2::unsigned-byte-listp))))))

;; (b) header.
(defthm np4-header-binding
  (let* ((l (len message-disclosures))
         (generators (mm-create-generators (+ l 1) *mm-api-id*))
         (q1 (nth 0 generators))
         (msg-generators (mm-slice generators 1 l))
         (din (np4-domain-input pk q1 msg-generators header *mm-api-id*))
         (din2 (np4-domain-input pk q1 msg-generators header2 *mm-api-id*))
         (c-octs (np4-challenge-octets pk proof header ph disclosed-messages commitments
                                       message-types message-disclosures))
         (c-octs2 (np4-challenge-octets pk proof header2 ph disclosed-messages commitments
                                        message-types message-disclosures)))
    (implies (and (equal (cd7-proof-verify pk proof header ph disclosed-messages commitments
                                           message-types message-disclosures)
                         :valid)
                  (equal (cd7-proof-verify pk proof header2 ph disclosed-messages commitments
                                           message-types message-disclosures)
                         :valid)
                  (acl2::unsigned-byte-listp 8 ph)
                  (acl2::unsigned-byte-listp 8 header)
                  (acl2::unsigned-byte-listp 8 header2)
                  (not (equal header header2)))
             (or
              ;; a collision of the domain hash on distinct octet strings
              (and (acl2::unsigned-byte-listp 8 din)
                   (acl2::unsigned-byte-listp 8 din2)
                   (not (equal din din2))
                   (equal (mm-hash-to-scalar din (mm-h2s-dst *mm-api-id*))
                          (mm-hash-to-scalar din2 (mm-h2s-dst *mm-api-id*))))
              ;; a collision of the challenge hash on distinct octet strings
              (and (acl2::unsigned-byte-listp 8 c-octs)
                   (acl2::unsigned-byte-listp 8 c-octs2)
                   (not (equal c-octs c-octs2))
                   (equal (mm-hash-to-scalar c-octs (cd7-proof-dst *mm-api-id*))
                          (mm-hash-to-scalar c-octs2 (cd7-proof-dst *mm-api-id*)))))))
  :rule-classes nil
  :hints (("Goal" :use (np4-accepts
                        (:instance np4-accepts (header header2))
                        np4-challenge-input
                        (:instance np4-challenge-input (header header2))
                        np4-domain-ok
                        (:instance np4-domain-ok (header header2))
                        np4-checks-facts
                        (:instance np4-checks-facts (header header2))
                        (:instance np4-calculate-domain-is-hash
                                   (q1 (nth 0 (mm-create-generators (+ (len message-disclosures) 1) *mm-api-id*))) (h-points (mm-slice (mm-create-generators (+ (len message-disclosures) 1) *mm-api-id*) 1 (len message-disclosures))) (api-id *mm-api-id*))
                        (:instance np4-calculate-domain-is-hash
                                   (pk pk) (header header2)
                                   (q1 (nth 0 (mm-create-generators (+ (len message-disclosures) 1) *mm-api-id*))) (h-points (mm-slice (mm-create-generators (+ (len message-disclosures) 1) *mm-api-id*) 1 (len message-disclosures))) (api-id *mm-api-id*))
                        (:instance np4-domain-input-header (q1 (nth 0 (mm-create-generators (+ (len message-disclosures) 1) *mm-api-id*))) (h-points (mm-slice (mm-create-generators (+ (len message-disclosures) 1) *mm-api-id*) 1 (len message-disclosures))) (api-id *mm-api-id*))
                        np4-pubkey-octets
                        (:instance np4-domain-input-octets
                                   (q1 (nth 0 (mm-create-generators (+ (len message-disclosures) 1) *mm-api-id*))) (h-points (mm-slice (mm-create-generators (+ (len message-disclosures) 1) *mm-api-id*) 1 (len message-disclosures))) (api-id *mm-api-id*))
                        (:instance np4-domain-input-octets
                                   (header header2) (q1 (nth 0 (mm-create-generators (+ (len message-disclosures) 1) *mm-api-id*))) (h-points (mm-slice (mm-create-generators (+ (len message-disclosures) 1) *mm-api-id*) 1 (len message-disclosures))) (api-id *mm-api-id*))
                        (:instance np4-distinct-by-domain
                                   (ir1 (np4-init-res pk proof header disclosed-messages message-types message-disclosures)) (ir2 (np4-init-res pk proof header2 disclosed-messages message-types message-disclosures))
                                   (ds (np4-disclosed-scalars disclosed-messages message-types message-disclosures)) (di (np4-disclosed-indexes message-disclosures)) (cs commitments) (ci (np4-commitment-indexes message-disclosures))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(np4-challenge-octets-split np4-nth-5-of-init-res
                                        (:e acl2::unsigned-byte-listp))))))

;; (b) PK.
(defthm np4-pk-binding
  (let* ((l (len message-disclosures))
         (generators (mm-create-generators (+ l 1) *mm-api-id*))
         (q1 (nth 0 generators))
         (msg-generators (mm-slice generators 1 l))
         (din (np4-domain-input pk q1 msg-generators header *mm-api-id*))
         (din2 (np4-domain-input pk2 q1 msg-generators header *mm-api-id*))
         (c-octs (np4-challenge-octets pk proof header ph disclosed-messages commitments
                                       message-types message-disclosures))
         (c-octs2 (np4-challenge-octets pk2 proof header ph disclosed-messages commitments
                                        message-types message-disclosures)))
    (implies (and (equal (cd7-proof-verify pk proof header ph disclosed-messages commitments
                                           message-types message-disclosures)
                         :valid)
                  (equal (cd7-proof-verify pk2 proof header ph disclosed-messages commitments
                                           message-types message-disclosures)
                         :valid)
                  (acl2::unsigned-byte-listp 8 ph)
                  (acl2::unsigned-byte-listp 8 header)
                  (not (equal pk pk2)))
             (or
              ;; a collision of the domain hash on distinct octet strings
              (and (acl2::unsigned-byte-listp 8 din)
                   (acl2::unsigned-byte-listp 8 din2)
                   (not (equal din din2))
                   (equal (mm-hash-to-scalar din (mm-h2s-dst *mm-api-id*))
                          (mm-hash-to-scalar din2 (mm-h2s-dst *mm-api-id*))))
              ;; a collision of the challenge hash on distinct octet strings
              (and (acl2::unsigned-byte-listp 8 c-octs)
                   (acl2::unsigned-byte-listp 8 c-octs2)
                   (not (equal c-octs c-octs2))
                   (equal (mm-hash-to-scalar c-octs (cd7-proof-dst *mm-api-id*))
                          (mm-hash-to-scalar c-octs2 (cd7-proof-dst *mm-api-id*)))))))
  :rule-classes nil
  :hints (("Goal" :use (np4-accepts
                        (:instance np4-accepts (pk pk2))
                        np4-challenge-input
                        (:instance np4-challenge-input (pk pk2))
                        np4-domain-ok
                        (:instance np4-domain-ok (pk pk2))
                        np4-checks-facts
                        (:instance np4-checks-facts (pk pk2))
                        (:instance np4-calculate-domain-is-hash
                                   (q1 (nth 0 (mm-create-generators (+ (len message-disclosures) 1) *mm-api-id*))) (h-points (mm-slice (mm-create-generators (+ (len message-disclosures) 1) *mm-api-id*) 1 (len message-disclosures))) (api-id *mm-api-id*))
                        (:instance np4-calculate-domain-is-hash
                                   (pk pk2) (header header)
                                   (q1 (nth 0 (mm-create-generators (+ (len message-disclosures) 1) *mm-api-id*))) (h-points (mm-slice (mm-create-generators (+ (len message-disclosures) 1) *mm-api-id*) 1 (len message-disclosures))) (api-id *mm-api-id*))
                        (:instance np4-domain-input-pk (q1 (nth 0 (mm-create-generators (+ (len message-disclosures) 1) *mm-api-id*))) (h-points (mm-slice (mm-create-generators (+ (len message-disclosures) 1) *mm-api-id*) 1 (len message-disclosures))) (api-id *mm-api-id*))
                        np4-pubkey-octets
                        (:instance np4-pubkey-octets (pk pk2))
                        (:instance np4-domain-input-octets
                                   (q1 (nth 0 (mm-create-generators (+ (len message-disclosures) 1) *mm-api-id*))) (h-points (mm-slice (mm-create-generators (+ (len message-disclosures) 1) *mm-api-id*) 1 (len message-disclosures))) (api-id *mm-api-id*))
                        (:instance np4-domain-input-octets
                                   (pk pk2) (q1 (nth 0 (mm-create-generators (+ (len message-disclosures) 1) *mm-api-id*))) (h-points (mm-slice (mm-create-generators (+ (len message-disclosures) 1) *mm-api-id*) 1 (len message-disclosures))) (api-id *mm-api-id*))
                        (:instance np4-distinct-by-domain
                                   (ir1 (np4-init-res pk proof header disclosed-messages message-types message-disclosures)) (ir2 (np4-init-res pk2 proof header disclosed-messages message-types message-disclosures))
                                   (ds (np4-disclosed-scalars disclosed-messages message-types message-disclosures)) (di (np4-disclosed-indexes message-disclosures)) (cs commitments) (ci (np4-commitment-indexes message-disclosures))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(np4-challenge-octets-split np4-nth-5-of-init-res
                                        (:e acl2::unsigned-byte-listp))))))

;; (c) commitments: the proof carries them.
(defthm np4-commitments-binding
  (implies (and (equal (cd7-proof-verify pk proof header ph disclosed-messages commitments
                                         message-types message-disclosures)
                       :valid)
                (equal (cd7-proof-verify pk proof header ph disclosed-messages commitments2
                                         message-types message-disclosures)
                       :valid))
           (equal commitments commitments2))
  :rule-classes nil
  :hints (("Goal" :use (np4-accepts
                        (:instance np4-accepts (commitments commitments2))
                        np4-checks-facts
                        (:instance np4-checks-facts (commitments commitments2)))
           :in-theory (theory 'minimal-theory))))
