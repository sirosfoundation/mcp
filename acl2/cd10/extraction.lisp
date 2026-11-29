; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; CD-10: extraction from the pseudocode of the ETSI profile "BBS with
; Committed Disclosures" (TS 119 476-2 Annex A): special soundness of ProofVerify (A.5.5.5,
; A.5.6.5, A.5.7.4), stated about the procedures of the ACL2 model and the curve model
; (curve/model.lisp, G-1).
;
; The plain-language statement (CD-10):
;   "Extraction from the pseudocode. Two proofs π, π′ that ProofVerify accepts for the same
;    inputs (PK, header, ph, disclosed messages, commitments, types, disclosure pattern), with
;    the same A_bar, B_bar, D, the same values ProofVerifyInit recomputes (T1, T2, C̃) and
;    different challenges c ≠ c′: with W = octets_to_pubkey(PK) = x·BP2 and the explicit values
;    e = (ê − ê′)/(c − c′), r1 = (r̂1′ − r̂1)/(c − c′), r3 = (r̂3′ − r̂3)/(c − c′),
;    m_k = (m̂_k − m̂′_k)/(c − c′), s_b = (ŝ_b − ŝ′_b)/(c − c′), and mf the full scalar vector
;    (disclosed scalars at disclosed indexes, m_k at the k-th undisclosed index): every
;    commitment is Y_0·mf[commitment_indexes[b]] + Y_1·s_b, and one of (i) A* = A_bar·(r3/r1)
;    is not the identity and satisfies CoreVerify's pairing equation with e on mf;
;    (ii) e ≡ −x; (iii) P1 + Q_1·domain + Σ H_i·mf_i is the identity. Special soundness,
;    about the procedures."
;
; "ProofVerify accepts" is read without its challenge equation. ProofVerify's challenge is a
; function of its inputs and of init_res (A.5.7.5: c = hash_to_scalar(c_octs) with c_octs a
; function of init_res, the disclosed scalars and indexes, the commitments and their indexes,
; and ph), so two proofs that ProofVerify returns VALID for, with the same inputs and the same
; init_res, have the same challenge (cd10-valid-same-init-res-same-challenge below): with the
; equation, the hypotheses of the statement contradict c ≠ c′ and the theorem would hold
; vacuously. The two transcripts of special soundness are accepting for two answers of the
; challenge oracle (the forking lemma), which a model with one fixed hash function cannot
; express; so the hypotheses here are ProofVerify's acceptance without the challenge equation:
; every other check of ProofVerify (cd7-verify-checks) and the pairing check of A.5.6.5
; (cd10-checks-and-pairing, extract.lisp; cd7-proof-verify-accepts: VALID iff these and the
; challenge equation). That is a stronger theorem than the statement read with the challenge
; equation (fewer hypotheses): its hypotheses imply these (VALID implies cd10-checks-and-pairing, and equal A_bar, B_bar, D, T1,
; T2, C_tildes are an equal init_res, domain being a function of the inputs). Its hypotheses are
; satisfiable (an honest Prover answering two challenges with the same random_scalars and
; s_tildes; curve/algebra.lisp, g1-recompute-of-proof-init).
;
; Theorems:
;  - cd10-proof-verify-is-checks-and-pairing: ProofVerify returns VALID iff
;    cd10-checks-and-pairing holds and the parse's challenge is the hash of c_octs
;    (cd7-proof-verify-accepts in the terms of this book);
;  - cd10-valid-same-init-res-same-challenge: two proofs that ProofVerify returns VALID for, on
;    the same inputs, with the same init_res, have the same challenge;
;  - cd10-commitments-open: (the commitment part) every commitment b < N is
;    Y_0 * mf[commitment_indexes[b]] + Y_1 * s_b;
;  - cd10-extraction: the statement: the commitment part and one of (i), (ii), (iii).
; The proofs are in lemmas.lisp.
;
; Hypotheses of cd10-commitments-open and cd10-extraction, and why each is there:
;  - cd10-checks-and-pairing for both proofs (ProofVerify's acceptance without the challenge
;    equation; for proof2 the pairing check is the same proposition, A_bar and B_bar being equal);
;  - the same init_res (cd10-init-res, ProofVerifyInit's output on ProofVerify's inputs):
;    (A_bar, B_bar, D, T1, T2, domain, C_tildes) are equal, the "first message";
;  - c ≠ c′, the challenges of the two parses (both in 1..r-1, valid_proof_tuple, so c - c′ is
;    not 0 mod r);
;  - x an integer with W = octets_to_pubkey(PK) = BP2 * x (x is the issuer's secret key; the
;    hypothesis defines x, the Prover need not know it). Only cd10-extraction uses it.

(in-package "ETSI-CD")

(include-book "lemmas")

;; ---------------------------------------------------------------------------------------------
;; ProofVerify's acceptance in the terms of this book

(defthm cd10-proof-verify-is-checks-and-pairing
  (let* ((l (len message-disclosures))
         (indexes (mm-disclosure-indexes message-disclosures l))
         (disclosed-indexes (car indexes))
         (commitment-indexes (cadr indexes))
         (disclosed-scalars (mm-messages-to-scalars disclosed-messages
                                                    (mm-select message-types disclosed-indexes)
                                                    *mm-api-id*))
         (c-octs (proof-challenge-octets
                  (cd10-init-res pk proof header disclosed-messages message-types
                                 message-disclosures)
                  disclosed-scalars disclosed-indexes commitments commitment-indexes ph)))
    (iff (equal (cd7-proof-verify pk proof header ph disclosed-messages commitments
                                  message-types message-disclosures)
                :valid)
         (and (cd10-checks-and-pairing pk proof header ph disclosed-messages commitments
                                       message-types message-disclosures)
              (equal (nth 10 (octets-to-proof proof))
                     (mm-hash-to-scalar c-octs (cd7-proof-dst *mm-api-id*))))))
  :rule-classes nil
  :hints (("Goal" :use (cd7-proof-verify-accepts
                        cd10-verifier-facts
                        (:instance cd10-nth-0
                                   (x (cd10-verifier-values rec))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(cd10-checks-and-pairing)))))

;; With the challenge equation, the same init_res forces the same challenge.
(defthm cd10-valid-same-init-res-same-challenge
  (implies (and (equal (cd7-proof-verify pk proof header ph disclosed-messages commitments
                                         message-types message-disclosures)
                       :valid)
                (equal (cd7-proof-verify pk proof2 header ph disclosed-messages commitments
                                         message-types message-disclosures)
                       :valid)
                (equal (cd10-init-res pk proof header disclosed-messages message-types
                                      message-disclosures)
                       (cd10-init-res pk proof2 header disclosed-messages message-types
                                      message-disclosures)))
           (equal (nth 10 (octets-to-proof proof))
                  (nth 10 (octets-to-proof proof2))))
  :rule-classes nil
  :hints (("Goal" :use (cd10-proof-verify-is-checks-and-pairing
                        (:instance cd10-proof-verify-is-checks-and-pairing (proof proof2)))
           :in-theory (theory 'minimal-theory))))

;; ---------------------------------------------------------------------------------------------
;; The statement

;; The commitment part: every commitment opens to mf at its original index with the extracted
;; opening s_b.
(defthm cd10-commitments-open
  (let* ((l (len message-disclosures))
         (indexes (mm-disclosure-indexes message-disclosures l))
         (disclosed-indexes (car indexes))
         (commitment-indexes (cadr indexes))
         (disclosed-scalars (mm-messages-to-scalars disclosed-messages
                                                    (mm-select message-types disclosed-indexes)
                                                    *mm-api-id*))
         (pr (octets-to-proof proof))
         (pr2 (octets-to-proof proof2))
         (commitment-gens (mm-commitment-generators *mm-api-id*))
         (y0 (nth 0 commitment-gens))
         (y1 (nth 1 commitment-gens))
         ;; the extracted values
         (s (cd10-extract-s pr pr2))
         (mf (cd10-full-scalars disclosed-scalars disclosed-indexes (cd10-extract-m pr pr2) l)))
    (implies (and (cd10-checks-and-pairing pk proof header ph disclosed-messages commitments
                                           message-types message-disclosures)
                  (cd10-checks-and-pairing pk proof2 header ph disclosed-messages commitments
                                           message-types message-disclosures)
                  (equal (cd10-init-res pk proof header disclosed-messages message-types
                                        message-disclosures)
                         (cd10-init-res pk proof2 header disclosed-messages message-types
                                        message-disclosures))
                  (not (equal (nth 10 pr) (nth 10 pr2)))
                  (natp b)
                  (< b (len commitment-indexes)))
             (equal (nth b commitments)
                    (mm-g1-add (mm-g1-mul y0 (nth (nth b commitment-indexes) mf))
                               (mm-g1-mul y1 (nth b s))))))
  :rule-classes nil
  :hints (("Goal" :use (cd10-two-proofs
                        (:instance cd10-parsed-commitments-open
                                   (p1 (mm-g1-p1))
                                   (q1 (cd10-verifier-values q1))
                                   (h (cd10-verifier-values h))
                                   (y0 (cd10-verifier-values y0))
                                   (y1 (cd10-verifier-values y1))
                                   (domain (cd10-verifier-values domain))
                                   (ds (cd10-verifier-values ds))
                                   (d (cd10-verifier-values d))
                                   (ci (cd10-verifier-values ci))
                                   (l (len message-disclosures))
                                   (pr (octets-to-proof proof))
                                   (pr2 (octets-to-proof proof2))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(cd10-checks-and-pairing)))))

;; CD-10.
(defthm cd10-extraction
  (let* ((l (len message-disclosures))
         (indexes (mm-disclosure-indexes message-disclosures l))
         (disclosed-indexes (car indexes))
         (commitment-indexes (cadr indexes))
         (disclosed-scalars (mm-messages-to-scalars disclosed-messages
                                                    (mm-select message-types disclosed-indexes)
                                                    *mm-api-id*))
         (pr (octets-to-proof proof))
         (pr2 (octets-to-proof proof2))
         (w (mm-octets-to-pubkey pk))
         (generators (mm-create-generators (+ l 1) *mm-api-id*))
         (q1 (nth 0 generators))
         (msg-generators (mm-slice generators 1 l))
         (domain (mm-calculate-domain pk q1 msg-generators header *mm-api-id*))
         (commitment-gens (mm-commitment-generators *mm-api-id*))
         (y0 (nth 0 commitment-gens))
         (y1 (nth 1 commitment-gens))
         ;; the extracted values
         (e (cd10-extract-e pr pr2))
         (s (cd10-extract-s pr pr2))
         (mf (cd10-full-scalars disclosed-scalars disclosed-indexes (cd10-extract-m pr pr2) l))
         (a* (cd10-extract-a pr pr2))
         ;; CoreVerify's B on mf (A.5.6.3)
         (b-mf (mm-g1-add (mm-g1-add (mm-g1-p1) (mm-g1-mul q1 domain))
                          (mm-dot msg-generators mf))))
    (implies (and (cd10-checks-and-pairing pk proof header ph disclosed-messages commitments
                                           message-types message-disclosures)
                  (cd10-checks-and-pairing pk proof2 header ph disclosed-messages commitments
                                           message-types message-disclosures)
                  (equal (cd10-init-res pk proof header disclosed-messages message-types
                                        message-disclosures)
                         (cd10-init-res pk proof2 header disclosed-messages message-types
                                        message-disclosures))
                  (not (equal (nth 10 pr) (nth 10 pr2)))
                  (integerp x)
                  (equal w (mm-g2-mul (mm-g2-bp2) x)))
             (and
              ;; every commitment opens to mf at its index
              (implies (and (natp b) (< b (len commitment-indexes)))
                       (equal (nth b commitments)
                              (mm-g1-add (mm-g1-mul y0 (nth (nth b commitment-indexes) mf))
                                         (mm-g1-mul y1 (nth b s)))))
              (or
               ;; (i) (A*, e) satisfies CoreVerify's equation on mf, A* != Identity_G1
               (and (not (equal a* (mm-g1-identity)))
                    (equal (mm-gt-mul (mm-pairing a* w)
                                      (mm-pairing (mm-g1-sub (mm-g1-mul a* e) b-mf)
                                                  (mm-g2-bp2)))
                           (mm-gt-identity)))
               ;; (ii) e = -x mod r
               (equal e (mod (- x) *mm-r*))
               ;; (iii) P1 + Q_1 * domain + dot(msg_generators, mf) = Identity_G1
               (equal b-mf (mm-g1-identity))))))
  :rule-classes nil
  :hints (("Goal" :use (cd10-two-proofs
                        cd10-commitments-open
                        (:instance cd10-parsed-cases
                                   (p1 (mm-g1-p1))
                                   (q1 (cd10-verifier-values q1))
                                   (h (cd10-verifier-values h))
                                   (y0 (cd10-verifier-values y0))
                                   (y1 (cd10-verifier-values y1))
                                   (domain (cd10-verifier-values domain))
                                   (ds (cd10-verifier-values ds))
                                   (d (cd10-verifier-values d))
                                   (ci (cd10-verifier-values ci))
                                   (l (len message-disclosures))
                                   (pr (octets-to-proof proof))
                                   (pr2 (octets-to-proof proof2))
                                   (w (mm-octets-to-pubkey pk))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(cd10-checks-and-pairing g1-mm-dot-is-dot
                                        curve-g1p-of-p1)))))

;; CD-10 with its alternatives named (cd10-alternatives, extract.lisp; the statement helper of
;; DR-TOP (A)): the hypotheses of cd10-extraction give cd10-alternatives.
(defthm cd10-extraction-alternatives
  (let ((pr (octets-to-proof proof))
        (pr2 (octets-to-proof proof2))
        (w (mm-octets-to-pubkey pk)))
    (implies (and (cd10-checks-and-pairing pk proof header ph disclosed-messages commitments
                                           message-types message-disclosures)
                  (cd10-checks-and-pairing pk proof2 header ph disclosed-messages commitments
                                           message-types message-disclosures)
                  (equal (cd10-init-res pk proof header disclosed-messages message-types
                                        message-disclosures)
                         (cd10-init-res pk proof2 header disclosed-messages message-types
                                        message-disclosures))
                  (not (equal (nth 10 pr) (nth 10 pr2)))
                  (integerp x)
                  (equal w (mm-g2-mul (mm-g2-bp2) x)))
             (cd10-alternatives pk proof proof2 header disclosed-messages message-types
                                message-disclosures x)))
  :rule-classes nil
  :hints (("Goal" :use cd10-extraction
           :in-theory (union-theories (theory 'minimal-theory) '(cd10-alternatives)))))
