; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; NP-5: the identity values of ProofInit (A.5.7.2) of the ETSI profile
; "BBS with Committed Disclosures" (TS 119 476-2 Annex A). A.5.3.4.3 says that the identity
; values of A_bar, B_bar and D "depend only on the signature (A, e) and the point B"; so a
; retry with fresh randomness cannot change ProofInit's verdict.
;
; The plain-language statement (NP-5):
;   "For points A, B of G1, an integer e and r1, r2 in [1, r−1], with ProofInit's formulas
;    (A.5.7.2) D = B·r2, A_bar = A·(r1·r2 mod r), B_bar = D·r1 − A_bar·e:
;    A_bar = Identity_G1 ⇔ A = Identity_G1; B_bar = Identity_G1 ⇔ B = A·e;
;    D = Identity_G1 ⇔ B = Identity_G1. About the procedure: when commitment_generators
;    succeeds, ProofInit's body (cd7-proof-init-body) returns INVALID exactly when
;    A = Identity_G1, B = A·e or B = Identity_G1, whatever r1, r2 in [1, r−1] and the other
;    random scalars (so a retry with fresh randomness gives the same verdict)."
;
; Theorems:
;  - np5-identity-values: the three equivalences, on ProofInit's formulas as
;    cd7-proof-init-body (cd7/prover.lisp) writes them;
;  - np5-proof-init-body-invalid: the procedure.

(in-package "ETSI-CD")

(include-book "../curve/algebra")
(local (include-book "kestrel/arithmetic-light/mod" :dir :system))

;; ---------------------------------------------------------------------------------------------
;; Lemmas

;; r1 r2 != 0 mod r for r1, r2 in [1, r - 1] (r prime).
(local
 (defthm np5-mod-product-nonzero
   (implies (and (integerp r1) (< 0 r1) (< r1 *mm-r*)
                 (integerp r2) (< 0 r2) (< r2 *mm-r*))
            (not (equal (mod (* r1 r2) *mm-r*) 0)))
   :hints (("Goal" :use ((:instance pfield::equal-of-0-and-mul-gen
                                    (pfield::x r1) (pfield::y r2) (pfield::p *mm-r*))
                         mm-primep-r)
            :in-theory (e/d (pfield::mul) (pfield::equal-of-0-and-mul-gen mm-primep-r
                                                                         (:e dm::primep)))))))

;; B_bar = D r1 - A_bar e = (B - A e) (r1 r2) (the normalizer).
(local
 (defthm np5-b-bar-form
   (implies (and (mm-g1p a) (mm-g1p b) (integerp e) (integerp r1) (integerp r2))
            (equal (mm-g1-add (mm-g1-mul (mm-g1-mul b r2) r1)
                              (mm-g1-neg (mm-g1-mul (mm-g1-mul a (mod (* r1 r2) *mm-r*)) e)))
                   (mm-g1-mul (mm-g1-add b (mm-g1-neg (mm-g1-mul a e))) (* r1 r2))))))

(local (in-theory (disable np5-b-bar-form)))

;; The three equivalences, one at a time.
(local
 (defthm np5-a-bar-identity
   (implies (and (mm-g1p a)
                 (integerp r1) (< 0 r1) (< r1 *mm-r*)
                 (integerp r2) (< 0 r2) (< r2 *mm-r*))
            (iff (equal (mm-g1-mul a (mod (* r1 r2) *mm-r*)) (mm-g1-identity))
                 (equal a (mm-g1-identity))))
   :hints (("Goal" :use (np5-mod-product-nonzero
                         (:instance g1-smul-equal-id (p a) (s (* r1 r2))))
            :in-theory (disable g1-smul-equal-id np5-mod-product-nonzero)))))

(local
 (defthm np5-d-identity
   (implies (and (mm-g1p b)
                 (integerp r2) (< 0 r2) (< r2 *mm-r*))
            (iff (equal (mm-g1-mul b r2) (mm-g1-identity))
                 (equal b (mm-g1-identity))))
   :hints (("Goal" :use ((:instance g1-smul-equal-id (p b) (s r2)))
            :in-theory (disable g1-smul-equal-id)))))

(local
 (defthm np5-b-bar-identity
   (implies (and (mm-g1p a) (mm-g1p b) (integerp e)
                 (integerp r1) (< 0 r1) (< r1 *mm-r*)
                 (integerp r2) (< 0 r2) (< r2 *mm-r*))
            (iff (equal (mm-g1-add (mm-g1-mul (mm-g1-mul b r2) r1)
                                   (mm-g1-neg (mm-g1-mul (mm-g1-mul a (mod (* r1 r2) *mm-r*))
                                                         e)))
                        (mm-g1-identity))
                 (equal b (mm-g1-mul a e))))
   :hints (("Goal" :use (np5-b-bar-form
                         np5-mod-product-nonzero
                         (:instance g1-smul-equal-id
                                    (p (mm-g1-add b (mm-g1-neg (mm-g1-mul a e))))
                                    (s (* r1 r2)))
                         (:instance g1-equal-iff-difference (x b) (y (mm-g1-mul a e))))
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(curve-g1p-of-add curve-g1p-of-neg curve-g1p-of-mul
                                         curve-g1p-booleanp))))))

;; NP-5, the formulas.
(defthm np5-identity-values
  (implies (and (mm-g1p a) (mm-g1p b) (integerp e)
                (integerp r1) (< 0 r1) (< r1 *mm-r*)
                (integerp r2) (< 0 r2) (< r2 *mm-r*))
           (let* ((d (mm-g1-mul b r2))                          ; D = B * r2
                  (a-bar (mm-g1-mul a (mod (* r1 r2) *mm-r*)))  ; A_bar = A * (r1 * r2)
                  (b-bar (mm-g1-add (mm-g1-mul d r1)            ; B_bar = D * r1 - A_bar * e
                                    (mm-g1-neg (mm-g1-mul a-bar e)))))
             (and (iff (equal a-bar (mm-g1-identity))
                       (equal a (mm-g1-identity)))
                  (iff (equal b-bar (mm-g1-identity))
                       (equal b (mm-g1-mul a e)))
                  (iff (equal d (mm-g1-identity))
                       (equal b (mm-g1-identity))))))
  :rule-classes nil
  :hints (("Goal" :use (np5-a-bar-identity np5-b-bar-identity np5-d-identity)
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(curve-g1p-of-mul curve-g1p-booleanp)))))

;; NP-5, the procedure: ProofInit's body (after its input validation) returns INVALID exactly
;; when A = Identity_G1, B = A * e or B = Identity_G1, with
;; B = P1 + Q_1 * domain + dot(msg_generators, messages), for every r1, r2 in [1, r - 1]
;; (random_scalars[0], random_scalars[1]) and every other random scalar, when
;; commitment_generators succeeded.
(defthm np5-proof-init-body-invalid
  (let ((r1 (nth 0 random-scalars))
        (r2 (nth 1 random-scalars))
        (b (mm-g1-add (mm-g1-add p1 (mm-g1-mul q1 domain))
                      (mm-dot msg-generators messages))))
    (implies (and (mm-g1p a) (integerp e)
                  (integerp r1) (< 0 r1) (< r1 *mm-r*)
                  (integerp r2) (< 0 r2) (< r2 *mm-r*)
                  (not (mm-failp commitment-gens)))
             (iff (equal (cd7-proof-init-body p1 q1 msg-generators domain messages
                                              undisclosed-indexes commitment-indexes a e
                                              random-scalars s-tildes commitment-gens)
                         :invalid)
                  (or (equal a (mm-g1-identity))
                      (equal b (mm-g1-mul a e))
                      (equal b (mm-g1-identity))))))
  :rule-classes nil
  :hints (("Goal" :use (:instance np5-identity-values
                                  (b (mm-g1-add (mm-g1-add p1 (mm-g1-mul q1 domain))
                                                (cd7-recompute-dot msg-generators messages)))
                                  (r1 (nth 0 random-scalars))
                                  (r2 (nth 1 random-scalars)))
           :in-theory (disable cd7-proof-init-c-tildes cd7-recompute-dot mm-slice mm-select
                               g1-smul-equal-id))))
