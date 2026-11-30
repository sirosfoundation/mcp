; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; CD-3 in ACL2: binding of the commitments of the ETSI profile "BBS with Committed Disclosures"
; (TS 119 476-2 Annex A), on the pseudocode's compute_commitments (A.6.1.1; the function CD-7
; uses for the commitments of PrecomputeCommitment, A.6.1.3, and ProofGen, A.5.6.4), over the
; one curve model (G-1).
;
; Annex wording: "Binding: two different openings of one commitment yield the discrete
; logarithm of Y_0 to the base Y_1."
;
; Theorems (CD-3):
;  - cd3-binding-single: for points Y_0, Y_1 of G1 with Y_1 != Identity_G1 and integers
;    m, s, m', s' in [0, r-1] with Y_0 * m + Y_1 * s = Y_0 * m' + Y_1 * s' and
;    (m, s) != (m', s'): m != m', and Y_1 * x = Y_0 for x = cd3-dlog(m, s, m', s')
;    = (s' - s) * (m - m')^-1 mod r.
;  - cd3-binding: if compute_commitments(ms, ss, api_id) = compute_commitments(ms', ss', api_id)
;    and that result is not INVALID or ABORT (it is a commitment vector: commitment_generators
;    succeeded, the lengths match, the openings are canonical scalars), the committed scalars
;    ms, ms' are in [0, r-1], (ms, ss) != (ms', ss'), and the four vectors are true lists (an
;    ACL2 representation detail: the procedure reads only their elements), then
;    (Y_0, Y_1) = commitment_generators(api_id) are points of G1, Y_1 != Identity_G1, and
;    Y_1 * cd3-extract(ms, ss, ms', ss') = Y_0, where cd3-extract applies cd3-dlog at the
;    first position at which the openings differ.
; No curve-model constraint beyond G-1's group laws and prime order is used.

(in-package "ETSI-CD")

(include-book "../curve/algebra")
(include-book "../cd7/verify")
(local (include-book "kestrel/arithmetic-light/mod" :dir :system))

;; mm-core-sign-a folds Y * (u^-1) into the CoreSign formula; not wanted here.
(local (in-theory (disable mm-core-sign-a)))

;; The discrete logarithm of Y_0 to the base Y_1 from two openings (m, s), (m2, s2).
(defun cd3-dlog (m s m2 s2)
  (mod (* (- s2 s) (mm-inverse (- m m2))) *mm-r*))

;; Y_0 m + Y_1 s = Y_0 m2 + Y_1 s2  ==>  Y_0 (m - m2) = Y_1 (s2 - s).
(defthm-m-lincomb cd3-difference
  :instance g1
  :hyps ((mm-g1p y0) (mm-g1p y1) (integerp m) (integerp s) (integerp m2) (integerp s2))
  :given (((mm-g1-add (mm-g1-mul y0 m) (mm-g1-mul y1 s))
           (mm-g1-add (mm-g1-mul y0 m2) (mm-g1-mul y1 s2))
           1))
  :concl ((mm-g1-mul y0 (- m m2)) (mm-g1-mul y1 (- s2 s))))

(local
 (encapsulate
   ()
   (local (include-book "arithmetic-5/top" :dir :system))
   (defthm cd3-mod-diff-zero
     (implies (and (integerp a) (<= 0 a) (< a *mm-r*)
                   (integerp b) (<= 0 b) (< b *mm-r*))
              (iff (equal (mod (- a b) *mm-r*) 0)
                   (equal a b)))
     :hints (("Goal" :cases ((< a b) (< b a)))))))

;; Y_1 * ((s2 - s) * d^-1 mod r) = (Y_1 * (s2 - s)) * d^-1.
(local
 (defthm cd3-dlog-smul
   (implies (and (mm-g1p y1) (integerp m) (integerp s) (integerp m2) (integerp s2))
            (equal (mm-g1-mul y1 (cd3-dlog m s m2 s2))
                   (mm-g1-mul (mm-g1-mul y1 (- s2 s)) (mm-inverse (- m m2)))))))

(defthm cd3-binding-single
  (implies (and (mm-g1p y0) (mm-g1p y1) (not (equal y1 (mm-g1-identity)))
                (integerp m) (<= 0 m) (< m *mm-r*)
                (integerp s) (<= 0 s) (< s *mm-r*)
                (integerp m2) (<= 0 m2) (< m2 *mm-r*)
                (integerp s2) (<= 0 s2) (< s2 *mm-r*)
                (equal (mm-g1-add (mm-g1-mul y0 m) (mm-g1-mul y1 s))
                       (mm-g1-add (mm-g1-mul y0 m2) (mm-g1-mul y1 s2)))
                (not (and (equal m m2) (equal s s2))))
           (and (not (equal m m2))
                (equal (mm-g1-mul y1 (cd3-dlog m s m2 s2)) y0)))
  :rule-classes nil
  :hints (("Goal"
           :use (cd3-difference
                 (:instance g1-smul-equal-id (p y1) (s (- s2 s)))
                 (:instance cd3-mod-diff-zero (a s2) (b s))
                 (:instance cd3-mod-diff-zero (a m) (b m2))
                 (:instance g1-solve-smul
                            (p y0) (d (- m m2)) (q (mm-g1-mul y1 (- s2 s)))))
           :in-theory (disable g1-smul-equal-id cd3-mod-diff-zero
                               cd3-dlog))))

;; ---------------------------------------------------------------------------------------------
;; The vector form, on compute_commitments (A.6.1.1).

;; cd3-dlog at the first position at which the openings (ms, ss) and (ms2, ss2) differ.
(defun cd3-extract (ms ss ms2 ss2)
  (cond ((or (endp ms) (endp ms2)) 0)
        ((and (equal (car ms) (car ms2)) (equal (car ss) (car ss2)))
         (cd3-extract (cdr ms) (cdr ss) (cdr ms2) (cdr ss2)))
        (t (cd3-dlog (car ms) (car ss) (car ms2) (car ss2)))))

(local
 (defthm cd3-loop-of-endp
   (implies (endp ms)
            (equal (mm-compute-commitments-loop ms ss y0 y1) nil))))

(local
 (defthm cd3-loop-of-consp
   (implies (and (consp ms)
                 (not (eq (mm-compute-commitments-loop ms ss y0 y1) :invalid)))
            (consp (mm-compute-commitments-loop ms ss y0 y1)))))

(local
 (defthm cd3-head-case
   (implies (and (mm-g1p y0) (mm-g1p y1) (not (equal y1 (mm-g1-identity)))
                 (consp ms) (consp ss) (consp ms2) (consp ss2)
                 (mm-canonical-scalar (car ms)) (mm-canonical-scalar (car ss))
                 (mm-canonical-scalar (car ms2)) (mm-canonical-scalar (car ss2))
                 (not (eq (mm-compute-commitments-loop ms ss y0 y1) :invalid))
                 (equal (mm-compute-commitments-loop ms ss y0 y1)
                        (mm-compute-commitments-loop ms2 ss2 y0 y1))
                 (not (and (equal (car ms) (car ms2)) (equal (car ss) (car ss2)))))
            (equal (mm-g1-mul y1 (cd3-dlog (car ms) (car ss) (car ms2) (car ss2))) y0))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance cd3-binding-single
                             (m (car ms)) (s (car ss)) (m2 (car ms2)) (s2 (car ss2))))
            :expand ((mm-compute-commitments-loop ms ss y0 y1)
                     (mm-compute-commitments-loop ms2 ss2 y0 y1))
            :in-theory (disable cd3-dlog)))))

(local
 (defthm cd3-loop-binding
   (implies (and (mm-g1p y0) (mm-g1p y1) (not (equal y1 (mm-g1-identity)))
                 (mm-valid-scalars ms) (mm-valid-scalars ss)
                 (mm-valid-scalars ms2) (mm-valid-scalars ss2)
                 (true-listp ms) (true-listp ss) (true-listp ms2) (true-listp ss2)
                 (equal (len ss) (len ms)) (equal (len ss2) (len ms2))
                 (not (eq (mm-compute-commitments-loop ms ss y0 y1) :invalid))
                 (equal (mm-compute-commitments-loop ms ss y0 y1)
                        (mm-compute-commitments-loop ms2 ss2 y0 y1))
                 (not (and (equal ms ms2) (equal ss ss2))))
            (equal (mm-g1-mul y1 (cd3-extract ms ss ms2 ss2)) y0))
   :hints (("Goal" :induct (cd3-extract ms ss ms2 ss2)
            :in-theory (disable cd3-dlog))
           (and stable-under-simplificationp
                '(:use (cd3-head-case))))))

(local
 (defthm cd3-two-generators
   (implies (and (mm-in-g1 g) (mm-nonidentity g) (equal (len g) 2))
            (and (mm-g1p (nth 0 g)) (mm-g1p (nth 1 g))
                 (not (equal (nth 1 g) (mm-g1-identity)))))
   :hints (("Goal" :expand ((mm-in-g1 g) (mm-in-g1 (cdr g))
                            (mm-nonidentity g) (mm-nonidentity (cdr g))
                            (len g) (len (cdr g)))))))

;; commitment_generators (A.6.1.1): when it succeeds, Y_0 and Y_1 are points of G1 and
;; Y_1 != Identity_G1 (create_generators' identity check).
(defthm cd3-commitment-generators-facts
  (let ((gens (mm-commitment-generators api-id)))
    (implies (not (mm-failp gens))
             (and (mm-g1p (nth 0 gens))
                  (mm-g1p (nth 1 gens))
                  (not (equal (nth 1 gens) (mm-g1-identity))))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance cd7-create-generators-valid
                                   (l 1) (api-id (append (mm-ascii "COM_DIS_") api-id)))
                        (:instance cd3-two-generators (g (mm-commitment-generators api-id))))
           :in-theory (e/d (mm-valid-generators mm-commitment-generators)
                           (cd3-two-generators mm-create-generators
                                               (:e mm-create-generators))))))

(defthm cd3-binding
  (let* ((gens (mm-commitment-generators api-id))
         (y0 (nth 0 gens))
         (y1 (nth 1 gens))
         (c (mm-compute-commitments ms ss api-id)))
    (implies (and (not (mm-failp c))
                  (equal c (mm-compute-commitments ms2 ss2 api-id))
                  (mm-valid-scalars ms) (mm-valid-scalars ms2)
                  (true-listp ms) (true-listp ss) (true-listp ms2) (true-listp ss2)
                  (not (and (equal ms ms2) (equal ss ss2))))
             (and (mm-g1p y0)
                  (mm-g1p y1)
                  (not (equal y1 (mm-g1-identity)))
                  (equal (mm-g1-mul y1 (cd3-extract ms ss ms2 ss2)) y0))))
  :rule-classes nil
  :hints (("Goal"
           :use (cd3-commitment-generators-facts
                 (:instance cd3-loop-binding
                            (y0 (nth 0 (mm-commitment-generators api-id)))
                            (y1 (nth 1 (mm-commitment-generators api-id)))))
           :in-theory (e/d (mm-compute-commitments)
                           (cd3-loop-binding mm-commitment-generators cd3-extract)))))
