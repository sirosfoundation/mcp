; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; PM-4: two-transcript special soundness (extraction) of the pseudonym plugin "pseudonym/1"
; (Annex A clauses A.7.4.7 and A.7.4.8.1; model.lisp); RP-4 and CD-10 analogue.
;
; Statement:
;  - Given two parsed tuples (nym, c, zm, zs) and (nym, c2, zm2, zs2) for the same commitments
;    D_0..D_(k-1) and bases OP_0..OP_(k-1), with canonical challenges c != c2 and equal
;    recomputed first messages T1 = T1_2 and T2 = T2_2, the extractor
;      m_i = (zm_i - zm2_i) * (c - c2)^-1 mod r
;      s_i = (zs_i - zs2_i) * (c - c2)^-1 mod r
;    produces canonical scalars m, s of length k such that:
;      (i)  D_i = Y_0 * m_i + Y_1 * s_i for every 0 <= i < k;
;      (ii) nym = dot(OP, m).
;    (pm-4-extract-core).
;  - Binding corollary (pm-4-opening-agreement): if D_i also has openings (ms_bbs, ss_bbs)
;    (from the BBS proof, statement CD-10) and (m, s) != (ms_bbs, ss_bbs) at some coordinate,
;    then CD-3 gives an explicit discrete logarithm x with Y_1 * x = Y_0; otherwise m = ms_bbs
;    and nym = dot(OP, ms_bbs).

(in-package "ETSI-CD")

(include-book "completeness")
(include-book "../../cd10/lemmas")
(include-book "../../cd3/binding")
(local (include-book "kestrel/arithmetic-light/mod" :dir :system))

(local (in-theory (disable mm-core-sign-a)))

;; ---------------------------------------------------------------------------------------------
;; Statement helpers

;; Extract k scalars ((x_i - x2_i) * (c - c2)^-1 mod r).
(defun pm-extract-scalars (xs xs2 c c2)
  (if (endp xs)
      nil
    (cons (cd10-extract-scalar (car xs) (car xs2) c c2)
          (pm-extract-scalars (cdr xs) (cdr xs2) c c2))))

;; ---------------------------------------------------------------------------------------------
;; Local algebraic helpers

(local
 (encapsulate
   ()
   (local (include-book "arithmetic-5/top" :dir :system))
   (defthm pm-mod-diff-nonzero
     (implies (and (mm-canonical-scalar c)
                   (mm-canonical-scalar c2)
                   (not (equal c c2)))
              (not (equal (mod (- c c2) *mm-r*) 0)))
     :hints (("Goal" :in-theory (enable mm-canonical-scalar)
              :cases ((< c c2) (< c2 c)))))))

(local
 (defthm pm-extract-scalars-shape
   (implies (and (integer-listp xs) (integer-listp xs2)
                 (equal (len xs) (len xs2))
                 (integerp c) (integerp c2))
            (and (true-listp (pm-extract-scalars xs xs2 c c2))
                 (equal (len (pm-extract-scalars xs xs2 c c2)) (len xs))
                 (mm-valid-scalars (pm-extract-scalars xs xs2 c c2))))
   :hints (("Goal" :induct (pm-extract-scalars xs xs2 c c2)
            :in-theory (enable cd10-extract-scalar mm-canonical-scalar)))))

;; T1 extraction: pairwise from equal pm-recompute-t1 vectors.
(local
 (defun pm-t1-ind (ds zm zm2 zs zs2)
   (if (endp ds)
       (list zm zm2 zs zs2)
     (pm-t1-ind (cdr ds) (cdr zm) (cdr zm2) (cdr zs) (cdr zs2)))))

(local
 (defthm pm-extract-t1-commitments
   (implies (and (mm-g1p y0) (mm-g1p y1)
                 (mm-in-g1 ds)
                 (integer-listp zm) (integer-listp zm2)
                 (integer-listp zs) (integer-listp zs2)
                 (equal (len zm) (len ds))
                 (equal (len zm2) (len ds))
                 (equal (len zs) (len ds))
                 (equal (len zs2) (len ds))
                 (integerp c) (integerp c2)
                 (not (equal (mod (- c c2) *mm-r*) 0))
                 (equal (pm-recompute-t1 ds zm zs c y0 y1)
                        (pm-recompute-t1 ds zm2 zs2 c2 y0 y1)))
            (pm-commitments-match-p ds
                                    (pm-extract-scalars zm zm2 c c2)
                                    (pm-extract-scalars zs zs2 c c2)
                                    y0 y1))
   :hints (("Goal" :induct (pm-t1-ind ds zm zm2 zs zs2))
           ("Subgoal *1/2"
            :use ((:instance cd10-c-tilde-extract
                             (cb (car ds))
                             (m-hat (car zm)) (m-hat2 (car zm2))
                             (s-hat (car zs)) (s-hat2 (car zs2))
                             (c c) (c2 c2)))))))

;; dot(ops, pm-extract-scalars(zm, zm2, c, c2)) = (dot(ops, zm) - dot(ops, zm2)) * (c - c2)^-1.
(local
 (defun pm-dot-ext-ind (ops xs xs2)
   (if (endp ops)
       (list xs xs2)
     (pm-dot-ext-ind (cdr ops) (cdr xs) (cdr xs2)))))

(defthm-m-lincomb pm-dot-ext-step
  :instance g1
  :hyps ((mm-g1p p) (mm-g1p r1) (mm-g1p r2)
         (integerp x1) (integerp x2) (integerp inv))
  :given (((mm-g1-identity) (mm-g1-identity) 0))
  :concl ((mm-g1-add (mm-g1-mul p (* (- x1 x2) inv))
                     (mm-g1-mul (mm-g1-sub r1 r2) inv))
          (mm-g1-mul (mm-g1-sub (mm-g1-add (mm-g1-mul p x1) r1)
                                (mm-g1-add (mm-g1-mul p x2) r2))
                     inv)))

(local (in-theory (disable mm-dot)))

(local
 (defthm pm-dot-of-extract-scalars
   (implies (and (mm-in-g1 ops)
                 (integer-listp xs) (integer-listp xs2)
                 (equal (len xs) (len ops))
                 (equal (len xs2) (len ops))
                 (integerp c) (integerp c2))
            (equal (mm-dot ops (pm-extract-scalars xs xs2 c c2))
                   (mm-g1-mul (mm-g1-sub (mm-dot ops xs) (mm-dot ops xs2))
                              (mm-inverse (- c c2)))))
   :hints (("Goal" :induct (pm-dot-ext-ind ops xs xs2)
            :in-theory (enable cd10-extract-scalar))
           ("Subgoal *1/2"
            :use ((:instance pm-dot-ext-step
                             (p (car ops))
                             (r1 (mm-dot (cdr ops) (cdr xs)))
                             (r2 (mm-dot (cdr ops) (cdr xs2)))
                             (x1 (car xs)) (x2 (car xs2))
                             (inv (mm-inverse (- c c2)))))
            ))))

;; T2 extraction: dot(OP, zm) - nym*c = dot(OP, zm2) - nym*c2 => nym*(c - c2) = dot(OP, zm) - dot(OP, zm2).
(defthm-m-lincomb pm-t2-difference
  :instance g1
  :hyps ((mm-g1p nym) (mm-g1p x1) (mm-g1p x2) (integerp c) (integerp c2))
  :given (((mm-g1-sub x1 (mm-g1-mul nym c))
           (mm-g1-sub x2 (mm-g1-mul nym c2))
           -1))
  :concl ((mm-g1-mul nym (- c c2))
          (mm-g1-sub x1 x2)))

(local
 (defthm pm-extract-t2-nym
   (implies (and (mm-in-g1 ops)
                 (mm-g1p nym)
                 (integer-listp zm) (integer-listp zm2)
                 (equal (len zm) (len ops))
                 (equal (len zm2) (len ops))
                 (integerp c) (integerp c2)
                 (not (equal (mod (- c c2) *mm-r*) 0))
                 (equal (pm-recompute-t2 ops zm nym c)
                        (pm-recompute-t2 ops zm2 nym c2)))
            (equal (mm-dot ops (pm-extract-scalars zm zm2 c c2))
                   nym))
   :hints (("Goal"
            :use ((:instance pm-dot-of-extract-scalars (xs zm) (xs2 zm2))
                  (:instance pm-t2-difference
                             (x1 (mm-dot ops zm))
                             (x2 (mm-dot ops zm2))
                             (nym nym) (c c) (c2 c2))
                  (:instance g1-solve-smul
                             (p nym)
                             (d (- c c2))
                             (q (mm-g1-sub (mm-dot ops zm) (mm-dot ops zm2)))))
            :in-theory (e/d (pm-recompute-t2 mm-inverse-is-zr-inv)
                            (g1-algebra-rules pm-extract-scalars pm-dot-of-extract-scalars))))))

;; ---------------------------------------------------------------------------------------------
;; PM-4: Main special-soundness theorems

(defthm pm-4-extract-core
  (implies (and (mm-g1p y0) (mm-g1p y1)
                (mm-in-g1 ds) (mm-in-g1 ops) (mm-g1p nym)
                (equal (len ops) (len ds))
                (true-listp zm) (true-listp zm2) (true-listp zs) (true-listp zs2)
                (mm-valid-scalars zm) (mm-valid-scalars zm2)
                (mm-valid-scalars zs) (mm-valid-scalars zs2)
                (equal (len zm) (len ds)) (equal (len zm2) (len ds))
                (equal (len zs) (len ds)) (equal (len zs2) (len ds))
                (mm-canonical-scalar c) (mm-canonical-scalar c2)
                (not (equal c c2))
                (equal (pm-recompute-t1 ds zm zs c y0 y1)
                       (pm-recompute-t1 ds zm2 zs2 c2 y0 y1))
                (equal (pm-recompute-t2 ops zm nym c)
                       (pm-recompute-t2 ops zm2 nym c2)))
           (let ((ms (pm-extract-scalars zm zm2 c c2))
                 (ss (pm-extract-scalars zs zs2 c c2)))
             (and (true-listp ms) (true-listp ss)
                  (equal (len ms) (len ds)) (equal (len ss) (len ds))
                  (mm-valid-scalars ms) (mm-valid-scalars ss)
                  (pm-commitments-match-p ds ms ss y0 y1)
                  (equal (mm-dot ops ms) nym))))
  :hints (("Goal" :use pm-extract-t2-nym :in-theory (disable pm-extract-t2-nym pm-recompute-t1 pm-recompute-t2 pm-extract-scalars))))

;; Opening agreement with BBS commitments (CD-3 binding).
(local
 (defun pm-find-diff-ind (ds ms ss ms2 ss2)
   (if (endp ds)
       (list ms ss ms2 ss2)
     (pm-find-diff-ind (cdr ds) (cdr ms) (cdr ss) (cdr ms2) (cdr ss2)))))

(local
 (defthm pm-binding-vector
   (implies (and (mm-g1p y0) (mm-g1p y1)
                 (not (equal y1 (mm-g1-identity)))
                 (true-listp ms) (true-listp ss)
                 (true-listp ms2) (true-listp ss2)
                 (mm-valid-scalars ms) (mm-valid-scalars ss)
                 (mm-valid-scalars ms2) (mm-valid-scalars ss2)
                 (pm-commitments-match-p ds ms ss y0 y1)
                 (pm-commitments-match-p ds ms2 ss2 y0 y1)
                 (not (and (equal ms ms2) (equal ss ss2))))
            (equal (mm-g1-mul y1 (cd3-extract ms ss ms2 ss2)) y0))
   :hints (("Goal" :induct (pm-find-diff-ind ds ms ss ms2 ss2)
            :in-theory (enable cd3-extract mm-canonical-scalar))
           ("Subgoal *1/2"
            :use ((:instance cd3-binding-single
                             (m (car ms)) (s (car ss))
                             (m2 (car ms2)) (s2 (car ss2))))))))

(defthm pm-4-opening-agreement
  (implies (and (mm-g1p y0) (mm-g1p y1)
                (not (equal y1 (mm-g1-identity)))
                (mm-in-g1 ds) (mm-in-g1 ops) (mm-g1p nym)
                (equal (len ops) (len ds))
                (true-listp ms-bbs) (true-listp ss-bbs)
                (mm-valid-scalars ms-bbs) (mm-valid-scalars ss-bbs)
                (pm-commitments-match-p ds ms-bbs ss-bbs y0 y1)
                (true-listp zm) (true-listp zm2) (true-listp zs) (true-listp zs2)
                (mm-valid-scalars zm) (mm-valid-scalars zm2)
                (mm-valid-scalars zs) (mm-valid-scalars zs2)
                (equal (len zm) (len ds)) (equal (len zm2) (len ds))
                (equal (len zs) (len ds)) (equal (len zs2) (len ds))
                (mm-canonical-scalar c) (mm-canonical-scalar c2)
                (not (equal c c2))
                (equal (pm-recompute-t1 ds zm zs c y0 y1)
                       (pm-recompute-t1 ds zm2 zs2 c2 y0 y1))
                (equal (pm-recompute-t2 ops zm nym c)
                       (pm-recompute-t2 ops zm2 nym c2)))
           (let ((ms (pm-extract-scalars zm zm2 c c2))
                 (ss (pm-extract-scalars zs zs2 c c2)))
             (or (equal (mm-g1-mul y1 (cd3-extract ms ss ms-bbs ss-bbs)) y0)
                 (and (equal ms ms-bbs)
                      (equal ss ss-bbs)
                      (equal (mm-dot ops ms-bbs) nym)))))
  :rule-classes nil
  :hints (("Goal"
           :use (pm-4-extract-core
                 (:instance pm-binding-vector
                            (ms (pm-extract-scalars zm zm2 c c2))
                            (ss (pm-extract-scalars zs zs2 c c2))
                            (ms2 ms-bbs) (ss2 ss-bbs)))
           :in-theory (disable pm-4-extract-core pm-binding-vector
                               pm-recompute-t1 pm-recompute-t2 pm-extract-scalars))))
