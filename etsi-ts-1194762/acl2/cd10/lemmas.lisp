; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; CD-10, the lemmas of the extraction theorem (extraction.lisp) for the ETSI profile "BBS with
; Committed Disclosures" (TS 119 476-2 Annex A). The plain-language statement is quoted in
; extract.lisp and extraction.lisp. The argument, on the ACL2 model's procedures:
;   T1 = T1'      ==>  B_bar = D * r1 - A_bar * e;
;   T2 = T2'      ==>  P1 + Q_1 * domain + dot(msg_generators, mf) = D * r3
;                      (the disclosure split of dot over disclosed and undisclosed indexes);
;   C~_b = C~'_b  ==>  commitments[b] = Y_0 * mf[commitment_indexes[b]] + Y_1 * s_b;
;   the pairing check and W = BP2 * x  ==>  A_bar * x = B_bar, so A_bar * (x + e) = D * r1;
;   r3 = 0: (iii); r1 = 0: A_bar * (x + e) = Identity_G1, A_bar != Identity_G1, so e = -x (ii);
;   otherwise A* = A_bar * (r3 / r1) != Identity_G1 and A* * (x + e) = D * r3 = B, so (A*, e)
;   satisfies CoreVerify's equation (i) (core-equation-of-extracted, curve/pairing.lisp).
; Every group fact comes from the curve model's constraints (curve/model.lisp, G-1) through the
; module library (curve/algebra.lisp); no cryptographic assumption is used.
;
; Sections:
;  1. the algebra over generic points and scalars: cd10-t1-extract, cd10-c-tilde-extract,
;     cd10-dot-of-extract-scalars, cd10-t2-extract, cd10-cases (and its three cases);
;  2. scalars and indexes: the ranges of the extracted scalars, c - c' != 0 mod r, the fields of
;     a parsed proof, entry b of the C_tildes loop, select of mf, dot(H, mf);
;  3. from equal Recompute values (cd7-recompute, A.5.7.4) of two parsed proofs to the
;     conclusions: cd10-parsed-t1, cd10-parsed-t2, cd10-parsed-commitments-open, cd10-parsed-cases;
;  4. the verifier's values: under ProofVerify's checks (cd7-verify-checks), init_res is
;     (A_bar, B_bar, D, T1, T2, domain, C_tildes) of cd7-recompute, and the facts section 3
;     needs hold (cd10-verifier-facts, cd10-two-proofs).

(in-package "ETSI-CD")

(include-book "extract")
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/take" :dir :system))

;; CoreSign's A (mm/core.lisp) folds P * inverse(u + v) into mm-bbs12-a; not wanted here.
(local (in-theory (disable mm-core-sign-a)))

;; =============================================================================================
;; 1. The algebra over generic points and scalars
;; =============================================================================================

;; T1 (A.5.7.4): B_bar c + A_bar e_hat + D r1_hat = B_bar c' + A_bar e_hat' + D r1_hat' gives
;; B_bar (c - c') = A_bar (e_hat' - e_hat) + D (r1_hat' - r1_hat), so, for c - c' != 0 mod r,
;; B_bar = D r1 - A_bar e with e = (e_hat - e_hat') / (c - c'), r1 = (r1_hat' - r1_hat) / (c - c').
(defthm-m-lincomb cd10-t1-difference
  :instance g1
  :hyps ((mm-g1p a-bar) (mm-g1p b-bar) (mm-g1p d)
         (integerp c) (integerp c2) (integerp e-hat) (integerp e-hat2)
         (integerp r1-hat) (integerp r1-hat2))
  :given (((mm-g1-add (mm-g1-add (mm-g1-mul b-bar c) (mm-g1-mul a-bar e-hat))
                      (mm-g1-mul d r1-hat))
           (mm-g1-add (mm-g1-add (mm-g1-mul b-bar c2) (mm-g1-mul a-bar e-hat2))
                      (mm-g1-mul d r1-hat2))
           1))
  :concl ((mm-g1-mul b-bar (- c c2))
          (mm-g1-add (mm-g1-mul a-bar (- e-hat2 e-hat)) (mm-g1-mul d (- r1-hat2 r1-hat)))))

(defthm cd10-t1-extract
  (implies (and (mm-g1p a-bar) (mm-g1p b-bar) (mm-g1p d)
                (integerp c) (integerp c2) (integerp e-hat) (integerp e-hat2)
                (integerp r1-hat) (integerp r1-hat2)
                (not (equal (mod (- c c2) *mm-r*) 0))
                (equal (mm-g1-add (mm-g1-add (mm-g1-mul b-bar c) (mm-g1-mul a-bar e-hat))
                                  (mm-g1-mul d r1-hat))
                       (mm-g1-add (mm-g1-add (mm-g1-mul b-bar c2) (mm-g1-mul a-bar e-hat2))
                                  (mm-g1-mul d r1-hat2))))
           (equal b-bar
                  (mm-g1-add (mm-g1-mul d (cd10-extract-scalar r1-hat2 r1-hat c c2))
                             (mm-g1-neg (mm-g1-mul a-bar
                                                   (cd10-extract-scalar e-hat e-hat2 c c2))))))
  :rule-classes nil
  :hints (("Goal"
           :use (cd10-t1-difference
                 (:instance g1-solve-smul
                            (p b-bar)
                            (d (- c c2))
                            (q (mm-g1-add (mm-g1-mul a-bar (- e-hat2 e-hat))
                                          (mm-g1-mul d (- r1-hat2 r1-hat))))))
           :in-theory (e/d (mm-inverse-is-zr-inv) (g1-algebra-rules)))))

;; One C_tilde (A.5.7.4): Y_0 m_hat + Y_1 s_hat - C c = Y_0 m_hat' + Y_1 s_hat' - C c' gives
;; C = Y_0 m + Y_1 s with m = (m_hat - m_hat') / (c - c'), s = (s_hat - s_hat') / (c - c').
(defthm-m-lincomb cd10-c-tilde-difference
  :instance g1
  :hyps ((mm-g1p y0) (mm-g1p y1) (mm-g1p cb)
         (integerp c) (integerp c2) (integerp m-hat) (integerp m-hat2)
         (integerp s-hat) (integerp s-hat2))
  :given (((mm-g1-add (mm-g1-add (mm-g1-mul y0 m-hat) (mm-g1-mul y1 s-hat))
                      (mm-g1-neg (mm-g1-mul cb c)))
           (mm-g1-add (mm-g1-add (mm-g1-mul y0 m-hat2) (mm-g1-mul y1 s-hat2))
                      (mm-g1-neg (mm-g1-mul cb c2)))
           -1))
  :concl ((mm-g1-mul cb (- c c2))
          (mm-g1-add (mm-g1-mul y0 (- m-hat m-hat2)) (mm-g1-mul y1 (- s-hat s-hat2)))))

(defthm cd10-c-tilde-extract
  (implies (and (mm-g1p y0) (mm-g1p y1) (mm-g1p cb)
                (integerp c) (integerp c2) (integerp m-hat) (integerp m-hat2)
                (integerp s-hat) (integerp s-hat2)
                (not (equal (mod (- c c2) *mm-r*) 0))
                (equal (mm-g1-add (mm-g1-add (mm-g1-mul y0 m-hat) (mm-g1-mul y1 s-hat))
                                  (mm-g1-neg (mm-g1-mul cb c)))
                       (mm-g1-add (mm-g1-add (mm-g1-mul y0 m-hat2) (mm-g1-mul y1 s-hat2))
                                  (mm-g1-neg (mm-g1-mul cb c2)))))
           (equal cb
                  (mm-g1-add (mm-g1-mul y0 (cd10-extract-scalar m-hat m-hat2 c c2))
                             (mm-g1-mul y1 (cd10-extract-scalar s-hat s-hat2 c c2)))))
  :rule-classes nil
  :hints (("Goal"
           :use (cd10-c-tilde-difference
                 (:instance g1-solve-smul
                            (p cb)
                            (d (- c c2))
                            (q (mm-g1-add (mm-g1-mul y0 (- m-hat m-hat2))
                                          (mm-g1-mul y1 (- s-hat s-hat2))))))
           :in-theory (e/d (mm-inverse-is-zr-inv) (g1-algebra-rules)))))

;; dot(P, ((x_i - x'_i) / (c - c'))_i) = (dot(P, x) - dot(P, x')) * inverse(c - c').
(defun cd10-dot-ind (ps xs xs2)
  (if (endp ps)
      (list xs xs2)
    (cd10-dot-ind (cdr ps) (cdr xs) (cdr xs2))))

(defthm cd10-dot-of-extract-scalars
  (implies (and (g1-p-listp ps)
                (integer-listp xs) (integer-listp xs2)
                (<= (len ps) (len xs)) (<= (len ps) (len xs2))
                (integerp c) (integerp c2))
           (equal (cd7-recompute-dot ps (cd10-extract-scalars xs xs2 c c2))
                  (mm-g1-mul (mm-g1-add (cd7-recompute-dot ps xs)
                                        (mm-g1-neg (cd7-recompute-dot ps xs2)))
                             (mm-inverse (- c c2)))))
  :hints (("Goal" :induct (cd10-dot-ind ps xs xs2)
           :in-theory (disable g1-algebra-rules))))

;; T2 (A.5.7.4): Bv c + D r3_hat + dot(H_J, m_hats) = Bv c' + D r3_hat' + dot(H_J, m_hats')
;; gives Bv + dot(H_J, m) = D r3 with m the extracted m_k, r3 = (r3_hat' - r3_hat) / (c - c').
(defthm-m-lincomb cd10-t2-difference
  :instance g1
  :hyps ((mm-g1p bv) (mm-g1p d) (mm-g1p x1) (mm-g1p x2)
         (integerp c) (integerp c2) (integerp r3-hat) (integerp r3-hat2))
  :given (((mm-g1-add (mm-g1-add (mm-g1-mul bv c) (mm-g1-mul d r3-hat)) x1)
           (mm-g1-add (mm-g1-add (mm-g1-mul bv c2) (mm-g1-mul d r3-hat2)) x2)
           1))
  :concl ((mm-g1-mul bv (- c c2))
          (mm-g1-add (mm-g1-mul d (- r3-hat2 r3-hat))
                     (mm-g1-neg (mm-g1-add x1 (mm-g1-neg x2))))))

(defthm cd10-t2-extract
  (implies (and (mm-g1p bv) (mm-g1p d) (g1-p-listp hj)
                (integer-listp m-hats) (integer-listp m-hats2)
                (<= (len hj) (len m-hats)) (<= (len hj) (len m-hats2))
                (integerp c) (integerp c2) (integerp r3-hat) (integerp r3-hat2)
                (not (equal (mod (- c c2) *mm-r*) 0))
                (equal (mm-g1-add (mm-g1-add (mm-g1-mul bv c) (mm-g1-mul d r3-hat))
                                  (cd7-recompute-dot hj m-hats))
                       (mm-g1-add (mm-g1-add (mm-g1-mul bv c2) (mm-g1-mul d r3-hat2))
                                  (cd7-recompute-dot hj m-hats2))))
           (equal (mm-g1-add bv (cd7-recompute-dot hj (cd10-extract-scalars m-hats m-hats2 c c2)))
                  (mm-g1-mul d (cd10-extract-scalar r3-hat2 r3-hat c c2))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance cd10-t2-difference
                            (x1 (cd7-recompute-dot hj m-hats))
                            (x2 (cd7-recompute-dot hj m-hats2)))
                 (:instance g1-solve-smul
                            (p bv)
                            (d (- c c2))
                            (q (mm-g1-add (mm-g1-mul d (- r3-hat2 r3-hat))
                                          (mm-g1-neg
                                           (mm-g1-add (cd7-recompute-dot hj m-hats)
                                                      (mm-g1-neg
                                                       (cd7-recompute-dot hj m-hats2))))))))
           :in-theory (e/d (mm-inverse-is-zr-inv) (g1-algebra-rules)))))

;; ---------------------------------------------------------------------------------------------
;; The cases (r3 = 0, r1 = 0, neither)

(defthm-m-lincomb cd10-a-x-plus-e
  :instance g1
  :hyps ((mm-g1p a) (mm-g1p bb) (mm-g1p d) (integerp x) (integerp e) (integerp r1))
  :given (((mm-g1-mul a x) bb 1)
          (bb (mm-g1-add (mm-g1-mul d r1) (mm-g1-neg (mm-g1-mul a e))) 1))
  :concl ((mm-g1-mul a (+ x e)) (mm-g1-mul d r1)))

(defthm-m-lincomb cd10-a-star-x-plus-e
  :instance g1
  :hyps ((mm-g1p a) (mm-g1p d) (integerp x) (integerp e) (integerp r1) (integerp r3)
         (not (equal (mod r1 *mm-r*) 0)))
  :given (((mm-g1-mul a (+ x e)) (mm-g1-mul d r1) (mod (* r3 (mm-inverse r1)) *mm-r*)))
  :concl ((mm-g1-mul (mm-g1-mul a (mod (* r3 (mm-inverse r1)) *mm-r*)) (+ x e))
          (mm-g1-mul d r3)))

(defthm-m-lincomb cd10-a-star-identity
  :instance g1
  :hyps ((mm-g1p a) (integerp r1) (integerp r3)
         (not (equal (mod r1 *mm-r*) 0)))
  :given (((mm-g1-mul a (mod (* r3 (mm-inverse r1)) *mm-r*)) (mm-g1-identity) r1))
  :concl ((mm-g1-mul a r3) (mm-g1-identity)))

(encapsulate
  ()
  (local (include-book "arithmetic-5/top" :dir :system))
  (defthm cd10-mod-neg
    (implies (and (integerp x) (natp e) (posp p) (< e p)
                  (equal (mod (+ x e) p) 0))
             (equal e (mod (- x) p)))
    :rule-classes nil))

;; r3 = 0: B(mf) = D r3 is the identity.
(defthm cd10-case-r3-zero
  (implies (and (mm-g1p d) (integerp r3)
                (equal (mod r3 *mm-r*) 0))
           (equal (mm-g1-mul d r3) (mm-g1-identity)))
  :rule-classes nil
  :hints (("Goal" :in-theory (e/d nil (g1-algebra-rules g1-lc-meta-correct)
                                  (g1-smul-equal-id)))))

;; r1 = 0: A (x + e) = D r1 is the identity, A is not, so e = -x mod r.
(defthm cd10-case-r1-zero
  (implies (and (mm-g1p a) (mm-g1p d)
                (not (equal a (mm-g1-identity)))
                (integerp x) (natp e) (< e *mm-r*) (integerp r1)
                (equal (mm-g1-mul a (+ x e)) (mm-g1-mul d r1))
                (equal (mod r1 *mm-r*) 0))
           (equal e (mod (- x) *mm-r*)))
  :rule-classes nil
  :hints (("Goal" :use ((:instance cd10-mod-neg (p *mm-r*))
                        (:instance g1-smul-equal-id (p d) (s r1))
                        (:instance g1-smul-equal-id (p a) (s (+ x e))))
           :in-theory (e/d nil (g1-algebra-rules g1-lc-meta-correct)))))

;; r1, r3 != 0: A* = A (r3 / r1) is not the identity and A* (x + e) = D r3 = B(mf), so
;; CoreVerify's equation holds for (A*, e) with W = BP2 x.
(defthm cd10-case-general
  (implies (and (mm-g1p a) (mm-g1p d)
                (not (equal a (mm-g1-identity)))
                (integerp x) (integerp e) (integerp r1) (integerp r3)
                (equal (mm-g1-mul a (+ x e)) (mm-g1-mul d r1))
                (not (equal (mod r1 *mm-r*) 0))
                (not (equal (mod r3 *mm-r*) 0)))
           (let ((a* (mm-g1-mul a (mod (* r3 (mm-inverse r1)) *mm-r*))))
             (and (not (equal a* (mm-g1-identity)))
                  (equal (mm-gt-mul (mm-pairing a* (mm-g2-mul (mm-g2-bp2) x))
                                    (mm-pairing (mm-g1-sub (mm-g1-mul a* e) (mm-g1-mul d r3))
                                                (mm-g2-bp2)))
                         (mm-gt-identity)))))
  :rule-classes nil
  :hints (("Goal" :use (cd10-a-star-x-plus-e
                        cd10-a-star-identity
                        (:instance g1-smul-equal-id (p a) (s r3))
                        (:instance core-equation-of-extracted
                                   (a (mm-g1-mul a (mod (* r3 (mm-inverse r1)) *mm-r*)))
                                   (b (mm-g1-mul d r3))))
           :in-theory (e/d nil (g1-algebra-rules g1-lc-meta-correct)))))

;; From A_bar x = B_bar (the pairing check), B_bar = D r1 - A_bar e (T1) and B = D r3 (T2), with
;; A_bar != Identity_G1: (i) or (ii) or (iii).
(defthm cd10-cases
  (implies (and (mm-g1p a) (mm-g1p bb) (mm-g1p d) (mm-g1p bm)
                (not (equal a (mm-g1-identity)))
                (integerp x) (natp e) (< e *mm-r*) (integerp r1) (integerp r3)
                (equal (mm-g1-mul a x) bb)
                (equal bb (mm-g1-add (mm-g1-mul d r1) (mm-g1-neg (mm-g1-mul a e))))
                (equal bm (mm-g1-mul d r3)))
           (let ((a* (mm-g1-mul a (mod (* r3 (mm-inverse r1)) *mm-r*))))
             (or (and (not (equal a* (mm-g1-identity)))
                      (equal (mm-gt-mul (mm-pairing a* (mm-g2-mul (mm-g2-bp2) x))
                                        (mm-pairing (mm-g1-sub (mm-g1-mul a* e) bm)
                                                    (mm-g2-bp2)))
                             (mm-gt-identity)))
                 (equal e (mod (- x) *mm-r*))
                 (equal bm (mm-g1-identity)))))
  :rule-classes nil
  :hints (("Goal"
           :use (cd10-a-x-plus-e cd10-case-r3-zero cd10-case-r1-zero cd10-case-general)
           :in-theory (union-theories (theory 'minimal-theory) '(natp)))))
;; =============================================================================================
;; 2. Scalars and indexes
;; =============================================================================================

;; ---------------------------------------------------------------------------------------------
;; Scalars

(encapsulate
  ()
  (local (include-book "arithmetic-5/top" :dir :system))

  (defthm cd10-extract-scalar-range
    (implies (and (integerp x) (integerp x2))
             (and (natp (cd10-extract-scalar x x2 c c2))
                  (< (cd10-extract-scalar x x2 c c2) *mm-r*)))
    :rule-classes ((:rewrite) (:type-prescription :corollary
                                (implies (and (integerp x) (integerp x2))
                                         (natp (cd10-extract-scalar x x2 c c2))))
                   (:linear :corollary
                            (implies (and (integerp x) (integerp x2))
                                     (< (cd10-extract-scalar x x2 c c2) *mm-r*)))))

  (defthm cd10-challenge-difference-nonzero
    (implies (and (natp c) (< c *mm-r*) (natp c2) (< c2 *mm-r*)
                  (not (equal c c2)))
             (not (equal (mod (- c c2) *mm-r*) 0)))))

(local (in-theory (disable cd10-extract-scalar)))

(defthm cd10-integer-listp-when-valid-scalars
  (implies (and (valid-scalars x) (true-listp x))
           (integer-listp x)))

(defthm cd10-proof-tuple-scalars
  (implies (valid-proof-tuple pr)
           (and (integerp (nth 3 pr)) (integerp (nth 4 pr)) (integerp (nth 5 pr))
                (integer-listp (nth 6 pr)) (integer-listp (nth 9 pr))
                (natp (nth 10 pr)) (< (nth 10 pr) *mm-r*)))
  :rule-classes ((:forward-chaining :trigger-terms ((valid-proof-tuple pr))))
  :hints (("Goal" :in-theory (enable valid-proof-tuple))))
;; ---------------------------------------------------------------------------------------------
;; Indexes

(defun cd10-c-tildes-ind (b ci cs sh)
  (if (or (zp b) (endp ci))
      (list b ci cs sh)
    (cd10-c-tildes-ind (- b 1) (cdr ci) (cdr cs) (cdr sh))))

(defthm cd10-nth-of-c-tildes
  (implies (and (natp b) (< b (len ci)))
           (equal (nth b (cd7-recompute-c-tildes ci cs sh j mh c y0 y1))
                  (mm-g1-add (mm-g1-add (mm-g1-mul y0 (nth (cd7-position j (nth b ci)) mh))
                                        (mm-g1-mul y1 (nth b sh)))
                             (mm-g1-neg (mm-g1-mul (nth b cs) c)))))
  :hints (("Goal" :induct (cd10-c-tildes-ind b ci cs sh))))

(defthm cd10-not-member-when-disjoint
  (implies (and (mm-disjoint d ci)
                (member-equal x ci))
           (not (member-equal x d)))
  :hints (("Goal" :in-theory (enable mm-disjoint))))

(defthm cd10-member-of-nth
  (implies (and (natp k) (< k (len i)))
       (member-equal (nth k i) i)))

(defthm cd10-select-full-scalars-disclosed
  (implies (and (mm-valid-indexes-loop d l)
                (natp l))
           (equal (mm-select (cd10-full-scalars ds d m l) d)
                  (take (len d) ds)))
  :hints (("Goal" :use ((:functional-instance
                         acl2::equal-by-nths
                         (acl2::equal-by-nths-hyp
                          (lambda () (and (mm-valid-indexes-loop d l) (natp l))))
                         (acl2::equal-by-nths-lhs
                          (lambda () (mm-select (cd10-full-scalars ds d m l) d)))
                         (acl2::equal-by-nths-rhs
                          (lambda () (take (len d) ds))))))))

(defthm cd10-select-full-scalars-undisclosed
  (implies (natp l)
           (equal (mm-select (cd10-full-scalars ds d m l) (mm-complement d l))
                  (take (len (mm-complement d l)) m)))
  :hints (("Goal" :use ((:functional-instance
                         acl2::equal-by-nths
                         (acl2::equal-by-nths-hyp
                          (lambda () (natp l)))
                         (acl2::equal-by-nths-lhs
                          (lambda () (mm-select (cd10-full-scalars ds d m l) (mm-complement d l))))
                         (acl2::equal-by-nths-rhs
                          (lambda () (take (len (mm-complement d l)) m)))))
           :in-theory (disable mm-complement))))

;; B on mf = Bv + dot(select(H, J), m)
(defthm cd10-dot-of-full-scalars
  (implies (and (mm-valid-indexes d (len h)))
           (equal (cd7-recompute-dot h (cd10-full-scalars ds d m (len h)))
                  (mm-g1-add (cd7-recompute-dot (mm-select h d) ds)
                             (cd7-recompute-dot (mm-select h (mm-complement d (len h))) m))))
  :hints (("Goal" :use ((:instance g1-dot-split-valid-indexes
                                   (m (cd10-full-scalars ds d m (len h)))))
           :in-theory (e/d (mm-valid-indexes) (mm-complement)))))
;; =============================================================================================
;; 3. From equal Recompute values of two parsed proofs (A.5.7.4) to the conclusions
;; =============================================================================================

;; The fields of a parsed proof (A.6.2.4.5, valid_proof_tuple).
(defthm cd10-proof-tuple-facts
  (implies (valid-proof-tuple pr)
           (and (mm-g1p (nth 0 pr)) (mm-g1p (nth 1 pr)) (mm-g1p (nth 2 pr))
                (not (equal (nth 0 pr) (mm-g1-identity)))
                (integerp (nth 3 pr)) (integerp (nth 4 pr)) (integerp (nth 5 pr))
                (integer-listp (nth 6 pr)) (integer-listp (nth 9 pr))
                (natp (nth 10 pr)) (< (nth 10 pr) *mm-r*)
                (mm-in-g1 (nth 8 pr))
                (equal (len (nth 9 pr)) (nth 7 pr))
                (equal (len (nth 8 pr)) (nth 7 pr))))
  :rule-classes nil
  :hints (("Goal" :use (cd7-valid-proof-tuple-facts cd10-proof-tuple-scalars)
           :in-theory (e/d (in-g1-is-mm) (cd7-valid-proof-tuple-facts cd10-proof-tuple-scalars
                                          valid-proof-tuple)))))

;; Recompute (A.5.7.4), its three values.
(defthm cd10-recompute-values
  (let ((l (+ (len d) (len (nth 6 pr)))))
    (and (equal (car (cd7-recompute p1 q1 h y0 y1 domain ds d ci pr))
                (mm-g1-add (mm-g1-add (mm-g1-mul (nth 1 pr) (nth 10 pr))
                                      (mm-g1-mul (nth 0 pr) (nth 3 pr)))
                           (mm-g1-mul (nth 2 pr) (nth 4 pr))))
         (equal (nth 1 (cd7-recompute p1 q1 h y0 y1 domain ds d ci pr))
                (mm-g1-add (mm-g1-add (mm-g1-mul (mm-g1-add (mm-g1-add p1 (mm-g1-mul q1 domain))
                                                            (cd7-recompute-dot (mm-select h d) ds))
                                                 (nth 10 pr))
                                      (mm-g1-mul (nth 2 pr) (nth 5 pr)))
                           (cd7-recompute-dot (mm-select h (mm-complement d l)) (nth 6 pr))))
         (equal (nth 2 (cd7-recompute p1 q1 h y0 y1 domain ds d ci pr))
                (cd7-recompute-c-tildes ci (nth 8 pr) (nth 9 pr) (mm-complement d l) (nth 6 pr)
                                        (nth 10 pr) y0 y1))))
  :rule-classes nil
  :hints (("Goal" :in-theory '(cd7-recompute car-cons cdr-cons nth-0-cons nth-add1
                               (:e zp) (:e nfix) (:e binary-+)))))

(defthm cd10-parsed-t1
  (implies (and (valid-proof-tuple pr) (valid-proof-tuple pr2)
                (equal (nth 0 pr2) (nth 0 pr)) (equal (nth 1 pr2) (nth 1 pr))
                (equal (nth 2 pr2) (nth 2 pr))
                (equal (car (cd7-recompute p1 q1 h y0 y1 domain ds d ci pr))
                       (car (cd7-recompute p1 q1 h y0 y1 domain ds d ci pr2)))
                (not (equal (nth 10 pr) (nth 10 pr2))))
           (equal (nth 1 pr)
                  (mm-g1-add (mm-g1-mul (nth 2 pr) (cd10-extract-r1 pr pr2))
                             (mm-g1-neg (mm-g1-mul (nth 0 pr) (cd10-extract-e pr pr2))))))
  :rule-classes nil
  :hints (("Goal" :use (cd10-proof-tuple-facts
                        (:instance cd10-proof-tuple-facts (pr pr2))
                        cd10-recompute-values
                        (:instance cd10-recompute-values (pr pr2))
                        (:instance cd10-t1-extract
                                   (a-bar (nth 0 pr)) (b-bar (nth 1 pr)) (d (nth 2 pr))
                                   (c (nth 10 pr)) (c2 (nth 10 pr2))
                                   (e-hat (nth 3 pr)) (e-hat2 (nth 3 pr2))
                                   (r1-hat (nth 4 pr)) (r1-hat2 (nth 4 pr2)))
                        (:instance cd10-challenge-difference-nonzero
                                   (c (nth 10 pr)) (c2 (nth 10 pr2))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(cd10-extract-e cd10-extract-r1 natp)))))
(defthm cd10-nth-of-equal
  (implies (equal x y)
           (equal (nth n x) (nth n y)))
  :rule-classes nil)

;; R + (L - R) = L
(defthm cd10-len-sum
  (implies (and (equal u (- l r)) (acl2-numberp l) (acl2-numberp r))
           (equal (+ r u) l))
  :rule-classes nil)

(defthm cd10-assoc
  (implies (and (mm-g1p a) (mm-g1p x) (mm-g1p y))
           (equal (mm-g1-add a (mm-g1-add x y))
                  (mm-g1-add (mm-g1-add a x) y)))
  :rule-classes nil
  :hints (("Goal" :use (:instance curve-g1-add-assoc (p a) (q x) (z y)))))

;; T2: B on mf is D r3.
(defthm cd10-parsed-t2
  (implies (and (valid-proof-tuple pr) (valid-proof-tuple pr2)
                (equal (nth 2 pr2) (nth 2 pr))
                (equal (nth 1 (cd7-recompute p1 q1 h y0 y1 domain ds d ci pr))
                       (nth 1 (cd7-recompute p1 q1 h y0 y1 domain ds d ci pr2)))
                (not (equal (nth 10 pr) (nth 10 pr2)))
                (natp l) (mm-valid-indexes d l)
                (equal (len (nth 6 pr)) (- l (len d))) (equal (len (nth 6 pr2)) (- l (len d)))
                (mm-g1p p1) (mm-g1p q1) (integerp domain) (mm-in-g1 h) (equal (len h) l))
           (equal (mm-g1-add (mm-g1-add p1 (mm-g1-mul q1 domain))
                             (cd7-recompute-dot
                              h (cd10-full-scalars ds d (cd10-extract-m pr pr2) l)))
                  (mm-g1-mul (nth 2 pr) (cd10-extract-r3 pr pr2))))
  :rule-classes nil
  :hints (("Goal" :use (cd10-proof-tuple-facts
                        (:instance cd10-proof-tuple-facts (pr pr2))
                        cd10-recompute-values
                        (:instance cd10-recompute-values (pr pr2))
                        (:instance cd10-len-sum (u (len (nth 6 pr))) (r (len d)))
                        (:instance cd10-len-sum (u (len (nth 6 pr2))) (r (len d)))
                        (:instance cd10-t2-extract
                                   (bv (mm-g1-add (mm-g1-add p1 (mm-g1-mul q1 domain))
                                                  (cd7-recompute-dot (mm-select h d) ds)))
                                   (d (nth 2 pr))
                                   (hj (mm-select h (mm-complement d l)))
                                   (m-hats (nth 6 pr)) (m-hats2 (nth 6 pr2))
                                   (c (nth 10 pr)) (c2 (nth 10 pr2))
                                   (r3-hat (nth 5 pr)) (r3-hat2 (nth 5 pr2)))
                        (:instance cd10-challenge-difference-nonzero
                                   (c (nth 10 pr)) (c2 (nth 10 pr2)))
                        (:instance cd10-dot-of-full-scalars (m (cd10-extract-m pr pr2)))
                        (:instance cd10-assoc
                                   (a (mm-g1-add p1 (mm-g1-mul q1 domain)))
                                   (x (cd7-recompute-dot (mm-select h d) ds))
                                   (y (cd7-recompute-dot (mm-select h (mm-complement d l))
                                                         (cd10-extract-m pr pr2))))
                        (:instance cd7-len-complement (d d) (l l))
                        (:instance mm-in-g1-of-mm-select (i (mm-complement d l)))
                        (:instance m-index-listp-of-mm-complement (l l)))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(cd10-extract-m cd10-extract-r3 natp mm-valid-indexes
                                        g1-p-listp-is-mm-in-g1 mm-len-of-select
                                        g1-pointp-of-cd7-recompute-dot
                                        curve-g1p-of-add curve-g1p-of-mul
                                        (:type-prescription len))))))
;; C_tildes: commitment b opens to mf at its index.
(defthm cd10-parsed-commitment
  (let ((k (cd7-position (mm-complement d l) (nth b ci))))
    (implies (and (valid-proof-tuple pr) (valid-proof-tuple pr2)
                  (equal (nth 8 pr2) (nth 8 pr))
                  (equal (nth 2 (cd7-recompute p1 q1 h y0 y1 domain ds d ci pr))
                         (nth 2 (cd7-recompute p1 q1 h y0 y1 domain ds d ci pr2)))
                  (not (equal (nth 10 pr) (nth 10 pr2)))
                  (natp l) (mm-valid-indexes d l) (mm-valid-indexes ci l) (mm-disjoint d ci)
                  (equal (len (nth 6 pr)) (- l (len d))) (equal (len (nth 6 pr2)) (- l (len d)))
                  (equal (nth 7 pr) (len ci))
                  (mm-g1p y0) (mm-g1p y1)
                  (natp b) (< b (len ci)))
             (and (equal (nth b (nth 8 pr))
                         (mm-g1-add (mm-g1-mul y0 (cd10-extract-scalar (nth k (nth 6 pr))
                                                                       (nth k (nth 6 pr2))
                                                                       (nth 10 pr) (nth 10 pr2)))
                                    (mm-g1-mul y1 (cd10-extract-scalar (nth b (nth 9 pr))
                                                                       (nth b (nth 9 pr2))
                                                                       (nth 10 pr) (nth 10 pr2)))))
                  (< k (len (nth 6 pr))))))
  :rule-classes nil
  :hints (("Goal" :use (cd10-proof-tuple-facts
                        (:instance cd10-proof-tuple-facts (pr pr2))
                        cd10-recompute-values
                        (:instance cd10-recompute-values (pr pr2))
                        (:instance cd10-len-sum (u (len (nth 6 pr))) (r (len d)))
                        (:instance cd10-len-sum (u (len (nth 6 pr2))) (r (len d)))
                        (:instance cd10-nth-of-equal (n b)
                                   (x (nth 2 (cd7-recompute p1 q1 h y0 y1 domain ds d ci pr)))
                                   (y (nth 2 (cd7-recompute p1 q1 h y0 y1 domain ds d ci pr2))))
                        (:instance cd10-nth-of-equal (n b) (x (nth 8 pr2)) (y (nth 8 pr)))
                        (:instance cd10-nth-of-c-tildes
                                   (cs (nth 8 pr)) (sh (nth 9 pr)) (j (mm-complement d l))
                                   (mh (nth 6 pr)) (c (nth 10 pr)))
                        (:instance cd10-nth-of-c-tildes
                                   (cs (nth 8 pr2)) (sh (nth 9 pr2)) (j (mm-complement d l))
                                   (mh (nth 6 pr2)) (c (nth 10 pr2)))
                        (:instance cd10-c-tilde-extract
                                   (cb (nth b (nth 8 pr)))
                                   (c (nth 10 pr)) (c2 (nth 10 pr2))
                                   (m-hat (nth (cd7-position (mm-complement d l) (nth b ci))
                                               (nth 6 pr)))
                                   (m-hat2 (nth (cd7-position (mm-complement d l) (nth b ci))
                                                (nth 6 pr2)))
                                   (s-hat (nth b (nth 9 pr))) (s-hat2 (nth b (nth 9 pr2))))
                        (:instance cd10-challenge-difference-nonzero
                                   (c (nth 10 pr)) (c2 (nth 10 pr2)))
                        (:instance cd7-position-of-committed-index
                                   (disclosed-indexes d) (commitment-indexes ci))
                        (:instance cd7-len-complement (d d) (l l))
                        (:instance mm-g1p-of-nth-when-mm-in-g1 (h (nth 8 pr)) (k b))
                        (:instance integerp-of-nth-when-integer-listp (m (nth 9 pr)) (k b))
                        (:instance integerp-of-nth-when-integer-listp (m (nth 9 pr2)) (k b))
                        (:instance integerp-of-nth-when-integer-listp (m (nth 6 pr))
                                   (k (cd7-position (mm-complement d l) (nth b ci))))
                        (:instance integerp-of-nth-when-integer-listp (m (nth 6 pr2))
                                   (k (cd7-position (mm-complement d l) (nth b ci)))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(natp mm-valid-indexes (:type-prescription len)
                                        (:type-prescription cd7-position))))))
(defthm cd10-parsed-commitments-open
  (implies (and (valid-proof-tuple pr) (valid-proof-tuple pr2)
                (equal (nth 8 pr2) (nth 8 pr))
                (equal (nth 2 (cd7-recompute p1 q1 h y0 y1 domain ds d ci pr))
                       (nth 2 (cd7-recompute p1 q1 h y0 y1 domain ds d ci pr2)))
                (not (equal (nth 10 pr) (nth 10 pr2)))
                (natp l) (mm-valid-indexes d l) (mm-valid-indexes ci l) (mm-disjoint d ci)
                (equal (len (nth 6 pr)) (- l (len d))) (equal (len (nth 6 pr2)) (- l (len d)))
                (equal (nth 7 pr) (len ci))
                (mm-g1p y0) (mm-g1p y1)
                (natp b) (< b (len ci)))
           (equal (nth b (nth 8 pr))
                  (mm-g1-add (mm-g1-mul y0 (nth (nth b ci)
                                                (cd10-full-scalars ds d (cd10-extract-m pr pr2) l)))
                             (mm-g1-mul y1 (nth b (cd10-extract-s pr pr2))))))
  :rule-classes nil
  :hints (("Goal" :use (cd10-parsed-commitment
                        cd10-proof-tuple-facts
                        (:instance mm-valid-indexes-loop-nth (idx ci))
                        (:instance cd10-member-of-nth (k b) (i ci))
                        (:instance cd10-not-member-when-disjoint (x (nth b ci))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(natp mm-valid-indexes (:type-prescription len)
                                        (:type-prescription cd7-position)
                                        cd10-extract-m cd10-extract-s
                                        cd10-nth-of-full-scalars cd10-nth-of-extract-scalars)))))
;; The hypotheses of cd10-cases for the parsed proofs.
(defthm cd10-parsed-case-inputs
  (let* ((mf (cd10-full-scalars ds d (cd10-extract-m pr pr2) l))
         (b-mf (mm-g1-add (mm-g1-add p1 (mm-g1-mul q1 domain)) (cd7-recompute-dot h mf))))
    (implies (and (valid-proof-tuple pr) (valid-proof-tuple pr2)
                  (equal (nth 0 pr2) (nth 0 pr)) (equal (nth 1 pr2) (nth 1 pr))
                  (equal (nth 2 pr2) (nth 2 pr))
                  (equal (car (cd7-recompute p1 q1 h y0 y1 domain ds d ci pr))
                         (car (cd7-recompute p1 q1 h y0 y1 domain ds d ci pr2)))
                  (equal (nth 1 (cd7-recompute p1 q1 h y0 y1 domain ds d ci pr))
                         (nth 1 (cd7-recompute p1 q1 h y0 y1 domain ds d ci pr2)))
                  (not (equal (nth 10 pr) (nth 10 pr2)))
                  (natp l) (mm-valid-indexes d l)
                  (equal (len (nth 6 pr)) (- l (len d))) (equal (len (nth 6 pr2)) (- l (len d)))
                  (mm-g1p p1) (mm-g1p q1) (integerp domain) (mm-in-g1 h) (equal (len h) l)
                  (cd7-pairing-ok (nth 0 pr) (nth 1 pr) (mm-g2-mul (mm-g2-bp2) x))
                  (integerp x))
             (and (mm-g1p (nth 0 pr)) (mm-g1p (nth 1 pr)) (mm-g1p (nth 2 pr)) (mm-g1p b-mf)
                  (not (equal (nth 0 pr) (mm-g1-identity)))
                  (equal (mm-g1-mul (nth 0 pr) x) (nth 1 pr))
                  (equal (nth 1 pr)
                         (mm-g1-add (mm-g1-mul (nth 2 pr) (cd10-extract-r1 pr pr2))
                                    (mm-g1-neg (mm-g1-mul (nth 0 pr) (cd10-extract-e pr pr2)))))
                  (equal b-mf (mm-g1-mul (nth 2 pr) (cd10-extract-r3 pr pr2))))))
  :rule-classes nil
  :hints (("Goal" :use (cd10-parsed-t1
                        cd10-parsed-t2
                        cd10-proof-tuple-facts
                        (:instance cd7-pairing-ok-extract (a-bar (nth 0 pr)) (b-bar (nth 1 pr))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(curve-g1p-of-add curve-g1p-of-mul
                                        g1-pointp-of-cd7-recompute-dot)))))

(defthm cd10-extract-ranges
  (implies (and (valid-proof-tuple pr) (valid-proof-tuple pr2))
           (and (natp (cd10-extract-e pr pr2)) (< (cd10-extract-e pr pr2) *mm-r*)
                (integerp (cd10-extract-r1 pr pr2)) (integerp (cd10-extract-r3 pr pr2))))
  :rule-classes nil
  :hints (("Goal" :use (cd10-proof-tuple-facts (:instance cd10-proof-tuple-facts (pr pr2)))
           :in-theory (disable valid-proof-tuple))))

(defthm cd10-parsed-cases
  (let* ((mf (cd10-full-scalars ds d (cd10-extract-m pr pr2) l))
         (b-mf (mm-g1-add (mm-g1-add p1 (mm-g1-mul q1 domain)) (cd7-recompute-dot h mf)))
         (e (cd10-extract-e pr pr2))
         (a* (cd10-extract-a pr pr2)))
    (implies (and (valid-proof-tuple pr) (valid-proof-tuple pr2)
                  (equal (nth 0 pr2) (nth 0 pr)) (equal (nth 1 pr2) (nth 1 pr))
                  (equal (nth 2 pr2) (nth 2 pr))
                  (equal (car (cd7-recompute p1 q1 h y0 y1 domain ds d ci pr))
                         (car (cd7-recompute p1 q1 h y0 y1 domain ds d ci pr2)))
                  (equal (nth 1 (cd7-recompute p1 q1 h y0 y1 domain ds d ci pr))
                         (nth 1 (cd7-recompute p1 q1 h y0 y1 domain ds d ci pr2)))
                  (not (equal (nth 10 pr) (nth 10 pr2)))
                  (natp l) (mm-valid-indexes d l)
                  (equal (len (nth 6 pr)) (- l (len d))) (equal (len (nth 6 pr2)) (- l (len d)))
                  (mm-g1p p1) (mm-g1p q1) (integerp domain) (mm-in-g1 h) (equal (len h) l)
                  (cd7-pairing-ok (nth 0 pr) (nth 1 pr) w)
                  (integerp x)
                  (equal w (mm-g2-mul (mm-g2-bp2) x)))
             (or (and (not (equal a* (mm-g1-identity)))
                      (equal (mm-gt-mul (mm-pairing a* w)
                                        (mm-pairing (mm-g1-sub (mm-g1-mul a* e) b-mf)
                                                    (mm-g2-bp2)))
                             (mm-gt-identity)))
                 (equal e (mod (- x) *mm-r*))
                 (equal b-mf (mm-g1-identity)))))
  :rule-classes nil
  :hints (("Goal" :use (cd10-parsed-case-inputs
                        cd10-extract-ranges
                        (:instance cd10-cases
                                   (a (nth 0 pr)) (bb (nth 1 pr)) (d (nth 2 pr))
                                   (bm (mm-g1-add (mm-g1-add p1 (mm-g1-mul q1 domain))
                                                  (cd7-recompute-dot
                                                   h (cd10-full-scalars ds d (cd10-extract-m pr pr2)
                                                                        l))))
                                   (e (cd10-extract-e pr pr2))
                                   (r1 (cd10-extract-r1 pr pr2))
                                   (r3 (cd10-extract-r3 pr pr2))))
           :in-theory (union-theories (theory 'minimal-theory) '(natp cd10-extract-a)))))
;; =============================================================================================
;; 4. The verifier's values (A.5.5.5, A.5.6.5, A.5.7.4)
;; =============================================================================================

(defthm cd10-mm-in-g1-of-take
  (implies (and (mm-in-g1 x) (<= (nfix n) (len x)))
           (mm-in-g1 (take n x))))

;; valid_generators(generators, L): Q_1 = generators[0] and msg_generators = generators[1..L]
;; are points, L of them.
(defthm cd10-generators-facts
  (implies (and (mm-valid-generators gens l) (natp l))
           (and (mm-g1p (nth 0 gens))
                (mm-in-g1 (mm-slice gens 1 l))
                (equal (len (mm-slice gens 1 l)) l)))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable mm-valid-generators))))

;; commitment_generators(api_id) (A.6.1.1): Y_0, Y_1 are points when it succeeds.
(defthm cd10-commitment-generators-facts
  (implies (not (mm-failp (mm-commitment-generators api-id)))
           (and (mm-g1p (nth 0 (mm-commitment-generators api-id)))
                (mm-g1p (nth 1 (mm-commitment-generators api-id)))))
  :rule-classes nil
  :hints (("Goal" :use (:instance cd7-create-generators-valid
                                  (l 1) (api-id (append (mm-ascii "COM_DIS_") api-id)))
           :in-theory (e/d (mm-valid-generators mm-commitment-generators)
                           (mm-create-generators
                            (:e mm-create-generators))))))
;; The values ProofVerify computes, as cd7-proof-verify-accepts names them.
(defmacro cd10-verifier-values (&rest body)
  `(let* ((l (len message-disclosures))
          (indexes (mm-disclosure-indexes message-disclosures l))
          (d (car indexes))
          (ci (cadr indexes))
          (ds (mm-messages-to-scalars disclosed-messages (mm-select message-types d)
                                      *mm-api-id*))
          (pr (octets-to-proof proof))
          (gens (mm-create-generators (+ l 1) *mm-api-id*))
          (q1 (nth 0 gens))
          (h (mm-slice gens 1 l))
          (domain (mm-calculate-domain pk q1 h header *mm-api-id*))
          (cg (mm-commitment-generators *mm-api-id*))
          (y0 (nth 0 cg))
          (y1 (nth 1 cg))
          (rec (cd7-recompute (mm-g1-p1) q1 h y0 y1 domain ds d ci pr)))
     (declare (ignorable l indexes d ci ds pr gens q1 h domain cg y0 y1 rec))
     ,@body))


;; ProofVerifyInit after its checks (cd7-proof-verify-init-value) with L = R + U given.
(defthm cd10-proof-verify-init-value
  (implies (and (valid-proof-tuple pr)
                (natp l)
                (equal (len (nth 6 pr)) (- l (len d)))
                (mm-valid-generators gens l)
                (mm-valid-indexes d l)
                (mm-valid-indexes ci l)
                (mm-disjoint d ci)
                (equal (len ds) (len d))
                (mm-valid-message-vector ds)
                (equal (len ci) (nth 7 pr)))
           (equal (cd7-proof-verify-init pk pr gens header ds d ci api-id)
                  (let* ((q1 (nth 0 gens))
                         (h (mm-slice gens 1 l))
                         (domain (mm-calculate-domain pk q1 h header api-id))
                         (cg (mm-commitment-generators api-id)))
                    (cond ((mm-failp domain) domain)
                          ((mm-failp cg) cg)
                          (t (let ((rec (cd7-recompute (mm-g1-p1) q1 h (nth 0 cg) (nth 1 cg)
                                                       domain ds d ci pr)))
                               (list (nth 0 pr) (nth 1 pr) (nth 2 pr) (nth 0 rec) (nth 1 rec)
                                     domain (nth 2 rec))))))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance cd7-proof-verify-init-value
                                   (generators gens) (disclosed-messages ds)
                                   (disclosed-indexes d) (commitment-indexes ci))
                        (:instance mm-valid-indexes-len (idx d)))
           :in-theory (disable cd7-proof-verify-init-value mm-valid-indexes-len
                               mm-calculate-domain mm-commitment-generators
                               (:e mm-commitment-generators) cd7-recompute
                               valid-proof-tuple mm-valid-generators mm-valid-indexes
                               mm-valid-message-vector mm-slice mm-slice-1 nth))))

;; Under ProofVerify's checks: the facts section 3 needs, and init_res (cd10-init-res) is
;; (A_bar, B_bar, D, T1, T2, domain, C_tildes) with (T1, T2, C_tildes) = cd7-recompute(...).
(defthm cd10-verifier-facts
  (cd10-verifier-values
   (implies (cd7-verify-checks pk proof header ph disclosed-messages commitments message-types
                               message-disclosures)
            (and (valid-proof-tuple pr)
                 (natp l) (mm-valid-indexes d l) (mm-valid-indexes ci l) (mm-disjoint d ci)
                 (equal (len (nth 6 pr)) (- l (len d)))
                 (equal (nth 7 pr) (len ci))
                 (equal (nth 8 pr) commitments)
                 (mm-g1p q1) (mm-in-g1 h) (equal (len h) l)
                 (integerp domain)
                 (mm-g1p y0) (mm-g1p y1)
                 (equal (cd10-init-res pk proof header disclosed-messages message-types
                                       message-disclosures)
                        (list (nth 0 pr) (nth 1 pr) (nth 2 pr) (car rec) (nth 1 rec) domain
                              (nth 2 rec))))))
  :rule-classes nil
  :hints (("Goal" :do-not-induct t
           :use ((:instance mm-disclosure-indexes-valid (l (len message-disclosures)))
                 (:instance mm-disclosure-indexes-bound (l (len message-disclosures)))
                 (:instance cd5-decode-valid (s proof))
                 (:instance cd7-create-generators-valid
                            (l (len message-disclosures)) (api-id *mm-api-id*))
                 (:instance cd10-generators-facts
                            (gens (mm-create-generators (+ 1 (len message-disclosures))
                                                        *mm-api-id*))
                            (l (len message-disclosures)))
                 (:instance cd7-calculate-domain-profile
                            (q1 (nth 0 (mm-create-generators (+ 1 (len message-disclosures))
                                                             *mm-api-id*)))
                            (h-points (mm-slice (mm-create-generators
                                                 (+ 1 (len message-disclosures)) *mm-api-id*)
                                                1 (len message-disclosures))))
                 (:instance cd10-commitment-generators-facts (api-id *mm-api-id*))
                 (:instance mm-messages-to-scalars-shape
                            (messages disclosed-messages)
                            (message-types (mm-select message-types
                                                      (car (mm-disclosure-indexes
                                                            message-disclosures
                                                            (len message-disclosures)))))
                            (api-id *mm-api-id*))
                 (:instance cd10-proof-verify-init-value
                            (pr (octets-to-proof proof))
                            (l (len message-disclosures))
                            (gens (mm-create-generators (+ 1 (len message-disclosures))
                                                              *mm-api-id*))
                            (ds
                             (mm-messages-to-scalars disclosed-messages
                                                     (mm-select message-types
                                                                (car (mm-disclosure-indexes
                                                                      message-disclosures
                                                                      (len message-disclosures))))
                                                     *mm-api-id*))
                            (d (car (mm-disclosure-indexes
                                                     message-disclosures
                                                     (len message-disclosures))))
                            (ci (cadr (mm-disclosure-indexes
                                                       message-disclosures
                                                       (len message-disclosures))))
                            (api-id *mm-api-id*)))
           :in-theory (e/d (cd10-init-res)
                           (mm-disclosure-indexes mm-messages-to-scalars octets-to-proof
                            mm-octets-to-pubkey mm-create-generators mm-commitment-generators
                            (:e mm-commitment-generators) (:e mm-create-generators)
                            mm-calculate-domain cd7-recompute proof-challenge-octets
                            mm-hash-to-scalar valid-proof-tuple mm-valid-generators
                            mm-disclosure-indexes-valid mm-valid-indexes
                            mm-valid-message-vector mm-slice mm-slice-1 cd5-decode-count
                            cd7-core-proof-verify mm-messages-to-scalars-shape
                            mm-1-octets-to-pubkey-extra-rejections cd7-proof-verify-init
                            cd7-proof-verify-init-value cd5-decode-valid
                            mm-select mm-complement nth)))))
(defthm cd10-list7-equal
  (implies (equal (list a0 a1 a2 a3 a4 a5 a6) (list b0 b1 b2 b3 b4 b5 b6))
           (and (equal b0 a0) (equal b1 a1) (equal b2 a2) (equal a3 b3) (equal a4 b4)
                (equal a6 b6)))
  :rule-classes nil)

;; From the hypotheses of CD-10, the hypotheses of section 3.
(defthm cd10-two-proofs
  (let* ((l (len message-disclosures))
         (indexes (mm-disclosure-indexes message-disclosures l))
         (d (car indexes))
         (ci (cadr indexes))
         (ds (mm-messages-to-scalars disclosed-messages (mm-select message-types d)
                                     *mm-api-id*))
         (pr (octets-to-proof proof))
         (pr2 (octets-to-proof proof2))
         (gens (mm-create-generators (+ l 1) *mm-api-id*))
         (q1 (nth 0 gens))
         (h (mm-slice gens 1 l))
         (domain (mm-calculate-domain pk q1 h header *mm-api-id*))
         (cg (mm-commitment-generators *mm-api-id*))
         (y0 (nth 0 cg))
         (y1 (nth 1 cg))
         (rec (cd7-recompute (mm-g1-p1) q1 h y0 y1 domain ds d ci pr))
         (rec2 (cd7-recompute (mm-g1-p1) q1 h y0 y1 domain ds d ci pr2)))
    (implies (and (cd7-verify-checks pk proof header ph disclosed-messages commitments
                                     message-types message-disclosures)
                  (cd7-verify-checks pk proof2 header ph disclosed-messages commitments
                                     message-types message-disclosures)
                  (equal (cd10-init-res pk proof header disclosed-messages message-types
                                        message-disclosures)
                         (cd10-init-res pk proof2 header disclosed-messages message-types
                                        message-disclosures)))
             (and (valid-proof-tuple pr) (valid-proof-tuple pr2)
                  (equal (nth 0 pr2) (nth 0 pr)) (equal (nth 1 pr2) (nth 1 pr))
                  (equal (nth 2 pr2) (nth 2 pr))
                  (equal (nth 8 pr) commitments) (equal (nth 8 pr2) (nth 8 pr))
                  (equal (car rec) (car rec2))
                  (equal (nth 1 rec) (nth 1 rec2))
                  (equal (nth 2 rec) (nth 2 rec2))
                  (natp l) (mm-valid-indexes d l) (mm-valid-indexes ci l) (mm-disjoint d ci)
                  (equal (len (nth 6 pr)) (- l (len d)))
                  (equal (len (nth 6 pr2)) (- l (len d)))
                  (equal (nth 7 pr) (len ci))
                  (mm-g1p q1) (mm-in-g1 h) (equal (len h) l)
                  (integerp domain)
                  (mm-g1p y0) (mm-g1p y1))))
  :rule-classes nil
  :hints (("Goal" :use (cd10-verifier-facts
                        (:instance cd10-verifier-facts (proof proof2))
                        (:instance cd10-list7-equal
                                   (a0 (nth 0 (octets-to-proof proof)))
                                   (a1 (nth 1 (octets-to-proof proof)))
                                   (a2 (nth 2 (octets-to-proof proof)))
                                   (a3 (car (cd10-verifier-values rec)))
                                   (a4 (nth 1 (cd10-verifier-values rec)))
                                   (a5 (cd10-verifier-values domain))
                                   (a6 (nth 2 (cd10-verifier-values rec)))
                                   (b0 (nth 0 (octets-to-proof proof2)))
                                   (b1 (nth 1 (octets-to-proof proof2)))
                                   (b2 (nth 2 (octets-to-proof proof2)))
                                   (b3 (car (cd10-verifier-values
                                             (cd7-recompute (mm-g1-p1) q1 h y0 y1 domain ds d ci
                                                            (octets-to-proof proof2)))))
                                   (b4 (nth 1 (cd10-verifier-values
                                               (cd7-recompute (mm-g1-p1) q1 h y0 y1 domain ds d
                                                              ci (octets-to-proof proof2)))))
                                   (b5 (cd10-verifier-values domain))
                                   (b6 (nth 2 (cd10-verifier-values
                                               (cd7-recompute (mm-g1-p1) q1 h y0 y1 domain ds d
                                                              ci (octets-to-proof proof2)))))))
           :in-theory (theory 'minimal-theory))))

(defthm cd10-nth-0
  (equal (nth 0 x) (car x))
  :rule-classes nil)
