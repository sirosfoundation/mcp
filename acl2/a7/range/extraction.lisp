; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; RP-4: extraction with no wraparound, the special soundness of the range
; proof of Annex A clauses A.7.3.2 to A.7.3.4 (acl2/a7/range/model.lisp).
;
; In words: "Two proofs that pass all checks of range_proof_verify other than the
; comparison of the challenge, with the same digit commitments and first messages and different
; challenges, yield openings of every digit commitment to a bit and of C' to a value in [0, n],
; or the discrete logarithm of Y_0 to the base Y_1; with D = C' + Y_0 lo and hi < r, every other
; opening of D is the value lo + v in [lo, hi] or yields that discrete logarithm."
;
; Statement: let pi, pi' pass, for the same n (integer >= 1) and C',
; checks (1)-(4) of RP-2 (rp-checks-but-challenge), with the same digit commitments D_i, the same
; recomputed A_i and B_i, and challenges c != c'. With the extractor (b_i, s_i, t_i) =
; ((z_b,i - z'_b,i), (z_s,i - z'_s,i), (z_t,i - z'_t,i)) (c - c')^-1 mod r (rp-extract):
;  (1) every D_i = Y0 b_i + Y1 s_i and D_i = D_i b_i + Y1 t_i                (rp-openings-p);
;  (2) C' = Y0 sum beta_i b_i + Y1 sum beta_i s_i;
;  (3) either every b_i is 0 or 1, and then v = sum beta_i b_i (an integer) has 0 <= v <= n; or,
;      for the first i with b_i not in {0, 1}, Y1 x_i = Y0 with
;      x_i = (t_i - (1 - b_i) s_i) (b_i - b_i^2)^-1                       rp-4-extraction;
;  (4) no wraparound: if moreover C' = D - Y0 lo for a natural lo with lo + n < r, every b_i is
;      a bit, and D = Y0 m + Y1 s' for canonical m, s', then either m = lo + v, so
;      lo <= m <= lo + n, or Y1 x = Y0 with x = cd3-dlog(m, s', lo + v, sum beta_i s_i)
;                                                                         rp-4-no-wrap;
;  (0) with the challenge comparison too, for the same binding, the hypotheses force c = c'
;                                                                         rp-4-same-challenge.
; Non-vacuity (./honest.lisp): rp-4-witness, honest transcripts at two challenges satisfy every
; hypothesis and the extractor returns the honest digits and openings; rp-4-witness-both-bits
; instantiates it at n = 2, v = 1 (k = 2, digits (1 0): both bit values occur);
; rp-4-no-wrap-witness for (4); the core lemma rp-4-core holds for arbitrary points Y0, Y1 and
; rp-4-core-witness is unconditional.
; Statement helpers: rp-extract, rp-openings-p, rp-bits-of, rp-s-of, rp-wsum-b, rp-wsum-s, rp-v,
; rp-all-bits-p, rp-bit-dlog. Hypotheses: as stated, all checks of the procedure or the
; two-transcript form of special soundness. Assumptions: none in the theorem (G-1's group laws
; and prime order); assumption b) of A.9.3 rules out the computed logarithms, and assumption c)
; (Fiat-Shamir) turns special soundness into knowledge soundness (on paper). Y1 != Identity_G1
; is not needed.

(in-package "ETSI-CD")

(include-book "acceptance")
(include-book "../../cd10/lemmas")
(include-book "../../cd3/binding")

;; CoreSign's A (mm/core.lisp) folds P * inverse(u + v) into mm-bbs12-a; not wanted here.
(local (in-theory (disable mm-core-sign-a)))

;; ---------------------------------------------------------------------------------------------
;; Statement helpers

;; The extractor: per digit, the triple (b_i, s_i, t_i) of (z - z') (c - c')^-1 mod r
;; (cd10-extract-scalar, CD-10's division by c - c').
(defun rp-extract (c c2 zs zs2)
  (if (endp zs)
      nil
    (cons (list (cd10-extract-scalar (nth 0 (car zs)) (nth 0 (car zs2)) c c2)
                (cd10-extract-scalar (nth 1 (car zs)) (nth 1 (car zs2)) c c2)
                (cd10-extract-scalar (nth 2 (car zs)) (nth 2 (car zs2)) c c2))
          (rp-extract c c2 (cdr zs) (cdr zs2)))))

;; (1): every D_i = Y0 b_i + Y1 s_i and D_i = D_i b_i + Y1 t_i, (b_i s_i t_i) = w_i.
(defun rp-openings-p (ds w y0 y1)
  (if (endp ds)
      t
    (let ((d (car ds))
          (b (nth 0 (car w)))
          (s (nth 1 (car w)))
          (tt (nth 2 (car w))))
      (and (equal d (mm-g1-add (mm-g1-mul y0 b) (mm-g1-mul y1 s)))
           (equal d (mm-g1-add (mm-g1-mul d b) (mm-g1-mul y1 tt)))
           (rp-openings-p (cdr ds) (cdr w) y0 y1)))))

;; The digits b_i and the openings s_i of W.
(defun rp-bits-of (w)
  (if (endp w)
      nil
    (cons (nth 0 (car w)) (rp-bits-of (cdr w)))))

(defun rp-s-of (w)
  (if (endp w)
      nil
    (cons (nth 1 (car w)) (rp-s-of (cdr w)))))

;; sum beta_i b_i and sum beta_i s_i (integers; rp-weighted-sum, ./bases.lisp).
(defun rp-wsum-b (w bases) (rp-weighted-sum (rp-bits-of w) bases))
(defun rp-wsum-s (w bases) (rp-weighted-sum (rp-s-of w) bases))

;; v = sum beta_i b_i, the value the digits encode (an integer).
(defun rp-v (w bases) (rp-wsum-b w bases))

;; Every b_i is 0 or 1.
(defun rp-all-bits-p (w) (rp-bit-vector-p (rp-bits-of w)))

;; x_i = (t_i - (1 - b_i) s_i) (b_i - b_i^2)^-1 mod r for the first i with b_i not 0 or 1
;; (0 if there is none).
(defun rp-bit-dlog (w)
  (cond ((endp w) 0)
        ((or (equal (nth 0 (car w)) 0) (equal (nth 0 (car w)) 1)) (rp-bit-dlog (cdr w)))
        (t (let ((b (nth 0 (car w)))
                 (s (nth 1 (car w)))
                 (tt (nth 2 (car w))))
             (mod (* (- tt (* (- 1 b) s)) (mm-inverse (- b (* b b)))) *mm-r*)))))

;; ---------------------------------------------------------------------------------------------
;; One digit

;; B_i: D (z_b - c) + Y1 z_t = D (z_b' - c') + Y1 z_t' gives
;; D (c - c') = D (z_b - z_b') + Y1 (z_t - z_t'), so D = D b + Y1 t.
(defthm-m-lincomb rp-b-difference
  :instance g1
  :hyps ((mm-g1p y1) (mm-g1p d)
         (integerp c) (integerp c2) (integerp zb) (integerp zb2) (integerp zt) (integerp zt2))
  :given (((mm-g1-add (mm-g1-mul d (- zb c)) (mm-g1-mul y1 zt))
           (mm-g1-add (mm-g1-mul d (- zb2 c2)) (mm-g1-mul y1 zt2))
           -1))
  :concl ((mm-g1-mul d (- c c2))
          (mm-g1-add (mm-g1-mul d (- zb zb2)) (mm-g1-mul y1 (- zt zt2)))))

(local
 (defthm rp-b-solved-form
   (implies (and (mm-g1p y1) (mm-g1p d)
                 (integerp c) (integerp c2) (integerp zb) (integerp zb2)
                 (integerp zt) (integerp zt2))
            (equal (mm-g1-mul (mm-g1-add (mm-g1-mul d (- zb zb2)) (mm-g1-mul y1 (- zt zt2)))
                              (mm-inverse (- c c2)))
                   (mm-g1-add (mm-g1-mul d (cd10-extract-scalar zb zb2 c c2))
                              (mm-g1-mul y1 (cd10-extract-scalar zt zt2 c c2)))))
   :hints (("Goal" :in-theory (e/d (cd10-extract-scalar) (g1-algebra-rules))))))

(defthm rp-b-extract
  (implies (and (mm-g1p y1) (mm-g1p d)
                (integerp c) (integerp c2) (integerp zb) (integerp zb2)
                (integerp zt) (integerp zt2)
                (not (equal (mod (- c c2) *mm-r*) 0))
                (equal (mm-g1-add (mm-g1-mul d (- zb c)) (mm-g1-mul y1 zt))
                       (mm-g1-add (mm-g1-mul d (- zb2 c2)) (mm-g1-mul y1 zt2))))
           (equal d
                  (mm-g1-add (mm-g1-mul d (cd10-extract-scalar zb zb2 c c2))
                             (mm-g1-mul y1 (cd10-extract-scalar zt zt2 c c2)))))
  :rule-classes nil
  :hints (("Goal"
           :use (rp-b-difference
                 rp-b-solved-form
                 (:instance g1-solve-smul
                            (p d)
                            (d (- c c2))
                            (q (mm-g1-add (mm-g1-mul d (- zb zb2))
                                          (mm-g1-mul y1 (- zt zt2))))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(mm-inverse-is-zr-inv mm-g1p-of-g1-add
                                        mm-g1p-of-g1-mul)))))

;; A digit that is not a bit: D = Y0 b + Y1 s and D = D b + Y1 t give
;; Y0 (b - b^2) = Y1 (t - (1 - b) s), so Y1 x = Y0.
(defthm-m-lincomb rp-bit-difference
  :instance g1
  :hyps ((mm-g1p y0) (mm-g1p y1) (mm-g1p d) (integerp b) (integerp s) (integerp tt))
  :given ((d (mm-g1-add (mm-g1-mul y0 b) (mm-g1-mul y1 s)) (- (- 1 b)))
          (d (mm-g1-add (mm-g1-mul d b) (mm-g1-mul y1 tt)) 1))
  :concl ((mm-g1-mul y0 (- b (* b b)))
          (mm-g1-mul y1 (- tt (* (- 1 b) s)))))

(defthm rp-bit-dlog-digit
  (implies (and (mm-g1p y0) (mm-g1p y1) (mm-g1p d) (integerp b) (integerp s) (integerp tt)
                (not (equal (mod (- b (* b b)) *mm-r*) 0))
                (equal d (mm-g1-add (mm-g1-mul y0 b) (mm-g1-mul y1 s)))
                (equal d (mm-g1-add (mm-g1-mul d b) (mm-g1-mul y1 tt))))
           (equal (mm-g1-mul y1 (mod (* (- tt (* (- 1 b) s)) (mm-inverse (- b (* b b))))
                                     *mm-r*))
                  y0))
  :rule-classes nil
  :hints (("Goal"
           :use (rp-bit-difference
                 (:instance g1-solve-smul
                            (p y0)
                            (d (- b (* b b)))
                            (q (mm-g1-mul y1 (- tt (* (- 1 b) s))))))
           :in-theory (e/d (mm-inverse-is-zr-inv) (g1-algebra-rules)))))

;; b (1 - b) != 0 mod r for b in [0, r - 1] other than 0 and 1 (r prime).
(local
 (encapsulate
   ()
   (local (include-book "arithmetic-5/top" :dir :system))
   (local
    (defthm rp-mod-product-nonzero
      (implies (and (integerp r1) (< 0 r1) (< r1 *mm-r*)
                    (integerp r2) (< 0 r2) (< r2 *mm-r*))
               (not (equal (mod (* r1 r2) *mm-r*) 0)))
      :hints (("Goal" :use ((:instance pfield::equal-of-0-and-mul-gen
                                       (pfield::x r1) (pfield::y r2) (pfield::p *mm-r*))
                            mm-primep-r)
               :in-theory (e/d (pfield::mul) (pfield::equal-of-0-and-mul-gen mm-primep-r
                                                                            (:e dm::primep)))))))
   (local
    (defthm rp-bit-poly-as-product-m
      (implies (and (integerp b) (integerp m) (< 0 m))
               (equal (mod (- b (* b b)) m)
                      (mod (* b (- (+ m 1) b)) m)))
      :rule-classes nil))
   (local
    (defthm rp-bit-poly-as-product
      (implies (integerp b)
               (equal (mod (- b (* b b)) *mm-r*)
                      (mod (* b (- (+ *mm-r* 1) b)) *mm-r*)))
      :rule-classes nil
      :hints (("Goal" :use (:instance rp-bit-poly-as-product-m (m *mm-r*))))))
   (defthm rp-bit-poly-nonzero
     (implies (and (integerp b) (<= 0 b) (< b *mm-r*)
                   (not (equal b 0)) (not (equal b 1)))
              (not (equal (mod (- b (* b b)) *mm-r*) 0)))
     :hints (("Goal" :use ((:instance rp-mod-product-nonzero
                                      (r1 b) (r2 (- (+ *mm-r* 1) b)))
                           rp-bit-poly-as-product)
              :in-theory (disable rp-mod-product-nonzero))))))

;; ---------------------------------------------------------------------------------------------
;; The vectors, for arbitrary points Y0, Y1

(local
 (defun rp-ind-3 (ds zs zs2)
   (if (endp ds)
       (list zs zs2)
     (rp-ind-3 (cdr ds) (cdr zs) (cdr zs2)))))

(defthm rp-triple-p-integers
  (implies (rp-triple-p z)
           (and (integerp (car z)) (integerp (nth 1 z)) (integerp (nth 2 z))))
  :rule-classes :forward-chaining
  :hints (("Goal" :in-theory (enable mm-canonical-scalar)
           :expand ((len z) (len (cdr z)) (len (cddr z))
                    (mm-valid-scalars z) (mm-valid-scalars (cdr z))
                    (mm-valid-scalars (cddr z))))))

;; (1) for arbitrary points: equal recomputed A_i and B_i give the openings.
(defthm rp-4-core
  (implies (and (mm-g1p y0) (mm-g1p y1)
                (mm-in-g1 ds)
                (rp-triples-p zs) (rp-triples-p zs2)
                (<= (len ds) (len zs)) (<= (len ds) (len zs2))
                (integerp c) (integerp c2)
                (not (equal (mod (- c c2) *mm-r*) 0))
                (equal (rp-recompute-a ds zs c y0 y1) (rp-recompute-a ds zs2 c2 y0 y1))
                (equal (rp-recompute-b ds zs c y1) (rp-recompute-b ds zs2 c2 y1)))
           (rp-openings-p ds (rp-extract c c2 zs zs2) y0 y1))
  :hints (("Goal" :induct (rp-ind-3 ds zs zs2)
           :in-theory (disable rp-triple-p g1-algebra-rules))
          (and stable-under-simplificationp
               '(:use ((:instance cd10-c-tilde-extract
                                  (cb (car ds)) (m-hat (nth 0 (car zs)))
                                  (m-hat2 (nth 0 (car zs2)))
                                  (s-hat (nth 1 (car zs))) (s-hat2 (nth 1 (car zs2))))
                       (:instance rp-b-extract
                                  (d (car ds)) (zb (nth 0 (car zs))) (zb2 (nth 0 (car zs2)))
                                  (zt (nth 2 (car zs))) (zt2 (nth 2 (car zs2)))))
                 :in-theory (e/d (cd10-extract-scalar)
                                 (rp-triple-p g1-algebra-rules))))))

;; The opened points: the vector of Y0 b_i + Y1 s_i.
;; (Not statement helpers: functions of the proofs, also used by ./completeness.lisp.)
(defun rp-open-points (w y0 y1)
  (if (endp w)
      nil
    (cons (mm-g1-add (mm-g1-mul y0 (nth 0 (car w))) (mm-g1-mul y1 (nth 1 (car w))))
          (rp-open-points (cdr w) y0 y1))))

(defthm rp-openings-are-open-points
  (implies (and (rp-openings-p ds w y0 y1)
                (true-listp ds)
                (equal (len w) (len ds)))
           (equal ds (rp-open-points w y0 y1)))
  :rule-classes nil
  :hints (("Goal" :induct (rp-ind-3 ds w w))))

(defun rp-int-triples-p (w)
  (if (endp w)
      t
    (and (integerp (nth 0 (car w))) (integerp (nth 1 (car w)))
         (rp-int-triples-p (cdr w)))))

;; dot(opened points, beta) = Y0 sum beta b + Y1 sum beta s.
(local
 (defthm rp-dot-step
   (implies (and (mm-g1p y0) (mm-g1p y1) (integerp b) (integerp s) (integerp beta)
                 (integerp bb) (integerp ss)
                 (equal r (mm-g1-add (mm-g1-mul y0 bb) (mm-g1-mul y1 ss))))
            (equal (mm-g1-add (mm-g1-mul (mm-g1-add (mm-g1-mul y0 b) (mm-g1-mul y1 s)) beta) r)
                   (mm-g1-add (mm-g1-mul y0 (+ (* beta b) bb))
                              (mm-g1-mul y1 (+ ss (* beta s))))))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable g1-algebra-rules)))))

(defthm rp-integerp-of-weighted-sums
  (implies (and (rp-int-triples-p w) (integer-listp bs) (<= (len w) (len bs)))
           (and (integerp (rp-weighted-sum (rp-bits-of w) bs))
                (integerp (rp-weighted-sum (rp-s-of w) bs))))
  :hints (("Goal" :induct (rp-ind-3 w bs bs))))

(defthm rp-dot-of-open-points
  (implies (and (mm-g1p y0) (mm-g1p y1)
                (rp-int-triples-p w) (integer-listp bs) (equal (len bs) (len w)))
           (equal (mm-dot (rp-open-points w y0 y1) bs)
                  (mm-g1-add (mm-g1-mul y0 (rp-wsum-b w bs))
                             (mm-g1-mul y1 (rp-wsum-s w bs)))))
  :hints (("Goal" :induct (rp-ind-3 w bs bs)
           :in-theory (disable g1-algebra-rules))
          (and stable-under-simplificationp
               '(:use ((:instance rp-dot-step
                                  (b (car (car w))) (s (nth 1 (car w))) (beta (car bs))
                                  (bb (rp-weighted-sum (rp-bits-of (cdr w)) (cdr bs)))
                                  (ss (rp-weighted-sum (rp-s-of (cdr w)) (cdr bs)))
                                  (r (cd7-recompute-dot (rp-open-points (cdr w) y0 y1)
                                                        (cdr bs)))))))))

;; (3), second case: a digit that is not a bit gives the logarithm.
(defun rp-canonical-bits-p (w)
  (if (endp w)
      t
    (and (mm-canonical-scalar (nth 0 (car w)))
         (integerp (nth 1 (car w)))
         (integerp (nth 2 (car w)))
         (rp-canonical-bits-p (cdr w)))))

;; Induction that stops at the first digit that is not a bit.
(local
 (defun rp-ind-bits (ds w)
   (if (or (endp w)
           (not (or (equal (nth 0 (car w)) 0) (equal (nth 0 (car w)) 1))))
       (list ds w)
     (rp-ind-bits (cdr ds) (cdr w)))))

(local
 (defthm rp-4-bit-dlog
  (implies (and (mm-g1p y0) (mm-g1p y1) (mm-in-g1 ds)
                (rp-openings-p ds w y0 y1)
                (true-listp w) (equal (len w) (len ds))
                (rp-canonical-bits-p w)
                (not (rp-all-bits-p w)))
           (equal (mm-g1-mul y1 (rp-bit-dlog w)) y0))
  :hints (("Goal" :induct (rp-ind-bits ds w)
           :in-theory (disable g1-algebra-rules))
          (and stable-under-simplificationp
               '(:use ((:instance rp-bit-dlog-digit
                                  (d (car ds)) (b (nth 0 (car w))) (s (nth 1 (car w)))
                                  (tt (nth 2 (car w))))
                       (:instance rp-bit-poly-nonzero (b (nth 0 (car w)))))
                 :in-theory (e/d (mm-canonical-scalar)
                                 (g1-algebra-rules rp-bit-poly-nonzero)))))))

;; ---------------------------------------------------------------------------------------------
;; What the parse accepts is a valid tuple (without assuming that the proof is an octet string)

(local
 (defthm rp-decode-g1-point
   (implies (not (equal (mm-decode-g1 x t) :invalid))
            (mm-g1p (mm-decode-g1 x t)))
   :hints (("Goal" :in-theory (enable mm-decode-g1 curve-g1-subgroup-check)))))

(local
 (defthm rp-read-scalars-valid
   (implies (not (equal (rp-read-scalars j rest) :invalid))
            (let ((r (rp-read-scalars j rest)))
              (and (true-listp (car r))
                   (equal (len (car r)) (nfix j))
                   (mm-valid-scalars (car r)))))
   :hints (("Goal" :induct (rp-read-scalars j rest)
            :expand ((rp-read-scalars j rest))))))

(local
 (defthm rp-read-digits-valid
   (implies (not (equal (rp-read-digits k rest) :invalid))
            (let ((r (rp-read-digits k rest)))
              (and (true-listp (car r))
                   (mm-in-g1 (car r))
                   (equal (len (car r)) (nfix k))
                   (rp-triples-p (cadr r))
                   (equal (len (cadr r)) (nfix k)))))
   :hints (("Goal" :induct (rp-read-digits k rest)
            :expand ((rp-read-digits k rest))))))

(defthm rp-parse-proof-tuple
  (implies (not (equal (rp-parse-proof x k) :invalid))
           (rp-tuple-p (nfix k)
                       (nth 0 (rp-parse-proof x k))
                       (nth 1 (rp-parse-proof x k))
                       (nth 2 (rp-parse-proof x k))))
  :hints (("Goal" :in-theory (disable (:definition rp-read-digits) mm-decode-g1))))

;; ---------------------------------------------------------------------------------------------
;; Facts about the extractor's values

(defthm rp-integerp-of-mm-inverse
  (integerp (mm-inverse x))
  :rule-classes :type-prescription
  :hints (("Goal" :in-theory (enable mm-inverse))))

(encapsulate
   ()
   (local (include-book "kestrel/arithmetic-light/mod" :dir :system))
   (defthm rp-canonical-of-mod
     (implies (integerp x)
              (mm-canonical-scalar (mod x *mm-r*))))
   (defthm rp-integerp-of-mod
     (implies (integerp x)
              (integerp (mod x *mm-r*)))))

(defthm rp-len-of-rp-extract
  (equal (len (rp-extract c c2 zs zs2)) (len zs)))

(defthm rp-true-listp-of-rp-extract
  (true-listp (rp-extract c c2 zs zs2)))

(defthm rp-extract-int-triples
  (implies (and (rp-triples-p zs) (rp-triples-p zs2) (<= (len zs) (len zs2))
                (integerp c) (integerp c2))
           (rp-int-triples-p (rp-extract c c2 zs zs2)))
  :hints (("Goal" :in-theory (disable rp-triple-p mm-canonical-scalar))))

(defthm rp-extract-canonical-bits
  (implies (and (rp-triples-p zs) (rp-triples-p zs2) (<= (len zs) (len zs2))
                (integerp c) (integerp c2))
           (rp-canonical-bits-p (rp-extract c c2 zs zs2)))
  :hints (("Goal" :in-theory (disable rp-triple-p mm-canonical-scalar))))

(defthm rp-len-of-rp-bits-of
  (equal (len (rp-bits-of w)) (len w)))

;; Two distinct canonical scalars differ mod r.
(encapsulate
  ()
  (local (include-book "arithmetic-5/top" :dir :system))
  (defthm rp-mod-diff-nonzero
    (implies (and (integerp a) (<= 0 a) (< a *mm-r*)
                  (integerp b) (<= 0 b) (< b *mm-r*)
                  (not (equal a b)))
             (not (equal (mod (- a b) *mm-r*) 0)))
    :hints (("Goal" :cases ((< a b) (< b a))))))

(local (in-theory (disable mm-commitment-generators (:e mm-commitment-generators)
                           (:e mm-create-generators))))

;; ---------------------------------------------------------------------------------------------
;; RP-4 (1)-(3)

;; RP-4 (1)-(3) for the values of the two parses, as variables.
(local
 (defthm rp-4-abstract
   (implies (and (mm-g1p y0) (mm-g1p y1)
                 (integerp n) (<= 1 n)
                 (rp-tuple-p (integer-length n) c1 ds zs1)
                 (rp-tuple-p (integer-length n) c2 ds2 zs2)
                 (equal ds ds2)
                 (not (equal c1 c2))
                 (equal (mm-dot ds (rp-range-bases n)) cp)
                 (equal (rp-recompute-a ds zs1 c1 y0 y1) (rp-recompute-a ds2 zs2 c2 y0 y1))
                 (equal (rp-recompute-b ds zs1 c1 y1) (rp-recompute-b ds2 zs2 c2 y1)))
            (let ((w (rp-extract c1 c2 zs1 zs2))
                  (bs (rp-range-bases n)))
              (and (rp-openings-p ds w y0 y1)
                   (equal cp
                          (mm-g1-add (mm-g1-mul y0 (rp-wsum-b w bs))
                                     (mm-g1-mul y1 (rp-wsum-s w bs))))
                   (or (and (rp-all-bits-p w)
                            (<= 0 (rp-v w bs))
                            (<= (rp-v w bs) n))
                       (equal (mm-g1-mul y1 (rp-bit-dlog w)) y0)))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance rp-range-bases-shape)
                  (:instance rp-4-core (zs zs1) (c c1))
                  (:instance rp-mod-diff-nonzero (a c1) (b c2))
                  (:instance rp-openings-are-open-points (w (rp-extract c1 c2 zs1 zs2)))
                  (:instance rp-dot-of-open-points
                             (bs (rp-range-bases n)) (w (rp-extract c1 c2 zs1 zs2)))
                  (:instance rp-1-sums-in-range (b (rp-bits-of (rp-extract c1 c2 zs1 zs2))))
                  (:instance rp-4-bit-dlog (w (rp-extract c1 c2 zs1 zs2))))
            :in-theory (e/d (mm-canonical-scalar rp-v rp-wsum-b rp-all-bits-p)
                            (rp-range-bases rp-4-core rp-extract rp-openings-p
                             rp-dot-of-open-points rp-4-bit-dlog rp-range-bases-shape
                             rp-mod-diff-nonzero rp-recompute-a rp-recompute-b
                             rp-wsum-s rp-bit-dlog rp-open-points mm-dot integer-length
                             g1-algebra-rules))))))

(defthm rp-4-extraction
  (let* ((gens (mm-commitment-generators *mm-api-id*))
         (y0 (nth 0 gens))
         (y1 (nth 1 gens))
         (bs (rp-range-bases n))
         (k (len bs))
         (p1 (rp-parse-proof proof1 k))
         (p2 (rp-parse-proof proof2 k))
         (w (rp-extract (nth 0 p1) (nth 0 p2) (nth 2 p1) (nth 2 p2))))
    (implies (and (rp-checks-but-challenge c-prime n proof1)
                  (rp-checks-but-challenge c-prime n proof2)
                  (equal (nth 1 p1) (nth 1 p2))
                  (equal (rp-recompute-a (nth 1 p1) (nth 2 p1) (nth 0 p1) y0 y1)
                         (rp-recompute-a (nth 1 p2) (nth 2 p2) (nth 0 p2) y0 y1))
                  (equal (rp-recompute-b (nth 1 p1) (nth 2 p1) (nth 0 p1) y1)
                         (rp-recompute-b (nth 1 p2) (nth 2 p2) (nth 0 p2) y1))
                  (not (equal (nth 0 p1) (nth 0 p2))))
             (and (rp-openings-p (nth 1 p1) w y0 y1)
                  (equal c-prime
                         (mm-g1-add (mm-g1-mul y0 (rp-wsum-b w bs))
                                    (mm-g1-mul y1 (rp-wsum-s w bs))))
                  (or (and (rp-all-bits-p w)
                           (<= 0 (rp-v w bs))
                           (<= (rp-v w bs) n))
                      (equal (mm-g1-mul y1 (rp-bit-dlog w)) y0)))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance cd3-commitment-generators-facts (api-id *mm-api-id*))
                 (:instance rp-range-bases-shape)
                 (:instance rp-parse-proof-tuple (x proof1) (k (len (rp-range-bases n))))
                 (:instance rp-parse-proof-tuple (x proof2) (k (len (rp-range-bases n))))
                 (:instance rp-4-abstract
                            (y0 (nth 0 (mm-commitment-generators *mm-api-id*)))
                            (y1 (nth 1 (mm-commitment-generators *mm-api-id*)))
                            (cp c-prime)
                            (c1 (nth 0 (rp-parse-proof proof1 (len (rp-range-bases n)))))
                            (c2 (nth 0 (rp-parse-proof proof2 (len (rp-range-bases n)))))
                            (ds (nth 1 (rp-parse-proof proof1 (len (rp-range-bases n)))))
                            (ds2 (nth 1 (rp-parse-proof proof2 (len (rp-range-bases n)))))
                            (zs1 (nth 2 (rp-parse-proof proof1 (len (rp-range-bases n)))))
                            (zs2 (nth 2 (rp-parse-proof proof2 (len (rp-range-bases n)))))))
           :in-theory (e/d (rp-checks-but-challenge)
                           (rp-parse-proof rp-range-bases rp-range-bases-shape rp-tuple-p
                            rp-parse-proof-tuple rp-extract rp-openings-p rp-recompute-a
                            rp-recompute-b rp-wsum-b rp-wsum-s rp-v rp-all-bits-p rp-bit-dlog
                            mm-dot integer-length g1-algebra-rules)))))

;; ---------------------------------------------------------------------------------------------
;; RP-4 (4): no wraparound

;; C' = D - Y0 lo, C' = Y0 v + Y1 S and D = Y0 m + Y1 s' give Y0 m + Y1 s' = Y0 (lo + v) + Y1 S.
(defthm-m-lincomb rp-nowrap-equation
  :instance g1
  :hyps ((mm-g1p y0) (mm-g1p y1) (mm-g1p d) (mm-g1p cp)
         (integerp lo) (integerp v) (integerp ss) (integerp m) (integerp s2))
  :given ((cp (mm-g1-add d (mm-g1-neg (mm-g1-mul y0 lo))) -1)
          (cp (mm-g1-add (mm-g1-mul y0 v) (mm-g1-mul y1 ss)) 1)
          (d (mm-g1-add (mm-g1-mul y0 m) (mm-g1-mul y1 s2)) -1))
  :concl ((mm-g1-add (mm-g1-mul y0 m) (mm-g1-mul y1 s2))
          (mm-g1-add (mm-g1-mul y0 (+ lo v)) (mm-g1-mul y1 ss))))

;; Two openings (m, s), (m2, s2) of one point with m != m2 mod r give Y1 cd3-dlog = Y0 (CD-3's
;; value; no canonicity needed).
(defthm rp-nowrap-dlog
  (implies (and (mm-g1p y0) (mm-g1p y1)
                (integerp m) (integerp s) (integerp m2) (integerp s2)
                (not (equal (mod (- m m2) *mm-r*) 0))
                (equal (mm-g1-add (mm-g1-mul y0 m) (mm-g1-mul y1 s))
                       (mm-g1-add (mm-g1-mul y0 m2) (mm-g1-mul y1 s2))))
           (equal (mm-g1-mul y1 (cd3-dlog m s m2 s2)) y0))
  :rule-classes nil
  :hints (("Goal"
           :use (cd3-difference
                 (:instance g1-solve-smul
                            (p y0)
                            (d (- m m2))
                            (q (mm-g1-mul y1 (- s2 s)))))
           :in-theory (e/d (mm-inverse-is-zr-inv cd3-dlog) (g1-algebra-rules)))))

(local
 (defthm rp-4-no-wrap-abstract
   (let ((w (rp-extract c1 c2 zs1 zs2))
         (bs (rp-range-bases n)))
     (implies (and (mm-g1p y0) (mm-g1p y1)
                   (integerp n) (<= 1 n)
                   (rp-tuple-p (integer-length n) c1 ds zs1)
                   (rp-tuple-p (integer-length n) c2 ds2 zs2)
                   (equal ds ds2)
                   (not (equal c1 c2))
                   (equal (mm-dot ds (rp-range-bases n)) cp)
                   (equal (rp-recompute-a ds zs1 c1 y0 y1) (rp-recompute-a ds2 zs2 c2 y0 y1))
                   (equal (rp-recompute-b ds zs1 c1 y1) (rp-recompute-b ds2 zs2 c2 y1))
                   (equal cp (mm-g1-sub d (mm-g1-mul y0 lo)))
                   (natp lo)
                   (< (+ lo n) *mm-r*)
                   (rp-all-bits-p w)
                   (equal d (mm-g1-add (mm-g1-mul y0 m) (mm-g1-mul y1 s2)))
                   (mm-canonical-scalar m)
                   (mm-canonical-scalar s2))
              (or (and (equal m (+ lo (rp-v w bs)))
                       (<= lo m)
                       (<= m (+ lo n)))
                  (equal (mm-g1-mul y1 (cd3-dlog m s2 (+ lo (rp-v w bs)) (rp-wsum-s w bs)))
                         y0))))
   :rule-classes nil
   :hints (("Goal"
            :use (rp-4-abstract
                  (:instance rp-range-bases-shape)
                  (:instance rp-1-sums-in-range (b (rp-bits-of (rp-extract c1 c2 zs1 zs2))))
                  (:instance rp-integerp-of-weighted-sums
                             (bs (rp-range-bases n)) (w (rp-extract c1 c2 zs1 zs2)))
                  (:instance rp-nowrap-equation
                             (v (rp-v (rp-extract c1 c2 zs1 zs2) (rp-range-bases n)))
                             (ss (rp-wsum-s (rp-extract c1 c2 zs1 zs2) (rp-range-bases n))))
                  (:instance rp-nowrap-dlog
                             (s s2)
                             (m2 (+ lo (rp-v (rp-extract c1 c2 zs1 zs2) (rp-range-bases n))))
                             (s2 (rp-wsum-s (rp-extract c1 c2 zs1 zs2) (rp-range-bases n))))
                  (:instance rp-mod-diff-nonzero
                             (a m)
                             (b (+ lo (rp-v (rp-extract c1 c2 zs1 zs2) (rp-range-bases n))))))
            :in-theory (e/d (mm-canonical-scalar rp-v rp-wsum-b rp-all-bits-p rp-wsum-s)
                            (rp-range-bases rp-extract rp-openings-p rp-range-bases-shape
                             rp-mod-diff-nonzero rp-recompute-a rp-recompute-b
                             rp-bit-dlog rp-integerp-of-weighted-sums rp-weighted-sum
                             rp-bits-of mm-dot integer-length g1-algebra-rules cd3-dlog))))))

(defthm rp-4-no-wrap
  (let* ((gens (mm-commitment-generators *mm-api-id*))
         (y0 (nth 0 gens))
         (y1 (nth 1 gens))
         (bs (rp-range-bases n))
         (k (len bs))
         (p1 (rp-parse-proof proof1 k))
         (p2 (rp-parse-proof proof2 k))
         (w (rp-extract (nth 0 p1) (nth 0 p2) (nth 2 p1) (nth 2 p2))))
    (implies (and (rp-checks-but-challenge c-prime n proof1)
                  (rp-checks-but-challenge c-prime n proof2)
                  (equal (nth 1 p1) (nth 1 p2))
                  (equal (rp-recompute-a (nth 1 p1) (nth 2 p1) (nth 0 p1) y0 y1)
                         (rp-recompute-a (nth 1 p2) (nth 2 p2) (nth 0 p2) y0 y1))
                  (equal (rp-recompute-b (nth 1 p1) (nth 2 p1) (nth 0 p1) y1)
                         (rp-recompute-b (nth 1 p2) (nth 2 p2) (nth 0 p2) y1))
                  (not (equal (nth 0 p1) (nth 0 p2)))
                  ;; (4)
                  (equal c-prime (mm-g1-sub d (mm-g1-mul y0 lo)))
                  (natp lo)
                  (< (+ lo n) *mm-r*)
                  (rp-all-bits-p w)
                  (equal d (mm-g1-add (mm-g1-mul y0 m) (mm-g1-mul y1 s2)))
                  (mm-canonical-scalar m)
                  (mm-canonical-scalar s2))
             (or (and (equal m (+ lo (rp-v w bs)))
                      (<= lo m)
                      (<= m (+ lo n)))
                 (equal (mm-g1-mul y1 (cd3-dlog m s2 (+ lo (rp-v w bs)) (rp-wsum-s w bs)))
                        y0))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance cd3-commitment-generators-facts (api-id *mm-api-id*))
                 (:instance rp-range-bases-shape)
                 (:instance rp-parse-proof-tuple (x proof1) (k (len (rp-range-bases n))))
                 (:instance rp-parse-proof-tuple (x proof2) (k (len (rp-range-bases n))))
                 (:instance rp-4-no-wrap-abstract
                            (y0 (nth 0 (mm-commitment-generators *mm-api-id*)))
                            (y1 (nth 1 (mm-commitment-generators *mm-api-id*)))
                            (cp c-prime)
                            (c1 (nth 0 (rp-parse-proof proof1 (len (rp-range-bases n)))))
                            (c2 (nth 0 (rp-parse-proof proof2 (len (rp-range-bases n)))))
                            (ds (nth 1 (rp-parse-proof proof1 (len (rp-range-bases n)))))
                            (ds2 (nth 1 (rp-parse-proof proof2 (len (rp-range-bases n)))))
                            (zs1 (nth 2 (rp-parse-proof proof1 (len (rp-range-bases n)))))
                            (zs2 (nth 2 (rp-parse-proof proof2 (len (rp-range-bases n)))))))
           :in-theory (e/d (rp-checks-but-challenge)
                           (rp-parse-proof rp-range-bases rp-range-bases-shape rp-tuple-p
                            rp-parse-proof-tuple rp-extract rp-recompute-a rp-recompute-b
                            rp-wsum-s rp-v rp-all-bits-p mm-dot integer-length g1-algebra-rules
                            cd3-dlog)))))

;; ---------------------------------------------------------------------------------------------
;; RP-4 (0): with the challenge comparison, the hypotheses force c = c'

(local
 (defthm rp-same-hash-same-challenge
   (implies (and (equal c1 (mm-hash-to-scalar t1 h))
                 (equal c2 (mm-hash-to-scalar t2 h))
                 (equal t1 t2))
            (equal c1 c2))
   :rule-classes nil))

(local
 (defthm rp-challenge-input-congruence
   (implies (and (equal ds1 ds2) (equal as1 as2) (equal bs1 bs2))
            (equal (rp-challenge-input inst binding ds1 as1 bs1)
                   (rp-challenge-input inst binding ds2 as2 bs2)))
   :rule-classes nil))

(defthm rp-4-same-challenge
  (let* ((gens (mm-commitment-generators *mm-api-id*))
         (y0 (nth 0 gens))
         (y1 (nth 1 gens))
         (k (len (rp-range-bases n)))
         (p1 (rp-parse-proof proof1 k))
         (p2 (rp-parse-proof proof2 k)))
    (implies (and (equal (rp-range-proof-verify inst c-prime n proof1 binding) :valid)
                  (equal (rp-range-proof-verify inst c-prime n proof2 binding) :valid)
                  (equal (nth 1 p1) (nth 1 p2))
                  (equal (rp-recompute-a (nth 1 p1) (nth 2 p1) (nth 0 p1) y0 y1)
                         (rp-recompute-a (nth 1 p2) (nth 2 p2) (nth 0 p2) y0 y1))
                  (equal (rp-recompute-b (nth 1 p1) (nth 2 p1) (nth 0 p1) y1)
                         (rp-recompute-b (nth 1 p2) (nth 2 p2) (nth 0 p2) y1)))
             (equal (nth 0 p1) (nth 0 p2))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance rp-2-accepts (proof proof1))
                 (:instance rp-2-accepts (proof proof2))
                 (:instance rp-challenge-input-congruence
                            (ds1 (nth 1 (rp-parse-proof proof1 (len (rp-range-bases n)))))
                            (ds2 (nth 1 (rp-parse-proof proof2 (len (rp-range-bases n)))))
                            (as1 (rp-recompute-a
                                  (nth 1 (rp-parse-proof proof1 (len (rp-range-bases n))))
                                  (nth 2 (rp-parse-proof proof1 (len (rp-range-bases n))))
                                  (nth 0 (rp-parse-proof proof1 (len (rp-range-bases n))))
                                  (nth 0 (mm-commitment-generators *mm-api-id*))
                                  (nth 1 (mm-commitment-generators *mm-api-id*))))
                            (as2 (rp-recompute-a
                                  (nth 1 (rp-parse-proof proof2 (len (rp-range-bases n))))
                                  (nth 2 (rp-parse-proof proof2 (len (rp-range-bases n))))
                                  (nth 0 (rp-parse-proof proof2 (len (rp-range-bases n))))
                                  (nth 0 (mm-commitment-generators *mm-api-id*))
                                  (nth 1 (mm-commitment-generators *mm-api-id*))))
                            (bs1 (rp-recompute-b
                                  (nth 1 (rp-parse-proof proof1 (len (rp-range-bases n))))
                                  (nth 2 (rp-parse-proof proof1 (len (rp-range-bases n))))
                                  (nth 0 (rp-parse-proof proof1 (len (rp-range-bases n))))
                                  (nth 1 (mm-commitment-generators *mm-api-id*))))
                            (bs2 (rp-recompute-b
                                  (nth 1 (rp-parse-proof proof2 (len (rp-range-bases n))))
                                  (nth 2 (rp-parse-proof proof2 (len (rp-range-bases n))))
                                  (nth 0 (rp-parse-proof proof2 (len (rp-range-bases n))))
                                  (nth 1 (mm-commitment-generators *mm-api-id*))))))
           :in-theory (e/d (rp-verify-conditions)
                           (rp-2-accepts rp-range-proof-verify rp-challenge-input
                            mm-hash-to-scalar rp-parse-proof rp-recompute-a rp-recompute-b
                            rp-checks-but-challenge rp-range-bases)))))
