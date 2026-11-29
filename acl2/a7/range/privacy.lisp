; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; RP-5: privacy of the range proof (Annex A clause A.7.3.3, A.7.3.1 "m
; stays hidden"; NP-2's form: an explicit bijection).
;
; In words: "Privacy: for a fixed challenge, the randomness of range_proof_gen maps
; one-to-one onto a set of digit commitments and responses defined from C' and n only."
;
; Statement: fix an integer 1 <= n < 2^32, 0 <= v <= n, canonical s,
; points Y0, Y1 of G1 with Y1 != Identity_G1, and a canonical challenge c; C' = Y0 v + Y1 s.
; The randomness is u = (s_0 ... s_(k-2), (rho_i, sigma_i, tau_i) for i < k), canonical scalars
; (rp-randomness-p). Phi_c(u) is (D_0 ... D_(k-1), z) as range_proof_gen computes them
; (rp-phi: rp-digit-commitments and rp-responses on the digits of v and the openings of
; A.7.3.3, with c given instead of range_challenge's). S is the set of (D, z) with k points of G1
; such that dot(D, beta) = C' and 3k canonical responses (rp-transcript-p): defined from C' and
; n only. Then Phi_c maps the randomness into S; the explicit psi_c (rp-psi:
; s_i = dlog1(D_i - Y0 b_i) dlog1(Y1)^-1 for i < k - 1, rho_i = z_b,i - c b_i,
; sigma_i = z_s,i - c s_i, tau_i = z_t,i - c t_i, with b_i the digits of v, s_(k-1) and t_i as in
; A.7.3.3) maps S into the randomness; psi_c(Phi_c(u)) = u and Phi_c(psi_c(t)) = t
;                                                                       rp-5-privacy.
; Link to the procedure: whenever range_proof_gen returns a proof, its parse is (c, Phi_c(u))
; with c its challenge and u the scalars it drew                       rp-5-gen.
; Hypotheses: honest prover inputs (0 <= v <= n); Y1 != Identity_G1. Assumptions: G-1 with its
; cyclic extension (dlog1). Scope: the interactive proof with a fixed challenge; scalars exactly
; uniform (the 48-octet sampler's 2^-128 per scalar is not formalized). The step from the
; bijection to distributions is on paper (NP-2).
; Representation details: Phi_c takes the drawn scalars u, not the randomness octets: the openings
; are rp-rands-of(bases, s, s_0 ... s_(k-2)), which is rp-digit-rands on the scalars that
; calculate_random_scalars returns (rp-digit-rands-is-rands-of); rp-5-gen assumes only that s is
; an integer (A.7.3.3's input is a scalar; the statement fixes a canonical s).
; Statement helpers: rp-randomness-p, rp-phi, rp-transcript-p, rp-psi
; (with rp-open-of, rp-opens-of, rp-unmask).

(in-package "ETSI-CD")

(include-book "honest")

(local (in-theory (disable mm-core-sign-a)))
(local (in-theory (enable curve-dlog1-range curve-g1p-of-gen curve-g1-gen-nonidentity)))

;; =============================================================================================
;; The statement
;; =============================================================================================

;; The randomness u = (opens masks): the k - 1 openings s_0 ... s_(k-2) and the k mask triples
;; (rho_i, sigma_i, tau_i), canonical scalars (the outputs of calculate_random_scalars).
(defun rp-randomness-p (u n)
  (let ((k (integer-length n)))
    (and (true-listp u)
         (equal (len u) 2)
         (true-listp (nth 0 u))
         (mm-valid-scalars (nth 0 u))
         (equal (len (nth 0 u)) (- k 1))
         (rp-triples-p (nth 1 u))
         (equal (len (nth 1 u)) k))))

;; Phi_c(u): (D, z) as range_proof_gen computes them with the challenge c given.
(defun rp-phi (c v n s y0 y1 u)
  (let* ((bs (rp-range-bases n))
         (digits (rp-range-digits v n))
         (rands (rp-rands-of bs s (nth 0 u))))
    (list (rp-digit-commitments digits rands y0 y1)
          (rp-responses c digits rands (nth 1 u)))))

;; S: k points of G1 with dot(D, beta) = C' and k canonical response triples.
(defun rp-transcript-p (tr cp n)
  (let ((ds (nth 0 tr))
        (zs (nth 1 tr))
        (k (integer-length n)))
    (and (true-listp tr)
         (equal (len tr) 2)
         (true-listp ds)
         (mm-in-g1 ds)
         (equal (len ds) k)
         (equal (mm-dot ds (rp-range-bases n)) cp)
         (rp-triples-p zs)
         (equal (len zs) k))))

;; psi_c: s_i = dlog1(D_i - Y0 b_i) dlog1(Y1)^-1 for i < k - 1 ...
(defun rp-open-of (d b y0 y1)
  (mod (* (dlog1 (mm-g1-sub d (mm-g1-mul y0 b))) (mm-inverse (dlog1 y1))) *mm-r*))

(defun rp-opens-of (ds digits y0 y1 cnt)
  (if (zp cnt)
      nil
    (cons (rp-open-of (car ds) (car digits) y0 y1)
          (rp-opens-of (cdr ds) (cdr digits) y0 y1 (- cnt 1)))))

;; ... and the masks: rho_i = z_b,i - c b_i, sigma_i = z_s,i - c s_i, tau_i = z_t,i - c t_i
;; (mod r), t_i = (1 - b_i) s_i as in A.7.3.3.
(defun rp-unmask (c digits rands zs)
  (if (endp digits)
      nil
    (let* ((b (car digits))
           (s (car rands))
           (z (car zs))
           (tt (mod (* (- 1 b) s) *mm-r*)))
      (cons (list (mod (- (nth 0 z) (* c b)) *mm-r*)
                  (mod (- (nth 1 z) (* c s)) *mm-r*)
                  (mod (- (nth 2 z) (* c tt)) *mm-r*))
            (rp-unmask c (cdr digits) (cdr rands) (cdr zs))))))

(defun rp-psi (c v n s y0 y1 tr)
  (let* ((bs (rp-range-bases n))
         (k (len bs))
         (digits (rp-range-digits v n))
         (opens (rp-opens-of (nth 0 tr) digits y0 y1 (- k 1)))
         (rands (rp-rands-of bs s opens)))
    (list opens (rp-unmask c digits rands (nth 1 tr)))))

;; =============================================================================================
;; Lemmas
;; =============================================================================================

(local
 (defun rp-ind-3 (ds zs zs2)
   (if (endp ds)
       (list zs zs2)
     (rp-ind-3 (cdr ds) (cdr zs) (cdr zs2)))))

(local
 (encapsulate
   ()
   (local (include-book "kestrel/arithmetic-light/mod" :dir :system))
   (defthm rp5-integerp-of-mod
     (implies (integerp x) (integerp (mod x *mm-r*)))
     :rule-classes (:rewrite :type-prescription))))

;; ---------------------------------------------------------------------------------------------
;; dlog1 (G-1's cyclic extension), as NP-2 uses it

(local
 (defthm rp5-dlog1-of-gen-mul
   (implies (integerp k)
            (equal (dlog1 (mm-g1-mul (mm-g1-gen) k))
                   (mod k *mm-r*)))
   :hints (("Goal" :use ((:instance curve-g1-cyclic (p (mm-g1-mul (mm-g1-gen) k)))
                         (:instance g1-smul-injective-scalar (p (mm-g1-gen))
                                    (a (dlog1 (mm-g1-mul (mm-g1-gen) k))) (b k)))
            :in-theory (disable g1-smul-injective-scalar)))))

(local
 (defthm rp5-dlog1-unique
   (implies (and (integerp k)
                 (equal (mm-g1-mul (mm-g1-gen) k) q))
            (equal (dlog1 q) (mod k *mm-r*)))
   :rule-classes nil))

(local
 (defthm rp5-mul-as-gen-mul-generic
   (implies (and (equal (mm-g1-mul g dp) p)
                 (mm-g1p g) (integerp dp) (integerp k))
            (equal (mm-g1-mul g (* dp k)) (mm-g1-mul p k)))
   :rule-classes nil))

(local
 (defthm rp5-dlog1-of-mul
   (implies (and (mm-g1p p) (integerp k))
            (equal (dlog1 (mm-g1-mul p k))
                   (mod (* (dlog1 p) k) *mm-r*)))
   :hints (("Goal" :use ((:instance rp5-mul-as-gen-mul-generic (g (mm-g1-gen)) (dp (dlog1 p)))
                         (:instance curve-g1-cyclic)
                         (:instance rp5-dlog1-unique (k (* (dlog1 p) k))
                                    (q (mm-g1-mul p k))))
            :in-theory (disable rp5-dlog1-of-gen-mul)))))

(local
 (defthm rp5-dlog1-equal-0
   (implies (mm-g1p p)
            (equal (equal (dlog1 p) 0)
                   (equal p (mm-g1-identity))))
   :hints (("Goal" :use ((:instance curve-g1-cyclic)
                         (:instance rp5-dlog1-unique (q (mm-g1-identity)) (k 0)))))))

(local
 (defthm rp5-mod-by-gen
   (implies (and (integerp x) (mm-canonical-scalar y)
                 (equal (mm-g1-mul (mm-g1-gen) x) (mm-g1-mul (mm-g1-gen) y)))
            (equal (mod x *mm-r*) y))
   :rule-classes nil
   :hints (("Goal" :use (:instance g1-smul-injective-scalar (p (mm-g1-gen)) (a x) (b y))
            :in-theory (disable g1-smul-injective-scalar)))))

;; s = dlog1(Y1 s) / dlog1(Y1).
(local
 (defthm rp5-recover
   (implies (and (mm-g1p y1) (not (equal y1 (mm-g1-identity))) (mm-canonical-scalar s))
            (equal (mod (* (dlog1 (mm-g1-mul y1 s)) (mm-inverse (dlog1 y1))) *mm-r*)
                   s))
   :hints (("Goal" :use (:instance rp5-mod-by-gen
                                   (x (* (dlog1 (mm-g1-mul y1 s)) (mm-inverse (dlog1 y1))))
                                   (y s))))))

;; Y1 (dlog1(E) / dlog1(Y1)) = E.
(local
 (defthm rp5-unrecover-generic
   (implies (and (mm-g1p g) (integerp d1) (integerp de)
                 (not (equal (mod d1 *mm-r*) 0))
                 (equal y1 (mm-g1-mul g d1))
                 (equal e (mm-g1-mul g de)))
            (equal (mm-g1-mul y1 (mod (* de (mm-inverse d1)) *mm-r*))
                   e))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable g1-algebra-rules)))))

(local
 (defthm rp5-unrecover
   (implies (and (mm-g1p y1) (not (equal y1 (mm-g1-identity))) (mm-g1p e))
            (equal (mm-g1-mul y1 (mod (* (dlog1 e) (mm-inverse (dlog1 y1))) *mm-r*))
                   e))
   :hints (("Goal" :use ((:instance curve-g1-cyclic (p y1))
                         (:instance curve-g1-cyclic (p e))
                         (:instance rp5-unrecover-generic (g (mm-g1-gen))
                                    (d1 (dlog1 y1)) (de (dlog1 e)))
                         (:instance rp5-dlog1-equal-0 (p y1)))
            :in-theory (disable rp5-dlog1-equal-0)))))

(local
 (encapsulate
   ()
   (local (include-book "arithmetic-5/top" :dir :system))
   (defthm rp5-mod-small
     (implies (and (integerp x) (<= 0 x) (< x *mm-r*))
              (equal (mod x *mm-r*) x)))
   (defthm rp5-mod-bounds
     (implies (integerp x)
              (and (<= 0 (mod x *mm-r*))
                   (< (mod x *mm-r*) *mm-r*)))
     :rule-classes (:rewrite :linear))
   ;; ((x + y) mod r - y) mod r = x and ((x - y) mod r + y) mod r = x for a canonical x, in the
   ;; forms of the unmasked responses and the responses of unmasked masks.
   (defthm rp5-unmask-of-response-arith
     (implies (and (integerp x) (<= 0 x) (< x *mm-r*) (integerp y))
              (equal (mod (+ (- y) (mod (+ x y) *mm-r*)) *mm-r*) x)))
   (defthm rp5-response-of-unmask-arith
     (implies (and (integerp x) (<= 0 x) (< x *mm-r*) (integerp y))
              (equal (mod (+ y (mod (+ x (- y)) *mm-r*)) *mm-r*) x)))))

;; The entries of a list of canonical scalars, and a triple from its entries.
(local
 (defthm rp5-valid-scalars-car
   (implies (and (mm-valid-scalars l) (consp l))
            (and (integerp (car l)) (<= 0 (car l)) (< (car l) *mm-r*)))
   :hints (("Goal" :in-theory (enable mm-canonical-scalar)))))

(local
 (defthm rp5-valid-scalars-nth
   (implies (and (mm-valid-scalars l) (natp i) (< i (len l)))
            (and (integerp (nth i l)) (<= 0 (nth i l)) (< (nth i l) *mm-r*)))
   :hints (("Goal" :in-theory (enable mm-canonical-scalar nth)))))

(local
 (defthm rp5-triple-of-entries
   (implies (and (true-listp m) (equal (len m) 3))
            (equal (list (car m) (nth 1 m) (nth 2 m)) m))
   :hints (("Goal" :expand ((nth 1 m) (nth 2 m) (nth 1 (cdr m)))))))

;; ---------------------------------------------------------------------------------------------
;; psi recovers the openings and the masks

;; (Y0 b + Y1 s) - Y0 b = Y1 s, in both associations.
(local
 (defthm rp5-sub-cancel
   (implies (and (mm-g1p y0) (mm-g1p y1) (integerp b) (integerp s))
            (and (equal (mm-g1-add (mm-g1-add (mm-g1-mul y0 b) (mm-g1-mul y1 s))
                                   (mm-g1-neg (mm-g1-mul y0 b)))
                        (mm-g1-mul y1 s))
                 (equal (mm-g1-add (mm-g1-mul y0 b)
                                   (mm-g1-add (mm-g1-mul y1 s) (mm-g1-neg (mm-g1-mul y0 b))))
                        (mm-g1-mul y1 s))))
   :hints (("Goal" :in-theory (disable g1-algebra-rules)))))

(local
 (defthm rp5-open-of-opening
   (implies (and (mm-g1p y0) (mm-g1p y1) (not (equal y1 (mm-g1-identity)))
                 (integerp b) (mm-canonical-scalar s))
            (equal (rp-open-of (mm-g1-add (mm-g1-mul y0 b) (mm-g1-mul y1 s)) b y0 y1)
                   s))
   :hints (("Goal" :use (:instance rp5-recover)
            :in-theory (disable rp5-recover)))))

(local
 (defthm rp5-opening-of-open-of
   (implies (and (mm-g1p y0) (mm-g1p y1) (not (equal y1 (mm-g1-identity)))
                 (mm-g1p d) (integerp b))
            (equal (mm-g1-add (mm-g1-mul y0 b) (mm-g1-mul y1 (rp-open-of d b y0 y1)))
                   d))
   :hints (("Goal" :use (:instance rp5-unrecover (e (mm-g1-sub d (mm-g1-mul y0 b))))
            :in-theory (disable rp5-unrecover g1-algebra-rules)))))

(local (in-theory (disable rp-open-of)))

(local
 (defun rp5-ind-cnt (digits rands cnt)
   (if (zp cnt)
       (list digits rands)
     (rp5-ind-cnt (cdr digits) (cdr rands) (- cnt 1)))))

(local
 (defun rp5-ind-cnt-ds (ds digits cnt)
   (if (zp cnt)
       (list ds digits)
     (rp5-ind-cnt-ds (cdr ds) (cdr digits) (- cnt 1)))))

(local
 (defun rp5-ind-4 (digits rands masks)
   (if (endp digits)
       (list rands masks)
     (rp5-ind-4 (cdr digits) (cdr rands) (cdr masks)))))

(local
 (defthm rp5-opens-of-commitments
   (implies (and (mm-g1p y0) (mm-g1p y1) (not (equal y1 (mm-g1-identity)))
                 (integer-listp digits) (mm-valid-scalars rands)
                 (natp cnt) (<= cnt (len digits)) (<= cnt (len rands)))
            (equal (rp-opens-of (rp-digit-commitments digits rands y0 y1) digits y0 y1 cnt)
                   (take cnt rands)))
   :hints (("Goal" :induct (rp5-ind-cnt digits rands cnt)
            :in-theory (e/d (mm-canonical-scalar) (rp-digit-commitments-are-open-points))))))

(local
 (defthm rp5-unmask-of-responses
   (implies (and (integerp c) (integer-listp digits) (integer-listp rands) (rp-triples-p masks)
                 (<= (len digits) (len rands)) (equal (len masks) (len digits)))
            (equal (rp-unmask c digits rands (rp-responses c digits rands masks)) masks))
   :hints (("Goal" :induct (rp5-ind-4 digits rands masks)
            :in-theory (enable mm-canonical-scalar)))))

(local
 (defthm rp5-responses-of-unmask
   (implies (and (integerp c) (integer-listp digits) (integer-listp rands) (rp-triples-p zs)
                 (<= (len digits) (len rands)) (equal (len zs) (len digits)))
            (equal (rp-responses c digits rands (rp-unmask c digits rands zs)) zs))
   :hints (("Goal" :induct (rp5-ind-4 digits rands zs)
            :in-theory (enable mm-canonical-scalar)))))

(local
 (defthm rp5-unmask-shape
   (implies (and (integerp c) (integer-listp digits) (integer-listp rands) (rp-triples-p zs)
                 (<= (len digits) (len rands)) (<= (len digits) (len zs)))
            (and (rp-triples-p (rp-unmask c digits rands zs))
                 (equal (len (rp-unmask c digits rands zs)) (len digits))))
   :hints (("Goal" :induct (rp5-ind-4 digits rands zs)
            :in-theory (enable mm-canonical-scalar)))))

(local
 (defthm rp5-opens-of-shape
   (and (true-listp (rp-opens-of ds digits y0 y1 cnt))
        (mm-valid-scalars (rp-opens-of ds digits y0 y1 cnt))
        (equal (len (rp-opens-of ds digits y0 y1 cnt)) (nfix cnt)))
   :hints (("Goal" :in-theory (enable rp-open-of mm-canonical-scalar)))))

(local
 (defthm rp5-integerp-of-rp-partial
   (implies (and (integerp p) (integer-listp bases) (integer-listp rands)
                 (<= (len rands) (len bases)))
            (integerp (rp-partial p bases rands)))))

(local
 (defthm rp5-integer-listp-when-valid
   (implies (and (mm-valid-scalars x) (true-listp x))
            (integer-listp x))
   :hints (("Goal" :in-theory (enable mm-canonical-scalar)))))

(local
 (defthm rp5-integerp-of-mm-inverse
   (integerp (mm-inverse x))
   :rule-classes :type-prescription
   :hints (("Goal" :in-theory (enable mm-inverse)))))

(local
 (defthm rp5-len-of-append
   (equal (len (append a b)) (+ (len a) (len b)))))

(local
 (defthm rp5-take-of-append
   (implies (true-listp a)
            (equal (take (len a) (append a b)) a))))

(local
 (defthm rp5-valid-scalars-of-append
   (equal (mm-valid-scalars (append a b))
          (and (mm-valid-scalars a) (mm-valid-scalars b)))))

(local
 (defthm rp5-true-listp-of-append
   (equal (true-listp (append a b)) (true-listp b))))

;; rp-rands-of: the first k - 1 openings are the given ones; all are canonical.
(local
 (defthm rp5-rands-of-shape
   (implies (and (true-listp opens) (mm-valid-scalars opens) (integerp s)
                 (integer-listp bases) (consp bases)
                 (equal (len opens) (- (len bases) 1)))
            (and (true-listp (rp-rands-of bases s opens))
                 (mm-valid-scalars (rp-rands-of bases s opens))
                 (equal (len (rp-rands-of bases s opens)) (len bases))
                 (equal (take (- (len bases) 1) (rp-rands-of bases s opens)) opens)))
   :hints (("Goal" :use ((:instance rp5-integerp-of-rp-partial (p 0) (rands opens)))
            :in-theory (e/d (rp-rands-of mm-canonical-scalar) (rp5-integerp-of-rp-partial))))))

(local
 (defthm rp5-take-of-rands-of
   (implies (and (true-listp opens) (equal k (len opens)))
            (equal (take k (rp-rands-of bases s opens)) opens))
   :hints (("Goal" :in-theory (enable rp-rands-of)))))

(local
 (defthm rp5-pair-with-car
   (implies (and (true-listp u) (equal (len u) 2) (equal x (car u)))
            (equal (list x (nth 1 u)) u))
   :rule-classes nil
   :hints (("Goal" :expand ((nth 1 u))))))

;; ---------------------------------------------------------------------------------------------
;; The last digit commitment is determined by the others and the sum check

;; a and b agree at every index but the last.
(local
 (defun rp5-agree-but-last (a b)
   (if (or (endp a) (endp (cdr a)))
       t
     (and (equal (car a) (car b))
          (rp5-agree-but-last (cdr a) (cdr b))))))

(local
 (defun rp5-ind-dot (a b bs)
   (if (or (endp a) (endp b) (endp bs))
       (list a b bs)
     (rp5-ind-dot (cdr a) (cdr b) (cdr bs)))))

(local
 (defthm-m-lincomb rp5-add-cancel-lc
   :instance g1
   :hyps ((mm-g1p x) (mm-g1p y) (mm-g1p z))
   :given (((mm-g1-add x y) (mm-g1-add x z) 1))
   :concl (y z)))

(local
 (defthm rp5-g1-add-cancel-left
   (implies (and (mm-g1p x) (mm-g1p y) (mm-g1p z))
            (equal (equal (mm-g1-add x y) (mm-g1-add x z))
                   (equal y z)))
   :hints (("Goal" :use rp5-add-cancel-lc
            :in-theory (disable g1-algebra-rules)))))

(local
 (defthm rp5-len-positive-when-consp
   (implies (consp x) (< 0 (len x)))
   :rule-classes (:rewrite :linear)))

(local
 (defthm rp5-not-consp-when-len-small
   (implies (< (len x) 1) (not (consp x)))))

(local
 (defthm rp5-dot-of-atom
   (implies (not (consp ps))
            (equal (cd7-recompute-dot ps xs) (mm-g1-identity)))
   :hints (("Goal" :expand ((cd7-recompute-dot ps xs))))))

;; Points that agree but at the last index and have the same dot product with bases whose last
;; is invertible are equal.
(local
 (defthm rp5-dot-last-core
   (implies (and (mm-in-g1 a) (mm-in-g1 b) (true-listp a) (true-listp b)
                 (equal (len a) (len bs)) (equal (len b) (len bs)) (consp bs)
                 (integer-listp bs)
                 (rp5-agree-but-last a b)
                 (not (equal (mod (car (last bs)) *mm-r*) 0))
                 (equal (mm-dot a bs) (mm-dot b bs)))
            (equal a b))
   :rule-classes nil
   :hints (("Goal" :induct (rp5-ind-dot a b bs)
            :expand ((cd7-recompute-dot a bs) (cd7-recompute-dot b bs))))))

(local
 (defthm rp5-agree-of-take
   (implies (and (equal (len a) (len b)) (consp a)
                 (equal (take (- (len a) 1) a) (take (- (len a) 1) b)))
            (rp5-agree-but-last a b))
   :hints (("Goal" :induct (rp5-ind-dot a b b)
            :expand ((take (len (cdr a)) a) (take (len (cdr a)) b))))))

(local
 (defthm rp5-car-last-is-nth
   (implies (consp bs)
            (equal (car (last bs)) (nth (- (len bs) 1) bs)))))

(local
 (defthm rp5-dot-last-determined
   (implies (and (mm-in-g1 a) (mm-in-g1 b) (true-listp a) (true-listp b)
                 (consp bs) (integer-listp bs)
                 (equal (len a) (len bs)) (equal (len b) (len bs))
                 (equal (take (- (len bs) 1) a) tk)
                 (equal (take (- (len bs) 1) b) tk)
                 (not (equal (mod (nth (- (len bs) 1) bs) *mm-r*) 0))
                 (equal (mm-dot a bs) cp)
                 (equal (mm-dot b bs) cp))
            (equal a b))
   :rule-classes nil
   :hints (("Goal" :use (rp5-dot-last-core rp5-agree-of-take rp5-car-last-is-nth)
            :in-theory (disable rp5-agree-of-take rp5-car-last-is-nth rp5-agree-but-last
                                mm-dot)))))

;; The first cnt commitments recomputed from the openings psi finds are the given ones.
(local
 (defthm rp5-commitments-of-opens
   (implies (and (mm-g1p y0) (mm-g1p y1) (not (equal y1 (mm-g1-identity)))
                 (mm-in-g1 ds) (integer-listp digits)
                 (natp cnt) (<= cnt (len ds)) (<= cnt (len digits)))
            (equal (rp-digit-commitments (take cnt digits) (rp-opens-of ds digits y0 y1 cnt)
                                         y0 y1)
                   (take cnt ds)))
   :hints (("Goal" :induct (rp5-ind-cnt-ds ds digits cnt)
            :in-theory (disable rp-digit-commitments-are-open-points)))))

(local
 (defthm rp5-take-of-digit-commitments
   (implies (and (natp cnt) (<= cnt (len digits)))
            (equal (take cnt (rp-digit-commitments digits rands y0 y1))
                   (rp-digit-commitments (take cnt digits) (take cnt rands) y0 y1)))
   :hints (("Goal" :induct (rp5-ind-cnt digits rands cnt)
            :in-theory (disable rp-digit-commitments-are-open-points)))))

;; ---------------------------------------------------------------------------------------------
;; The two directions

(local (in-theory (disable mm-commitment-generators (:e mm-commitment-generators)
                           (:e mm-create-generators))))

(local
 (defthm rp5-integerp-of-weighted-sum
   (implies (and (integer-listp a) (integer-listp b))
            (integerp (rp-weighted-sum a b)))))

(local
 (defthm rp5-pair-of-entries
   (implies (and (true-listp u) (equal (len u) 2))
            (equal (list (car u) (nth 1 u)) u))
   :hints (("Goal" :expand ((nth 1 u))))))

(local
 (defthm rp5-integer-listp-when-bits
   (implies (rp-bit-vector-p b)
            (and (integer-listp b) (true-listp b)))))

(local
 (encapsulate
   ()
   (local (include-book "kestrel/arithmetic-light/integer-length" :dir :system))
   (defthm rp5-posp-of-integer-length
     (implies (and (integerp n) (<= 1 n))
              (posp (integer-length n))))
   (defthm rp5-integer-length-positive
     (implies (and (integerp n) (<= 1 n))
              (< 0 (integer-length n)))
     :rule-classes (:rewrite :linear))))

;; The facts about n, the bases and the digits that every direction uses.
(local
 (defthm rp5-setting
   (implies (and (integerp n) (<= 1 n) (< n (expt 2 32)) (natp v) (<= v n))
            (let ((bs (rp-range-bases n))
                  (k (integer-length n)))
              (and (consp bs)
                   (integer-listp bs)
                   (equal (len bs) k)
                   (posp k)
                   (not (equal (mod (nth (- k 1) bs) *mm-r*) 0))
                   (rp-bit-vector-p (rp-range-digits v n))
                   (integer-listp (rp-range-digits v n))
                   (true-listp (rp-range-digits v n))
                   (equal (len (rp-range-digits v n)) k)
                   (equal (rp-weighted-sum (rp-range-digits v n) bs) v))))
   :rule-classes nil
   :hints (("Goal" :use (rp-1-digits rp-range-bases-shape
                         (:instance rp-1-bases-small (i (- (integer-length n) 1))))
            :in-theory (e/d (rp5-mod-small) (rp-range-bases rp-range-digits integer-length
                                                            rp-range-bases-shape))))))

;; Phi maps the randomness into S.
(local
 (defthm rp5-phi-in-s
   (implies (and (integerp n) (<= 1 n) (< n (expt 2 32)) (natp v) (<= v n)
                 (mm-canonical-scalar s) (mm-canonical-scalar c)
                 (mm-g1p y0) (mm-g1p y1)
                 (rp-randomness-p u n))
            (rp-transcript-p (rp-phi c v n s y0 y1 u)
                             (mm-g1-add (mm-g1-mul y0 v) (mm-g1-mul y1 s))
                             n))
   :hints (("Goal"
            :use (rp5-setting
                  (:instance rp5-rands-of-shape (bases (rp-range-bases n)) (opens (nth 0 u)))
                  (:instance rp-rands-of-sum (bases (rp-range-bases n)) (opens (nth 0 u)))
                  (:instance rp-honest-dot (digits (rp-range-digits v n))
                             (rands (rp-rands-of (rp-range-bases n) s (nth 0 u)))
                             (bs (rp-range-bases n)))
                  (:instance g1-smul-mod-equal (p y1)
                             (a (rp-weighted-sum (rp-rands-of (rp-range-bases n) s (nth 0 u))
                                                 (rp-range-bases n)))
                             (b s))
                  (:instance rp-responses-shape (digits (rp-range-digits v n))
                             (rands (rp-rands-of (rp-range-bases n) s (nth 0 u)))
                             (masks (nth 1 u))))
            :in-theory (e/d (mm-canonical-scalar)
                            (rp5-rands-of-shape rp-rands-of-sum rp-honest-dot
                             rp-responses-shape rp-range-bases rp-range-digits rp-rands-of
                             rp-digit-commitments rp-responses integer-length mm-dot
                             rp-digit-commitments-are-open-points g1-algebra-rules))))))

;; psi(Phi(u)) = u.
(local
 (defthm rp5-psi-of-phi
   (implies (and (integerp n) (<= 1 n) (< n (expt 2 32)) (natp v) (<= v n)
                 (mm-canonical-scalar s) (mm-canonical-scalar c)
                 (mm-g1p y0) (mm-g1p y1) (not (equal y1 (mm-g1-identity)))
                 (rp-randomness-p u n))
            (equal (rp-psi c v n s y0 y1 (rp-phi c v n s y0 y1 u)) u))
   :hints (("Goal"
            :use (rp5-setting
                  (:instance rp5-rands-of-shape (bases (rp-range-bases n)) (opens (nth 0 u)))
                  (:instance rp5-opens-of-commitments
                             (digits (rp-range-digits v n))
                             (rands (rp-rands-of (rp-range-bases n) s (nth 0 u)))
                             (cnt (- (integer-length n) 1)))
                  (:instance rp5-unmask-of-responses
                             (digits (rp-range-digits v n))
                             (rands (rp-rands-of (rp-range-bases n) s (nth 0 u)))
                             (masks (nth 1 u))))
            :in-theory (e/d (mm-canonical-scalar)
                            (rp5-rands-of-shape rp5-opens-of-commitments rp5-unmask-of-responses
                             rp-range-bases rp-range-digits rp-rands-of rp-digit-commitments
                             rp-responses rp-unmask rp-opens-of integer-length
                             rp-digit-commitments-are-open-points))))))

;; psi maps S into the randomness.
(local
 (defthm rp5-psi-in-randomness
   (implies (and (integerp n) (<= 1 n) (< n (expt 2 32)) (natp v) (<= v n)
                 (mm-canonical-scalar s) (mm-canonical-scalar c)
                 (rp-transcript-p tr cp n))
            (rp-randomness-p (rp-psi c v n s y0 y1 tr) n))
   :hints (("Goal"
            :use (rp5-setting
                  (:instance rp5-rands-of-shape (bases (rp-range-bases n))
                             (opens (rp-opens-of (nth 0 tr) (rp-range-digits v n) y0 y1
                                                 (+ -1 (integer-length n)))))
                  (:instance rp5-unmask-shape
                             (digits (rp-range-digits v n))
                             (rands (rp-rands-of (rp-range-bases n) s
                                                 (rp-opens-of (nth 0 tr) (rp-range-digits v n)
                                                              y0 y1 (+ -1 (integer-length n)))))
                             (zs (nth 1 tr))))
            :in-theory (e/d (mm-canonical-scalar)
                            (rp5-rands-of-shape rp5-unmask-shape rp-range-bases
                             rp-range-digits rp-rands-of rp-unmask rp-opens-of
                             integer-length))))))

;; Phi(psi(t)) = t.
(local
 (defthm rp5-phi-of-psi
   (implies (and (integerp n) (<= 1 n) (< n (expt 2 32)) (natp v) (<= v n)
                 (mm-canonical-scalar s) (mm-canonical-scalar c)
                 (mm-g1p y0) (mm-g1p y1) (not (equal y1 (mm-g1-identity)))
                 (rp-transcript-p tr (mm-g1-add (mm-g1-mul y0 v) (mm-g1-mul y1 s)) n))
            (equal (rp-phi c v n s y0 y1 (rp-psi c v n s y0 y1 tr)) tr))
   :hints (("Goal"
            :use (rp5-setting
                  (:instance rp5-psi-in-randomness
                             (cp (mm-g1-add (mm-g1-mul y0 v) (mm-g1-mul y1 s))))
                  (:instance rp5-phi-in-s (u (rp-psi c v n s y0 y1 tr)))
                  (:instance rp5-rands-of-shape (bases (rp-range-bases n))
                             (opens (rp-opens-of (nth 0 tr) (rp-range-digits v n) y0 y1
                                                 (+ -1 (integer-length n)))))
                  (:instance rp5-commitments-of-opens
                             (ds (nth 0 tr)) (digits (rp-range-digits v n))
                             (cnt (+ -1 (integer-length n))))
                  (:instance rp5-dot-last-determined
                             (a (rp-digit-commitments
                                 (rp-range-digits v n)
                                 (rp-rands-of (rp-range-bases n) s
                                              (rp-opens-of (nth 0 tr) (rp-range-digits v n)
                                                           y0 y1 (+ -1 (integer-length n))))
                                 y0 y1))
                             (b (nth 0 tr))
                             (bs (rp-range-bases n))
                             (tk (take (+ -1 (integer-length n)) (nth 0 tr)))
                             (cp (mm-g1-add (mm-g1-mul y0 v) (mm-g1-mul y1 s))))
                  (:instance rp5-pair-with-car
                             (u tr)
                             (x (rp-digit-commitments
                                 (rp-range-digits v n)
                                 (rp-rands-of (rp-range-bases n) s
                                              (rp-opens-of (nth 0 tr) (rp-range-digits v n)
                                                           y0 y1 (+ -1 (integer-length n))))
                                 y0 y1)))
                  (:instance rp5-responses-of-unmask
                             (digits (rp-range-digits v n))
                             (rands (rp-rands-of (rp-range-bases n) s
                                                 (rp-opens-of (nth 0 tr) (rp-range-digits v n)
                                                              y0 y1 (+ -1 (integer-length n)))))
                             (zs (nth 1 tr))))
            :in-theory (e/d (mm-canonical-scalar)
                            (rp5-psi-in-randomness rp5-phi-in-s rp5-rands-of-shape
                             rp5-commitments-of-opens rp5-responses-of-unmask
                             rp-range-bases rp-range-digits rp-rands-of rp-digit-commitments
                             rp-responses rp-unmask rp-opens-of integer-length mm-dot
                             rp-digit-commitments-are-open-points rp-randomness-p))))))

;; =============================================================================================
;; RP-5
;; =============================================================================================

(defthm rp-5-privacy
  (implies (and (integerp n) (<= 1 n) (< n (expt 2 32))
                (natp v) (<= v n)
                (mm-canonical-scalar s) (mm-canonical-scalar c)
                (mm-g1p y0) (mm-g1p y1) (not (equal y1 (mm-g1-identity))))
           (let ((cp (mm-g1-add (mm-g1-mul y0 v) (mm-g1-mul y1 s))))
             (and (implies (rp-randomness-p u n)
                           (and (rp-transcript-p (rp-phi c v n s y0 y1 u) cp n)
                                (equal (rp-psi c v n s y0 y1 (rp-phi c v n s y0 y1 u)) u)))
                  (implies (rp-transcript-p tr cp n)
                           (and (rp-randomness-p (rp-psi c v n s y0 y1 tr) n)
                                (equal (rp-phi c v n s y0 y1 (rp-psi c v n s y0 y1 tr)) tr))))))
  :rule-classes nil
  :hints (("Goal" :use (rp5-phi-in-s rp5-psi-of-phi
                        (:instance rp5-psi-in-randomness
                                   (cp (mm-g1-add (mm-g1-mul y0 v) (mm-g1-mul y1 s))))
                        rp5-phi-of-psi)
           :in-theory (disable rp5-phi-in-s rp5-psi-of-phi rp5-psi-in-randomness rp5-phi-of-psi
                               rp-phi rp-psi rp-randomness-p rp-transcript-p))))

(local
 (defthm rp5-gen-tuple-is-phi
   (let* ((gens (mm-commitment-generators *mm-api-id*))
          (k (integer-length n))
          (tp (rp-gen-tuple inst n v s binding rng))
          (u (list (mm-calculate-random-scalars (- k 1) rng)
                   (rp-masks k (nthcdr (- k 1) rng)))))
     (implies (and (integerp n) (<= 1 n))
              (equal tp
                     (cons (nth 0 tp)
                           (rp-phi (nth 0 tp) v n s (nth 0 gens) (nth 1 gens) u)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (rp-gen-tuple rp-phi rp-digit-rands-is-rands-of)
                                   (rp-range-challenge rp-challenge-input rp-digit-commitments
                                    rp-responses rp-rands-of rp-range-digits rp-range-bases
                                    mm-calculate-random-scalars rp-masks rp-a-points
                                    rp-b-points integer-length))))))

(local
 (defthm rp5-randomness-of-gen
   (let ((k (integer-length n)))
     (implies (and (integerp n) (<= 1 n))
              (rp-randomness-p (list (mm-calculate-random-scalars (- k 1) rng)
                                     (rp-masks k (nthcdr (- k 1) rng)))
                               n)))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable mm-calculate-random-scalars rp-masks integer-length)))))

(local
 (defthm rp5-equal-chain
   (implies (and (equal a b) (equal b c))
            (equal a c))
   :rule-classes nil))

;; The link to the procedure: whenever range_proof_gen returns a proof (for an integer s), its
;; parse is (c, Phi_c(u)) with c its challenge and u the scalars it drew, and u is randomness.
(defthm rp-5-gen
  (let* ((gens (mm-commitment-generators *mm-api-id*))
         (k (integer-length n))
         (proof (rp-range-proof-gen inst n v s binding rng))
         (c (nth 0 (rp-gen-tuple inst n v s binding rng)))
         (u (list (mm-calculate-random-scalars (- k 1) rng)
                  (rp-masks k (nthcdr (- k 1) rng)))))
    (implies (and (not (mm-failp proof)) (integerp s))
             (and (rp-randomness-p u n)
                  (equal (rp-parse-proof proof k)
                         (cons c (rp-phi c v n s (nth 0 gens) (nth 1 gens) u))))))
  :rule-classes nil
  :hints (("Goal"
           :use (rp-6-gen-parse rp-6-gen-encoding rp5-gen-tuple-is-phi rp5-randomness-of-gen
                 (:instance rp5-equal-chain
                            (a (rp-parse-proof (rp-range-proof-gen inst n v s binding rng)
                                               (integer-length n)))
                            (b (rp-gen-tuple inst n v s binding rng))
                            (c (cons (nth 0 (rp-gen-tuple inst n v s binding rng))
                                     (rp-phi (nth 0 (rp-gen-tuple inst n v s binding rng))
                                             v n s
                                             (nth 0 (mm-commitment-generators *mm-api-id*))
                                             (nth 1 (mm-commitment-generators *mm-api-id*))
                                             (list (mm-calculate-random-scalars
                                                    (- (integer-length n) 1) rng)
                                                   (rp-masks (integer-length n)
                                                             (nthcdr (- (integer-length n) 1)
                                                                     rng))))))))
           :in-theory (theory 'minimal-theory))))
