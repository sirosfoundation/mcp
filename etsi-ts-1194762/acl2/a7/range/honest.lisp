; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Honest transcripts of the range proof (Annex A clause A.7.3.3, range_proof_gen): the algebra of
; its values, the non-vacuity witnesses of RP-4, and the facts that RP-3
; (./completeness.lisp) builds on.
;
; RP-4 non-vacuity: "for every integer 1 <= n < 2^32, 0 <= v <= n, canonical s,
; canonical masks and openings, and canonical c != c', if the generators succeed, the honest
; tuples (c, D, rp-responses(c, ...)) and (c', D, rp-responses(c', ...)) encoded with
; rp-proof-to-octets satisfy every hypothesis with C' = Y0 v + Y1 s, and the extractor returns
; the honest digits and openings (so the first disjunct holds); for rp-4-no-wrap the witness adds
; a natural lo with lo + n < r, D = C' + Y0 lo, m = lo + v and s' = s, which satisfy (4)'s
; hypotheses (and m = lo + v holds). ... the core lemma is also stated for arbitrary points Y0,
; Y1, where the witness is unconditional."
;  - rp-4-witness: the honest proofs (rp-honest-proof: range_proof_gen's values with the challenge
;    given) at c and c' meet every hypothesis of rp-4-extraction, and the extractor returns the
;    honest digits (all bits, v = sum beta_i b_i) and openings (sum beta_i s_i = s mod r). The
;    masks and openings are those range_proof_gen draws from any randomness RNG (canonical by
;    construction); s is any integer (a scalar);
;  - rp-4-witness-both-bits: the instance n = 2, v = 1 (k = 2, digits (1 0): both bit values);
;  - rp-4-no-wrap-witness: the hypotheses (4) of rp-4-no-wrap, with s' = s mod r;
;  - rp-4-core-witness: for arbitrary points Y0, Y1 (no generator hypothesis), the honest values
;    meet rp-4-core's hypotheses and the extractor returns the honest triples.

(in-package "ETSI-CD")

(include-book "extraction")

;; CoreSign's A (mm/core.lisp) folds P * inverse(u + v) into mm-bbs12-a; not wanted here.
(local (in-theory (disable mm-core-sign-a)))

(local
 (defun rp-ind-3 (ds zs zs2)
   (if (endp ds)
       (list zs zs2)
     (rp-ind-3 (cdr ds) (cdr zs) (cdr zs2)))))

(local (in-theory (disable mm-commitment-generators (:e mm-commitment-generators)
                           (:e mm-create-generators))))

;; =============================================================================================
;; Honest transcripts (A.7.3.3): the algebra of range_proof_gen's values, used by RP-4's
;; non-vacuity witness and by RP-3 (./completeness.lisp)
;; =============================================================================================

;; The honest triples (b_i, s_i, t_i) = (digits[i], digit_rands[i], (1 - digits[i]) digit_rands[i]
;; mod r): what the extractor returns on honest transcripts.
(defun rp-honest-triples (digits rands)
  (if (endp digits)
      nil
    (cons (list (car digits) (car rands) (mod (* (- 1 (car digits)) (car rands)) *mm-r*))
          (rp-honest-triples (cdr digits) (cdr rands)))))

(defthm rp-digit-commitments-are-open-points
  (equal (rp-digit-commitments digits rands y0 y1)
         (rp-open-points (rp-honest-triples digits rands) y0 y1))
  :hints (("Goal" :induct (rp-honest-triples digits rands))))

(in-theory (disable rp-digit-commitments-are-open-points))

(defthm rp-bits-of-honest-triples
  (implies (true-listp digits)
           (equal (rp-bits-of (rp-honest-triples digits rands)) digits)))

(defthm rp-len-of-honest-triples
  (equal (len (rp-honest-triples digits rands)) (len digits)))

;; ---------------------------------------------------------------------------------------------
;; The recomputed first messages of honest responses

;; A_i: Y0 z_b + Y1 z_s - D c = Y0 rho + Y1 sigma for D = Y0 b + Y1 s.
(defthm rp-honest-a-digit
  (implies (and (mm-g1p y0) (mm-g1p y1)
                (integerp b) (integerp s) (integerp rho) (integerp sigma) (integerp c))
           (equal (mm-g1-add (mm-g1-add (mm-g1-mul y0 (mod (+ rho (* c b)) *mm-r*))
                                        (mm-g1-mul y1 (mod (+ sigma (* c s)) *mm-r*)))
                             (mm-g1-neg (mm-g1-mul (mm-g1-add (mm-g1-mul y0 b)
                                                              (mm-g1-mul y1 s))
                                                   c)))
                  (mm-g1-add (mm-g1-mul y0 rho) (mm-g1-mul y1 sigma))))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable g1-algebra-rules))))

;; B_i: D (z_b - c) + Y1 z_t = D rho + Y1 tau for D = Y0 b + Y1 s and a bit b.
(defthm rp-honest-b-digit
  (implies (and (mm-g1p y0) (mm-g1p y1)
                (or (equal b 0) (equal b 1))
                (integerp s) (integerp rho) (integerp tau) (integerp c))
           (let ((d (mm-g1-add (mm-g1-mul y0 b) (mm-g1-mul y1 s))))
             (equal (mm-g1-add (mm-g1-mul d (- (mod (+ rho (* c b)) *mm-r*) c))
                               (mm-g1-mul y1 (mod (+ tau (* c (mod (* (- 1 b) s) *mm-r*)))
                                                  *mm-r*)))
                    (mm-g1-add (mm-g1-mul d rho) (mm-g1-mul y1 tau)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable g1-algebra-rules))))

(local
 (defun rp-ind-4 (digits rands masks)
   (if (endp digits)
       (list rands masks)
     (rp-ind-4 (cdr digits) (cdr rands) (cdr masks)))))

;; The recomputed A_points of honest responses are the A_points of range_proof_gen.
(defthm rp-honest-recompute-a
  (implies (and (mm-g1p y0) (mm-g1p y1) (integerp c)
                (integer-listp digits) (integer-listp rands) (rp-triples-p masks)
                (<= (len digits) (len rands)) (equal (len masks) (len digits)))
           (equal (rp-recompute-a (rp-digit-commitments digits rands y0 y1)
                                  (rp-responses c digits rands masks)
                                  c y0 y1)
                  (rp-a-points masks y0 y1)))
  :hints (("Goal" :induct (rp-ind-4 digits rands masks)
           :in-theory (disable rp-triple-p rp-digit-commitments-are-open-points))
          (and stable-under-simplificationp
               '(:use ((:instance rp-honest-a-digit
                                  (b (car digits)) (s (car rands))
                                  (rho (car (car masks))) (sigma (nth 1 (car masks)))))
                 :in-theory (disable rp-triple-p rp-digit-commitments-are-open-points
                                     g1-algebra-rules)))))

;; The recomputed B_points of honest responses on bits are the B_points of range_proof_gen.
(defthm rp-honest-recompute-b
  (implies (and (mm-g1p y0) (mm-g1p y1) (integerp c)
                (rp-bit-vector-p digits) (integer-listp rands) (rp-triples-p masks)
                (<= (len digits) (len rands)) (<= (len digits) (len masks)))
           (equal (rp-recompute-b (rp-digit-commitments digits rands y0 y1)
                                  (rp-responses c digits rands masks)
                                  c y1)
                  (rp-b-points (rp-digit-commitments digits rands y0 y1) masks y1)))
  :hints (("Goal" :induct (rp-ind-4 digits rands masks)
           :in-theory (disable rp-triple-p rp-digit-commitments-are-open-points))
          (and stable-under-simplificationp
               '(:use ((:instance rp-honest-b-digit
                                  (b (car digits)) (s (car rands))
                                  (rho (car (car masks))) (tau (nth 2 (car masks)))))
                 :in-theory (disable rp-triple-p rp-digit-commitments-are-open-points
                                     g1-algebra-rules)))))

;; ---------------------------------------------------------------------------------------------
;; The openings sum to s: sum beta_i digit_rands[i] = s mod r (A.7.3.3, the last opening)

;; Modular arithmetic with a modulus m > 0, one fact per encapsulate (arithmetic-5 locally).
(local
 (encapsulate
   ()
   (local (include-book "arithmetic-5/top" :dir :system))
   (defthm rp-integerp-mod-m
     (implies (and (integerp x) (integerp m) (< 0 m))
              (integerp (mod x m)))
     :rule-classes nil)
   (defthm rp-mod-r-bounds
     (implies (integerp x)
              (and (<= 0 (mod x *mm-r*)) (< (mod x *mm-r*) *mm-r*)))
     :rule-classes :linear)))
(local
 (encapsulate
   ()
   (local (include-book "arithmetic-5/top" :dir :system))
   (defthm rp-mod-plus-mod-left
     (implies (and (integerp a) (integerp w) (integerp m) (< 0 m))
              (equal (mod (+ (mod a m) w) m) (mod (+ a w) m))))))

(local
 (encapsulate
   ()
   (local (include-book "arithmetic-5/top" :dir :system))
   (defthm rp-mod-plus-mod-right
     (implies (and (integerp a) (integerp w) (integerp m) (< 0 m))
              (equal (mod (+ w (mod a m)) m) (mod (+ w a) m))))))

(local
 (encapsulate
   ()
   (local (include-book "arithmetic-5/top" :dir :system))
   ;; (w + b (x mod m)) mod m = (w + b x) mod m.
   (defthm rp-m1
     (implies (and (integerp w) (integerp b) (integerp x) (integerp m) (< 0 m))
              (equal (mod (+ w (* b (mod x m))) m) (mod (+ w (* b x)) m)))
     :rule-classes nil)))

(local
 (encapsulate
   ()
   (local (include-book "arithmetic-5/top" :dir :system))
   ;; (w + (s - (w mod m))) mod m = s mod m.
   (defthm rp-m4
     (implies (and (integerp w) (integerp s) (integerp m) (< 0 m))
              (equal (mod (+ w (- s (mod w m))) m) (mod s m)))
     :rule-classes nil)))

(local
 (encapsulate
   ()
   (local (include-book "arithmetic-5/top" :dir :system))
   (defthm rp-m2
     (equal (+ w (* beta (* d i))) (+ w (* d (* beta i))))
     :rule-classes nil)))

(local
 (defthm rp-mod-congruence
   (implies (equal a b)
            (equal (mod a m) (mod b m)))
   :rule-classes nil))

(local
 (defthm rp-mod-one-congruence
   (implies (equal e 1)
            (equal (mod (+ w (* d e)) m) (mod (+ w d) m)))
   :rule-classes nil))

(local
 (defthm rp-equal-chain-5
   (implies (and (equal a b) (equal b c) (equal c d) (equal d e) (equal e f))
            (equal a f))
   :rule-classes nil))

;; W + beta ((s - (W mod m)) i mod m) = s (mod m) when beta i = 1 (mod m).
(local
 (defthm rp-last-opening-arith
   (implies (and (integerp w) (integerp beta) (integerp s) (integerp i)
                 (integerp m) (< 0 m) (equal (mod (* beta i) m) 1))
            (equal (mod (+ w (* beta (mod (* (- s (mod w m)) i) m))) m)
                   (mod s m)))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance rp-integerp-mod-m (x w))
                  (:instance rp-m1 (b beta) (x (* (- s (mod w m)) i)))
                  (:instance rp-m2 (d (- s (mod w m))))
                  (:instance rp-mod-congruence
                             (a (+ w (* beta (* (- s (mod w m)) i))))
                             (b (+ w (* (- s (mod w m)) (* beta i)))))
                  (:instance rp-m1 (b (- s (mod w m))) (x (* beta i)))
                  (:instance rp-mod-one-congruence (d (- s (mod w m))) (e (mod (* beta i) m)))
                  rp-m4
                  (:instance rp-equal-chain-5
                             (a (mod (+ w (* beta (mod (* (- s (mod w m)) i) m))) m))
                             (b (mod (+ w (* beta (* (- s (mod w m)) i))) m))
                             (c (mod (+ w (* (- s (mod w m)) (* beta i))) m))
                             (d (mod (+ w (* (- s (mod w m)) (mod (* beta i) m))) m))
                             (e (mod (+ w (- s (mod w m))) m))
                             (f (mod s m))))
            :in-theory (theory 'minimal-theory)))))

(local
 (defthm rp-integerp-of-weighted-sum
   (implies (and (integer-listp a) (integer-listp b) (<= (len a) (len b)))
            (integerp (rp-weighted-sum a b)))
   :hints (("Goal" :induct (rp-ind-3 a b b)))))

(local
 (defthm rp-mod-of-canonical
   (implies (and (integerp p) (<= 0 p) (< p *mm-r*))
            (equal (mod p *mm-r*) p))
   :hints (("Goal" :use (:instance rp-canonical-of-mod (x p))
            :in-theory (e/d (mm-canonical-scalar) (rp-canonical-of-mod))))))

;; partial = (p + sum beta_i rands_i) mod r, for a canonical start p.
(local
 (defthm rp-partial-is-mod-sum
   (implies (and (integerp p) (<= 0 p) (< p *mm-r*)
                 (integer-listp bases) (integer-listp rands)
                 (<= (len rands) (len bases)))
            (equal (rp-partial p bases rands)
                   (mod (+ p (rp-weighted-sum rands bases)) *mm-r*)))
   :hints (("Goal" :induct (rp-partial p bases rands)))))

(local
 (defthm rp-integerp-of-rp-partial
   (implies (and (integerp p) (integer-listp bases) (integer-listp rands)
                 (<= (len rands) (len bases)))
            (integerp (rp-partial p bases rands)))))

(local
 (defthm rp-weighted-sum-of-append-1
   (implies (and (integer-listp bases) (< (len a) (len bases)))
            (equal (rp-weighted-sum (append a (list x)) bases)
                   (+ (rp-weighted-sum a bases) (* x (nth (len a) bases)))))
   :hints (("Goal" :induct (rp-ind-3 a bases bases)))))

;; A.7.3.3's openings from the first k - 1 of them: the last makes sum beta_i s_i = s (mod r).
;; range_proof_gen's digit_rands are rp-rands-of on the scalars it draws.
(defun rp-rands-of (bases s opens)
  (append opens
          (list (mod (* (- s (rp-partial 0 bases opens))
                        (mm-inverse (nth (- (len bases) 1) bases)))
                     *mm-r*))))

(defthm rp-digit-rands-is-rands-of
  (equal (rp-digit-rands bases s rng)
         (rp-rands-of bases s (mm-calculate-random-scalars (- (len bases) 1) rng)))
  :hints (("Goal" :in-theory (enable rp-digit-rands))))

(local
 (defthm rp-integerp-of-nth-of-integer-list
   (implies (and (integer-listp l) (natp i) (< i (len l)))
            (integerp (nth i l)))
   :hints (("Goal" :in-theory (enable nth)))))

;; The openings sum to s (mod r), weighted with the bases, when the last base is invertible
;; (beta_(k-1) != 0 mod r; n < 2^32 gives it).
(defthm rp-rands-of-sum
  (implies (and (integerp s) (integer-listp bases) (consp bases)
                (integer-listp opens) (equal (len opens) (- (len bases) 1))
                (not (equal (mod (nth (- (len bases) 1) bases) *mm-r*) 0)))
           (equal (mod (rp-weighted-sum (rp-rands-of bases s opens) bases) *mm-r*)
                  (mod s *mm-r*)))
  :hints (("Goal" :use ((:instance rp-last-opening-arith
                                   (w (rp-weighted-sum opens bases))
                                   (beta (nth (- (len bases) 1) bases))
                                   (i (mm-inverse (nth (- (len bases) 1) bases)))
                                   (m *mm-r*))
                        (:instance zr-inv-correct (s (nth (- (len bases) 1) bases)))
                        (:instance rp-integerp-of-weighted-sum (a opens) (b bases))
                        (:instance rp-integerp-of-nth-of-integer-list
                                   (l bases) (i (- (len bases) 1))))
           :in-theory (e/d (rp-rands-of mm-inverse-is-zr-inv)
                           (zr-inv-correct rp-integerp-of-weighted-sum
                                           rp-integerp-of-nth-of-integer-list)))))

(defthm rp-digit-rands-sum
  (implies (and (integerp s) (integer-listp bases) (consp bases)
                (not (equal (mod (nth (- (len bases) 1) bases) *mm-r*) 0)))
           (equal (mod (rp-weighted-sum (rp-digit-rands bases s rng) bases) *mm-r*)
                  (mod s *mm-r*)))
  :hints (("Goal" :in-theory (disable rp-rands-of))))

(in-theory (disable rp-digit-rands-is-rands-of))

;; ---------------------------------------------------------------------------------------------
;; The extractor on honest responses returns the honest triples

(local
 (encapsulate
   ()
   (local (include-book "arithmetic-5/top" :dir :system))
   (local
    (defthm rp-mod-times-mod
      (implies (and (integerp a) (integerp b) (integerp m) (< 0 m))
               (equal (mod (* (mod a m) b) m) (mod (* a b) m)))))
   (local
    (defthm rp-mod-diff-mods
      (implies (and (integerp p) (integerp q) (integerp m) (< 0 m))
               (equal (mod (- (mod p m) (mod q m)) m) (mod (- p q) m)))))
   ;; ((p mod m) - (q mod m)) i = (p - q) i (mod m).
   (defthm rp-step-a
     (implies (and (integerp p) (integerp q) (integerp i) (integerp m) (< 0 m))
              (equal (mod (* (- (mod p m) (mod q m)) i) m)
                     (mod (* (- p q) i) m)))
     :rule-classes nil
     :hints (("Goal" :use ((:instance rp-mod-times-mod (a (- (mod p m) (mod q m))) (b i))
                           (:instance rp-mod-times-mod (a (- p q)) (b i))
                           rp-mod-diff-mods)
              :in-theory (disable rp-mod-times-mod rp-mod-diff-mods))))
   ;; (u y) i = y (mod m) when u i = 1 (mod m).
   (defthm rp-step-c
     (implies (and (integerp u) (integerp y) (integerp i) (integerp m) (< 0 m)
                   (equal (mod (* u i) m) 1))
              (equal (mod (* (* u y) i) m) (mod y m)))
     :rule-classes nil
     :hints (("Goal" :use ((:instance rp-mod-times-mod (a (* u i)) (b y)))
              :in-theory (disable rp-mod-times-mod))))
   ;; (x + c y) - (x + c' y) = (c - c') y.
   (defthm rp-ring-diff
     (equal (- (+ x (* c y)) (+ x (* c2 y))) (* (- c c2) y))
     :rule-classes nil)))

(local
 (defthm rp-mod-times-congruence
   (implies (equal a b)
            (equal (mod (* a i) m) (mod (* b i) m)))
   :rule-classes nil))

(local
 (defthm rp-equal-chain
   (implies (and (equal a b) (equal b c) (equal c d))
            (equal a d))
   :rule-classes nil))

(local
 (defthm rp-extract-honest-arith
   (implies (and (integerp x) (integerp y) (integerp c) (integerp c2) (integerp i)
                 (integerp m) (< 0 m) (equal (mod (* (- c c2) i) m) 1))
            (equal (mod (* (- (mod (+ x (* c y)) m) (mod (+ x (* c2 y)) m)) i) m)
                   (mod y m)))
   :rule-classes nil
   :hints (("Goal" :use ((:instance rp-step-a (p (+ x (* c y))) (q (+ x (* c2 y))))
                         rp-ring-diff
                         (:instance rp-mod-times-congruence
                                    (a (- (+ x (* c y)) (+ x (* c2 y))))
                                    (b (* (- c c2) y)))
                         (:instance rp-step-c (u (- c c2)))
                         (:instance rp-equal-chain
                                    (a (mod (* (- (mod (+ x (* c y)) m) (mod (+ x (* c2 y)) m))
                                               i)
                                            m))
                                    (b (mod (* (- (+ x (* c y)) (+ x (* c2 y))) i) m))
                                    (c (mod (* (* (- c c2) y) i) m))
                                    (d (mod y m))))
            :in-theory (theory 'minimal-theory)))))

(local
 (defthm rp-extract-scalar-of-responses
   (implies (and (integerp x) (integerp y) (integerp c) (integerp c2)
                 (not (equal (mod (- c c2) *mm-r*) 0)))
            (equal (cd10-extract-scalar (mod (+ x (* c y)) *mm-r*) (mod (+ x (* c2 y)) *mm-r*)
                                        c c2)
                   (mod y *mm-r*)))
   :hints (("Goal" :use ((:instance rp-extract-honest-arith
                                    (i (mm-inverse (- c c2))) (m *mm-r*))
                         (:instance zr-inv-correct (s (- c c2))))
            :in-theory (e/d (cd10-extract-scalar mm-inverse-is-zr-inv) (zr-inv-correct))))))

(defthm rp-digit-rands-valid
  (implies (and (integerp s) (integer-listp bases) (consp bases))
           (mm-valid-scalars (rp-digit-rands bases s rng)))
  :hints (("Goal" :use ((:instance rp-integerp-of-rp-partial
                                   (p 0)
                                   (rands (mm-calculate-random-scalars (+ -1 (len bases))
                                                                       rng))))
           :in-theory (e/d (rp-digit-rands) (rp-integerp-of-rp-partial)))))

(local
 (defthm rp-mod-when-canonical
   (implies (mm-canonical-scalar x)
            (equal (mod x *mm-r*) x))
   :hints (("Goal" :in-theory (enable mm-canonical-scalar)))))

(local
 (defthm rp-mod-of-bit
   (implies (or (equal b 0) (equal b 1))
            (equal (mod b *mm-r*) b))))

(defthm rp-extract-of-honest-responses
  (implies (and (integerp c) (integerp c2) (not (equal (mod (- c c2) *mm-r*) 0))
                (mm-valid-scalars digits) (mm-valid-scalars rands) (rp-triples-p masks)
                (<= (len digits) (len rands)) (<= (len digits) (len masks)))
           (equal (rp-extract c c2 (rp-responses c digits rands masks)
                              (rp-responses c2 digits rands masks))
                  (rp-honest-triples digits rands)))
  :hints (("Goal" :induct (rp-ind-4 digits rands masks)
           :in-theory (disable rp-triple-p cd10-extract-scalar rp-extract-scalar-of-responses))
          (and stable-under-simplificationp
               '(:use ((:instance rp-extract-scalar-of-responses
                                  (x (car (car masks))) (y (car digits)))
                       (:instance rp-extract-scalar-of-responses
                                  (x (nth 1 (car masks))) (y (car rands)))
                       (:instance rp-extract-scalar-of-responses
                                  (x (nth 2 (car masks)))
                                  (y (mod (* (- 1 (car digits)) (car rands)) *mm-r*))))
                 :in-theory (e/d (mm-canonical-scalar)
                                 (rp-triple-p cd10-extract-scalar
                                              rp-extract-scalar-of-responses))))))

;; Bits are canonical scalars.
(defthm rp-valid-scalars-when-bits
  (implies (rp-bit-vector-p b)
           (mm-valid-scalars b))
  :hints (("Goal" :in-theory (enable mm-canonical-scalar))))

(defthm rp-s-of-honest-triples
  (implies (and (true-listp rands) (equal (len rands) (len digits)))
           (equal (rp-s-of (rp-honest-triples digits rands)) rands))
  :hints (("Goal" :induct (rp-ind-4 digits rands rands))))

(defthm rp-int-triples-p-of-honest
  (implies (and (integer-listp digits) (integer-listp rands) (<= (len digits) (len rands)))
           (rp-int-triples-p (rp-honest-triples digits rands)))
  :hints (("Goal" :induct (rp-ind-4 digits rands rands))))

(local
 (defthm rp-integer-listp-when-bits
   (implies (rp-bit-vector-p b) (integer-listp b))))

(local
 (defthm rp-integer-listp-when-valid-scalars
   (implies (and (mm-valid-scalars x) (true-listp x))
            (integer-listp x))
   :hints (("Goal" :in-theory (enable mm-canonical-scalar)))))

(local
 (encapsulate
   ()
   (local (include-book "kestrel/arithmetic-light/integer-length" :dir :system))
   (defthm rp-posp-of-integer-length-2
     (implies (and (integerp n) (<= 1 n))
              (posp (integer-length n))))))

;; The core lemma's non-vacuity, for arbitrary points Y0, Y1 (unconditional): honest digit
;; commitments and responses at two challenges c != c' (mod r) have equal recomputed A_i and
;; B_i, and the extractor returns the honest digits, openings and t_i.
(defthm rp-4-core-witness
  (implies (and (mm-g1p y0) (mm-g1p y1) (integerp c) (integerp c2)
                (not (equal (mod (- c c2) *mm-r*) 0))
                (rp-bit-vector-p digits) (true-listp rands) (mm-valid-scalars rands)
                (rp-triples-p masks)
                (equal (len rands) (len digits)) (equal (len masks) (len digits)))
           (let ((ds (rp-digit-commitments digits rands y0 y1))
                 (zs1 (rp-responses c digits rands masks))
                 (zs2 (rp-responses c2 digits rands masks)))
             (and (equal (rp-recompute-a ds zs1 c y0 y1) (rp-recompute-a ds zs2 c2 y0 y1))
                  (equal (rp-recompute-b ds zs1 c y1) (rp-recompute-b ds zs2 c2 y1))
                  (equal (rp-extract c c2 zs1 zs2) (rp-honest-triples digits rands))
                  (rp-openings-p ds (rp-extract c c2 zs1 zs2) y0 y1))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance rp-4-core
                                   (ds (rp-digit-commitments digits rands y0 y1))
                                   (zs (rp-responses c digits rands masks))
                                   (zs2 (rp-responses c2 digits rands masks))))
           :in-theory (disable rp-4-core rp-digit-commitments rp-responses rp-recompute-a
                               rp-recompute-b rp-extract rp-openings-p))))

;; =============================================================================================
;; Non-vacuity of RP-4: honest transcripts at two challenges
;; =============================================================================================

;; dot(D, beta) = Y0 sum beta_i b_i + Y1 sum beta_i s_i for the digit commitments of A.7.3.3.
(defthm rp-honest-dot
  (implies (and (mm-g1p y0) (mm-g1p y1)
                (integer-listp digits) (integer-listp rands)
                (true-listp digits) (true-listp rands)
                (equal (len rands) (len digits))
                (integer-listp bs) (equal (len bs) (len digits)))
           (equal (mm-dot (rp-digit-commitments digits rands y0 y1) bs)
                  (mm-g1-add (mm-g1-mul y0 (rp-weighted-sum digits bs))
                             (mm-g1-mul y1 (rp-weighted-sum rands bs)))))
  :hints (("Goal" :use ((:instance rp-dot-of-open-points (w (rp-honest-triples digits rands))))
           :in-theory (e/d (rp-digit-commitments-are-open-points rp-wsum-b rp-wsum-s)
                           (rp-dot-of-open-points)))))

(local
 (defthm rp-mod-when-canonical-2
   (implies (and (integerp x) (<= 0 x) (< x *mm-r*))
            (equal (mod x *mm-r*) x))))

;; The sum check of honest digit commitments: dot(D, beta) = Y0 v + Y1 s (n < 2^32 makes the last
;; base invertible).
(defthm rp-honest-sum-check
  (let* ((bs (rp-range-bases n))
         (digits (rp-range-digits v n))
         (rands (rp-digit-rands bs s rng)))
    (implies (and (mm-g1p y0) (mm-g1p y1)
                  (integerp n) (<= 1 n) (< n (expt 2 32))
                  (integerp v) (<= 0 v) (<= v n)
                  (integerp s))
             (equal (mm-dot (rp-digit-commitments digits rands y0 y1) bs)
                    (mm-g1-add (mm-g1-mul y0 v) (mm-g1-mul y1 s)))))
  :rule-classes nil
  :hints (("Goal"
           :use (rp-1-digits
                 rp-range-bases-shape
                 (:instance rp-range-digits-shape)
                 (:instance rp-1-bases-small (i (- (integer-length n) 1)))
                 (:instance rp-digit-rands-shape (bases (rp-range-bases n)))
                 (:instance rp-honest-dot
                            (digits (rp-range-digits v n))
                            (rands (rp-digit-rands (rp-range-bases n) s rng))
                            (bs (rp-range-bases n)))
                 (:instance rp-digit-rands-sum (bases (rp-range-bases n)))
                 (:instance rp-mod-when-canonical-2
                            (x (nth (- (integer-length n) 1) (rp-range-bases n))))
                 (:instance g1-smul-mod-equal (p y1)
                            (a (rp-weighted-sum (rp-digit-rands (rp-range-bases n) s rng)
                                                (rp-range-bases n)))
                            (b s)))
           :in-theory (disable rp-honest-dot rp-digit-rands-sum rp-range-bases rp-range-digits
                               rp-digit-rands rp-digit-commitments mm-dot integer-length
                               rp-range-bases-shape rp-range-digits-shape rp-digit-rands-shape
                               rp-mod-when-canonical-2 g1-algebra-rules))))

;; The honest proof tuple at challenge c: (c, D, responses(c, ...)) as range_proof_gen computes
;; them from n, v, s and its randomness RNG, the challenge being C instead of range_challenge's.
(defun rp-honest-proof (n v s rng c)
  (let* ((gens (mm-commitment-generators *mm-api-id*))
         (y0 (nth 0 gens))
         (y1 (nth 1 gens))
         (bs (rp-range-bases n))
         (k (len bs))
         (digits (rp-range-digits v n))
         (rands (rp-digit-rands bs s rng))
         (ds (rp-digit-commitments digits rands y0 y1))
         (masks (rp-masks k (nthcdr (- k 1) rng))))
    (rp-proof-to-octets c ds (rp-responses c digits rands masks))))

;; The honest tuple is one of RP-6 (a), so its encoding parses back to it.
(local
 (defthm rp-honest-tuple
   (implies (and (mm-g1p y0) (mm-g1p y1) (natp k)
                 (rp-bit-vector-p digits) (equal (len digits) k)
                 (true-listp rands) (mm-valid-scalars rands) (equal (len rands) k)
                 (rp-triples-p masks) (equal (len masks) k)
                 (mm-canonical-scalar c))
            (rp-tuple-p k c (rp-digit-commitments digits rands y0 y1)
                        (rp-responses c digits rands masks)))
   :hints (("Goal" :in-theory (e/d (mm-canonical-scalar)
                                   (rp-digit-commitments rp-responses
                                    rp-digit-commitments-are-open-points))))))

(local
 (defthm rp-honest-parse
   (implies (and (mm-g1p y0) (mm-g1p y1) (posp k)
                 (rp-bit-vector-p digits) (equal (len digits) k)
                 (true-listp rands) (mm-valid-scalars rands) (equal (len rands) k)
                 (rp-triples-p masks) (equal (len masks) k)
                 (mm-canonical-scalar c))
            (equal (rp-parse-proof (rp-proof-to-octets c (rp-digit-commitments digits rands y0 y1)
                                                       (rp-responses c digits rands masks))
                                   k)
                   (list c (rp-digit-commitments digits rands y0 y1)
                         (rp-responses c digits rands masks))))
   :hints (("Goal" :use (rp-honest-tuple
                         (:instance rp-6-parse-encode
                                    (ds (rp-digit-commitments digits rands y0 y1))
                                    (zs (rp-responses c digits rands masks))))
            :in-theory (disable rp-honest-tuple rp-tuple-p rp-digit-commitments rp-responses
                                rp-proof-to-octets rp-parse-proof)))))

;; The honest parses and the extractor on them, for arbitrary points and lists.
(local
 (defthm rp-4-witness-abstract
   (let* ((ds (rp-digit-commitments digits rands y0 y1))
          (zs1 (rp-responses c digits rands masks))
          (zs2 (rp-responses c2 digits rands masks))
          (k (integer-length n))
          (p1 (rp-parse-proof (rp-proof-to-octets c ds zs1) k))
          (p2 (rp-parse-proof (rp-proof-to-octets c2 ds zs2) k)))
     (implies (and (mm-g1p y0) (mm-g1p y1) (integerp n) (<= 1 n)
                   (rp-bit-vector-p digits) (equal (len digits) k)
                   (true-listp rands) (mm-valid-scalars rands) (equal (len rands) k)
                   (rp-triples-p masks) (equal (len masks) k)
                   (mm-canonical-scalar c) (mm-canonical-scalar c2) (not (equal c c2)))
              (and (equal p1 (list c ds zs1))
                   (equal p2 (list c2 ds zs2))
                   (equal (rp-recompute-a ds zs1 c y0 y1) (rp-recompute-a ds zs2 c2 y0 y1))
                   (equal (rp-recompute-b ds zs1 c y1) (rp-recompute-b ds zs2 c2 y1))
                   (equal (rp-extract c c2 zs1 zs2) (rp-honest-triples digits rands)))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance rp-honest-parse (k (integer-length n)))
                  (:instance rp-honest-parse (k (integer-length n)) (c c2))
                  (:instance rp-mod-diff-nonzero (a c) (b c2))
                  rp-4-core-witness)
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(rp-posp-of-integer-length-2 mm-canonical-scalar))))))

;; RP-4's non-vacuity: for every 1 <= n < 2^32, 0 <= v <= n, integer s, randomness RNG and
;; canonical c != c', if the generators succeed, the honest proofs at c and c' satisfy every
;; hypothesis of rp-4-extraction with C' = Y0 v + Y1 s, and the extractor returns the honest
;; digits (all bits, v = sum beta_i b_i) and openings (sum beta_i s_i = s mod r).
(defthm rp-4-witness
  (let* ((gens (mm-commitment-generators *mm-api-id*))
         (y0 (nth 0 gens))
         (y1 (nth 1 gens))
         (bs (rp-range-bases n))
         (k (len bs))
         (c-prime (mm-g1-add (mm-g1-mul y0 v) (mm-g1-mul y1 s)))
         (proof1 (rp-honest-proof n v s rng c))
         (proof2 (rp-honest-proof n v s rng c2))
         (p1 (rp-parse-proof proof1 k))
         (p2 (rp-parse-proof proof2 k))
         (w (rp-extract (nth 0 p1) (nth 0 p2) (nth 2 p1) (nth 2 p2))))
    (implies (and (integerp n) (<= 1 n) (< n (expt 2 32))
                  (integerp v) (<= 0 v) (<= v n)
                  (integerp s)
                  (mm-canonical-scalar c) (mm-canonical-scalar c2) (not (equal c c2))
                  (not (mm-failp gens)))
             (and (rp-checks-but-challenge c-prime n proof1)
                  (rp-checks-but-challenge c-prime n proof2)
                  (equal (nth 1 p1) (nth 1 p2))
                  (equal (rp-recompute-a (nth 1 p1) (nth 2 p1) (nth 0 p1) y0 y1)
                         (rp-recompute-a (nth 1 p2) (nth 2 p2) (nth 0 p2) y0 y1))
                  (equal (rp-recompute-b (nth 1 p1) (nth 2 p1) (nth 0 p1) y1)
                         (rp-recompute-b (nth 1 p2) (nth 2 p2) (nth 0 p2) y1))
                  (not (equal (nth 0 p1) (nth 0 p2)))
                  (equal (rp-bits-of w) (rp-range-digits v n))
                  (rp-all-bits-p w)
                  (equal (rp-v w bs) v)
                  (equal (mod (rp-wsum-s w bs) *mm-r*) (mod s *mm-r*)))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance cd3-commitment-generators-facts (api-id *mm-api-id*))
                 rp-1-digits rp-1-bases rp-range-bases-shape rp-range-digits-shape
                 (:instance rp-1-bases-small (i (- (integer-length n) 1)))
                 (:instance rp-digit-rands-shape (bases (rp-range-bases n)))
                 (:instance rp-digit-rands-valid (bases (rp-range-bases n)))
                 (:instance rp-masks-shape (k (integer-length n))
                            (rng (nthcdr (+ -1 (integer-length n)) rng)))
                 (:instance rp-honest-sum-check
                            (y0 (nth 0 (mm-commitment-generators *mm-api-id*)))
                            (y1 (nth 1 (mm-commitment-generators *mm-api-id*))))
                 (:instance rp-digit-rands-sum (bases (rp-range-bases n)))
                 (:instance rp-4-witness-abstract
                            (y0 (nth 0 (mm-commitment-generators *mm-api-id*)))
                            (y1 (nth 1 (mm-commitment-generators *mm-api-id*)))
                            (digits (rp-range-digits v n))
                            (rands (rp-digit-rands (rp-range-bases n) s rng))
                            (masks (rp-masks (integer-length n)
                                             (nthcdr (+ -1 (integer-length n)) rng)))))
           :in-theory (e/d (mm-canonical-scalar rp-checks-but-challenge rp-v rp-wsum-b
                                                rp-wsum-s rp-all-bits-p)
                           (rp-range-bases rp-range-digits rp-digit-rands rp-masks
                            rp-responses rp-digit-commitments rp-proof-to-octets
                            rp-parse-proof rp-recompute-a rp-recompute-b mm-dot
                            rp-digit-commitments-are-open-points rp-extract
                            rp-digit-rands-sum rp-mod-diff-nonzero integer-length
                            rp-range-bases-shape rp-range-digits-shape rp-digit-rands-shape
                            rp-digit-rands-valid rp-masks-shape rp-honest-dot
                            g1-algebra-rules)))))

;; The witness at n = 2, v = 1 (the coordinator's request: k = 2 digits and a value neither 0 nor
;; n, so that both bit values occur): the digits are (1 0), and the honest proofs at c and c'
;; satisfy every hypothesis of rp-4-extraction.
(defthm rp-4-witness-both-bits
  (let* ((n 2)
         (v 1)
         (gens (mm-commitment-generators *mm-api-id*))
         (y0 (nth 0 gens))
         (y1 (nth 1 gens))
         (bs (rp-range-bases n))
         (k (len bs))
         (c-prime (mm-g1-add (mm-g1-mul y0 v) (mm-g1-mul y1 s)))
         (proof1 (rp-honest-proof n v s rng c))
         (proof2 (rp-honest-proof n v s rng c2))
         (p1 (rp-parse-proof proof1 k))
         (p2 (rp-parse-proof proof2 k))
         (w (rp-extract (nth 0 p1) (nth 0 p2) (nth 2 p1) (nth 2 p2))))
    (implies (and (integerp s)
                  (mm-canonical-scalar c) (mm-canonical-scalar c2) (not (equal c c2))
                  (not (mm-failp gens)))
             (and (equal k 2)
                  (equal (rp-range-digits v n) '(1 0))
                  (rp-checks-but-challenge c-prime n proof1)
                  (rp-checks-but-challenge c-prime n proof2)
                  (equal (nth 1 p1) (nth 1 p2))
                  (equal (rp-recompute-a (nth 1 p1) (nth 2 p1) (nth 0 p1) y0 y1)
                         (rp-recompute-a (nth 1 p2) (nth 2 p2) (nth 0 p2) y0 y1))
                  (equal (rp-recompute-b (nth 1 p1) (nth 2 p1) (nth 0 p1) y1)
                         (rp-recompute-b (nth 1 p2) (nth 2 p2) (nth 0 p2) y1))
                  (not (equal (nth 0 p1) (nth 0 p2)))
                  (equal (rp-bits-of w) '(1 0))
                  (rp-all-bits-p w)
                  (equal (rp-v w bs) v))))
  :rule-classes nil
  :hints (("Goal" :use (:instance rp-4-witness (n 2) (v 1))
           :in-theory (disable rp-honest-proof rp-parse-proof rp-checks-but-challenge
                               rp-recompute-a rp-recompute-b rp-extract rp-bits-of
                               rp-all-bits-p rp-v mm-commitment-generators))))

;; The witness of rp-4-no-wrap: with a natural lo, lo + n < r, D = C' + Y0 lo, m = lo + v and
;; s' = s mod r, the hypotheses (4) hold and m = lo + v.
(defthm rp-4-no-wrap-witness
  (let* ((gens (mm-commitment-generators *mm-api-id*))
         (y0 (nth 0 gens))
         (y1 (nth 1 gens))
         (bs (rp-range-bases n))
         (k (len bs))
         (c-prime (mm-g1-add (mm-g1-mul y0 v) (mm-g1-mul y1 s)))
         (proof1 (rp-honest-proof n v s rng c))
         (proof2 (rp-honest-proof n v s rng c2))
         (p1 (rp-parse-proof proof1 k))
         (p2 (rp-parse-proof proof2 k))
         (w (rp-extract (nth 0 p1) (nth 0 p2) (nth 2 p1) (nth 2 p2)))
         (d (mm-g1-add c-prime (mm-g1-mul y0 lo)))
         (m (+ lo v))
         (s2 (mod s *mm-r*)))
    (implies (and (integerp n) (<= 1 n) (< n (expt 2 32))
                  (integerp v) (<= 0 v) (<= v n)
                  (integerp s)
                  (mm-canonical-scalar c) (mm-canonical-scalar c2) (not (equal c c2))
                  (not (mm-failp gens))
                  (natp lo) (< (+ lo n) *mm-r*))
             (and (equal c-prime (mm-g1-sub d (mm-g1-mul y0 lo)))
                  (rp-all-bits-p w)
                  (equal d (mm-g1-add (mm-g1-mul y0 m) (mm-g1-mul y1 s2)))
                  (mm-canonical-scalar m)
                  (mm-canonical-scalar s2)
                  (equal m (+ lo (rp-v w bs))))))
  :rule-classes nil
  :hints (("Goal" :use (rp-4-witness
                        (:instance cd3-commitment-generators-facts (api-id *mm-api-id*)))
           :in-theory (e/d (mm-canonical-scalar)
                           (rp-honest-proof rp-parse-proof rp-checks-but-challenge
                            rp-recompute-a rp-recompute-b rp-extract rp-bits-of
                            rp-all-bits-p rp-v mm-commitment-generators)))))
