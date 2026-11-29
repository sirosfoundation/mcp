; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; RP-1: bases and digits of the range proof of Annex A clause A.7.3.2
; (range_bases, range_digits; acl2/a7/range/model.lisp).
;
; In words: "The bases sum to the limit n, every combination of bits with the bases lies in
; [0, n], and range_digits writes every value in [0, n] as such a combination."
;
; Statement: for every integer n >= 1, with k = k(n) = integer-length(n):
;  (a) range_bases(n) has k entries, beta_i = 2^i for i < k - 1, beta_(k-1) = n - 2^(k-1) + 1
;      with 1 <= beta_(k-1) <= 2^(k-1), and sum beta_i = n; for n < 2^32 every base is below
;      2^32 < r                                 rp-1-bases, rp-1-bases-nth, rp-1-bases-small;
;  (b) for every vector b of k bits, 0 <= sum b_i beta_i <= n           rp-1-sums-in-range;
;  (c) for every integer v with 0 <= v <= n, range_digits(v, n) is a vector of k bits with
;      sum b_i beta_i = v                                                rp-1-digits;
;      for every integer v > n it is INVALID                             rp-1-digits-above;
;  (d) for every integer v < 0 it is INVALID (range_digits starts with the check
;      "IF v < 0 OR v > n")                                              rp-1-digits-negative;
;  (e) for n < 1 range_bases(n) aborts (the model also aborts for an n that is not an integer)
;                                                                        rp-1-bases-abort.
; Statement helpers: rp-sum (sum of a vector), rp-bit-vector-p (a true list of 0s and 1s),
; rp-weighted-sum (sum b_i beta_i). Hypotheses: none beyond the integer conditions. Assumptions:
; none.

(in-package "ETSI-CD")

(include-book "model")

;; ---------------------------------------------------------------------------------------------
;; Statement helpers

;; sum x_i.
(defun rp-sum (xs)
  (if (endp xs)
      0
    (+ (car xs) (rp-sum (cdr xs)))))

;; A vector of bits: a true list whose entries are 0 or 1.
(defun rp-bit-vector-p (b)
  (if (atom b)
      (null b)
    (and (or (equal (car b) 0) (equal (car b) 1))
         (rp-bit-vector-p (cdr b)))))

;; sum b_i beta_i over the entries of B (paired with BASES in order).
(defun rp-weighted-sum (b bases)
  (if (endp b)
      0
    (+ (* (car b) (car bases))
       (rp-weighted-sum (cdr b) (cdr bases)))))

;; ---------------------------------------------------------------------------------------------
;; The binary digits (Kestrel's arithmetic-light only, before arithmetic-5)

;; The recursive functions of the model are opened only by :expand (their recursive calls on
;; i + 1 with k symbolic would otherwise be opened without end).
(local (in-theory (disable (:definition rp-pow2-bases) (:definition rp-binary-digits))))

(local
 (encapsulate
   ()
   (local (include-book "kestrel/arithmetic-light/floor" :dir :system))
   (local (include-book "kestrel/arithmetic-light/mod" :dir :system))
   (local (include-book "kestrel/arithmetic-light/expt" :dir :system))
   (local (include-book "kestrel/arithmetic-light/times" :dir :system))
   (local (include-book "kestrel/arithmetic-light/plus" :dir :system))

   ;; mod x 2e = mod x e + e (floor(x / e) mod 2).
   (local
    (defthm rp-mod-2e
      (implies (and (integerp x) (posp e))
               (equal (mod x (* 2 e))
                      (+ (mod x e) (* e (mod (floor x e) 2)))))
      :rule-classes nil
      :hints (("Goal" :use ((:instance acl2::floor-of-floor (acl2::i x) (acl2::j1 e)
                                       (acl2::j2 2)))
               :in-theory (e/d (mod) (acl2::floor-of-floor))))))

   ;; mod x 2^(i+1) = mod x 2^i + 2^i (floor(x / 2^i) mod 2).
   (local
    (defthm rp-mod-next-bit
      (implies (and (integerp x) (natp i))
               (equal (mod x (expt 2 (+ 1 i)))
                      (+ (mod x (expt 2 i))
                         (* (expt 2 i) (mod (floor x (expt 2 i)) 2)))))
      :rule-classes nil
      :hints (("Goal" :use ((:instance rp-mod-2e (e (expt 2 i)))
                            (:instance acl2::expt-of-+-of-1-arg2 (acl2::r 2) (acl2::i i)))))))

   ;; The binary digits of x at positions i ... k - 2, weighted with 2^i ... 2^(k-2), sum to
   ;; (x mod 2^(k-1)) - (x mod 2^i).
   (local
    (defthm rp-weighted-sum-of-binary-digits
     (implies (and (integerp x) (natp i) (integerp k) (<= i (- k 1)))
              (equal (rp-weighted-sum (rp-binary-digits i k x) (rp-pow2-bases i k))
                     (- (mod x (expt 2 (- k 1))) (mod x (expt 2 i)))))
     :hints (("Goal" :induct (rp-binary-digits i k x)
              :expand ((rp-binary-digits i k x) (rp-pow2-bases i k)))
             (and stable-under-simplificationp
                  '(:use ((:instance rp-mod-next-bit)))))))

   ;; For 0 <= x < 2^(k-1) the binary digits of x at positions 0 ... k - 2 sum to x.
   (defthm rp-ws-binary-digits-small
     (implies (and (integerp x) (<= 0 x) (integerp k) (<= 1 k) (< x (expt 2 (- k 1))))
              (equal (rp-weighted-sum (rp-binary-digits 0 k x) (rp-pow2-bases 0 k)) x))
     :hints (("Goal" :use (:instance rp-weighted-sum-of-binary-digits (i 0)))))

   ;; For every integer x they sum to x mod 2^(k-1) >= 0.
   (defthm rp-ws-binary-digits-nonneg
     (implies (and (integerp x) (integerp k) (<= 1 k))
              (<= 0 (rp-weighted-sum (rp-binary-digits 0 k x) (rp-pow2-bases 0 k))))
     :rule-classes (:rewrite :linear)
     :hints (("Goal" :use (:instance rp-weighted-sum-of-binary-digits (i 0)))))))

(local (include-book "arithmetic-5/top" :dir :system))

;; The arithmetic of range_digits with e = 2^(k-1) as an atom: rest is in [0, e) and
;; rest + last * beta_(k-1) = v.
(local
 (defthm rp-digits-core
   (implies (and (integerp n) (integerp e) (<= e n) (< n (* 2 e))
                 (integerp v) (<= 0 v) (<= v n))
            (let* ((beta (+ (- n e) 1))
                   (lastp (not (< v e)))
                   (rest (if lastp (- v beta) v)))
              (and (integerp rest)
                   (<= 0 rest)
                   (< rest e)
                   (equal (+ rest (* (if lastp 1 0) beta)) v))))
   :rule-classes nil))

;; ---------------------------------------------------------------------------------------------
;; k = integer-length(n): 2^(k-1) <= n < 2^k

(local
 (encapsulate
   ()
   (local (include-book "kestrel/arithmetic-light/integer-length" :dir :system))
   (defthm rp-k-bounds
     (implies (and (integerp n) (<= 1 n))
              (and (integerp (integer-length n))
                   (<= 1 (integer-length n))
                   (<= (expt 2 (+ -1 (integer-length n))) n)
                   (< n (expt 2 (integer-length n)))))
     :rule-classes nil)))

(local
 (defthm rp-expt-2-split
   (implies (and (integerp k) (<= 1 k))
            (equal (expt 2 k) (* 2 (expt 2 (+ -1 k)))))
   :rule-classes nil))

(local
 (defthm rp-k-facts
   (implies (and (integerp n) (<= 1 n))
            (and (integerp (integer-length n))
                 (<= 1 (integer-length n))
                 (<= (expt 2 (+ -1 (integer-length n))) n)
                 (< n (* 2 (expt 2 (+ -1 (integer-length n)))))))
   :rule-classes nil
   :hints (("Goal" :use (rp-k-bounds
                         (:instance rp-expt-2-split (k (integer-length n))))
            :in-theory (disable integer-length)))))

;; ---------------------------------------------------------------------------------------------
;; The powers of two 2^i ... 2^(k-2)

(local
 (defthm len-of-rp-pow2-bases
   (implies (and (natp i) (integerp k) (<= i (- k 1)))
            (equal (len (rp-pow2-bases i k)) (- (- k 1) i)))
   :hints (("Goal" :induct (rp-pow2-bases i k)
            :expand ((rp-pow2-bases i k))))))

(local
 (defthm true-listp-of-rp-pow2-bases
   (true-listp (rp-pow2-bases i k))
   :hints (("Goal" :induct (rp-pow2-bases i k)
            :expand ((rp-pow2-bases i k))))))

(local
 (defthm rp-sum-of-rp-pow2-bases
   (implies (and (natp i) (integerp k) (<= i (- k 1)))
            (equal (rp-sum (rp-pow2-bases i k))
                   (- (expt 2 (- k 1)) (expt 2 i))))
   :hints (("Goal" :induct (rp-pow2-bases i k)
            :expand ((rp-pow2-bases i k)))
           (and stable-under-simplificationp
                '(:use ((:instance rp-expt-2-split (k (+ 1 i)))))))))

(local
 (defun rp-ind-ij (i j)
   (declare (xargs :measure (nfix j)))
   (if (zp j)
       (list i j)
     (rp-ind-ij (+ 1 i) (- j 1)))))

(local
 (defthm nth-of-rp-pow2-bases
   (implies (and (natp i) (natp j) (integerp k) (< (+ i j) (- k 1)))
            (equal (nth j (rp-pow2-bases i k)) (expt 2 (+ i j))))
   :hints (("Goal" :induct (rp-ind-ij i j)
            :expand ((rp-pow2-bases i k))
            :in-theory (enable nth)))))

;; ---------------------------------------------------------------------------------------------
;; (a) the bases

(local
 (defthm rp-range-bases-form
   (implies (and (integerp n) (<= 1 n))
            (equal (rp-range-bases n)
                   (append (rp-pow2-bases 0 (integer-length n))
                           (list (+ (- n (expt 2 (- (integer-length n) 1))) 1)))))))

(local (in-theory (disable rp-range-bases)))

(local
 (defthm rp-take-of-append
   (implies (equal (len a) m)
            (equal (take m (append a b)) (true-list-fix a)))
   :hints (("Goal" :in-theory (enable take)))))

(local
 (defthm rp-nth-of-append
   (equal (nth i (append a b))
          (if (< (nfix i) (len a)) (nth i a) (nth (- (nfix i) (len a)) b)))
   :hints (("Goal" :in-theory (enable nth)))))

(local
 (defthm rp-len-of-append
   (equal (len (append a b)) (+ (len a) (len b)))))

(local
 (defthm rp-sum-of-append
   (equal (rp-sum (append a b)) (+ (rp-sum a) (rp-sum b)))))

(defthm rp-1-bases
  (implies (and (integerp n) (<= 1 n))
           (let ((bs (rp-range-bases n))
                 (k (integer-length n)))
             (and (true-listp bs)
                  (equal (len bs) k)
                  (equal (take (- k 1) bs) (rp-pow2-bases 0 k))
                  (equal (nth (- k 1) bs) (+ n (- (expt 2 (- k 1))) 1))
                  (<= 1 (nth (- k 1) bs))
                  (<= (nth (- k 1) bs) (expt 2 (- k 1)))
                  (equal (rp-sum bs) n))))
  :rule-classes nil
  :hints (("Goal" :use rp-k-facts
           :in-theory (disable integer-length))))

;; beta_i = 2^i for i < k - 1.
(defthm rp-1-bases-nth
  (implies (and (integerp n) (<= 1 n)
                (natp i) (< i (- (integer-length n) 1)))
           (equal (nth i (rp-range-bases n)) (expt 2 i)))
  :rule-classes nil
  :hints (("Goal" :use rp-k-facts
           :in-theory (disable integer-length))))

;; Every base is a positive integer at most n (the last one: rp-1-bases; the others are powers
;; of two below 2^(k-1) <= n).
(local
 (defun rp-pos-list-p (xs)
   (if (endp xs)
       t
     (and (integerp (car xs)) (<= 1 (car xs)) (rp-pos-list-p (cdr xs))))))

(local
 (defthm rp-pos-list-p-of-append
   (equal (rp-pos-list-p (append a b))
          (and (rp-pos-list-p a) (rp-pos-list-p b)))))

(local
 (defthm rp-pos-list-p-of-rp-pow2-bases
   (rp-pos-list-p (rp-pow2-bases i k))
   :hints (("Goal" :induct (rp-pow2-bases i k)
            :expand ((rp-pow2-bases i k))))))

(local
 (defthm rp-pos-list-p-of-range-bases
   (implies (and (integerp n) (<= 1 n))
            (rp-pos-list-p (rp-range-bases n)))
   :hints (("Goal" :use rp-k-facts
            :in-theory (disable integer-length)))))

;; From here on range_bases(n) is opened only where a proof asks for it.
(local (in-theory (disable rp-range-bases-form)))

;; An entry of a list of positive integers is a positive integer at most its sum.
(local
 (defthm rp-nth-of-pos-list
   (implies (and (rp-pos-list-p xs) (natp i) (< i (len xs)))
            (and (integerp (nth i xs))
                 (<= 1 (nth i xs))
                 (<= (nth i xs) (rp-sum xs))))
   :rule-classes nil
   :hints (("Goal" :in-theory (enable nth)))))

(local
 (defthm rp-bases-positive-at-most-n
   (implies (and (integerp n) (<= 1 n)
                 (natp i) (< i (len (rp-range-bases n))))
            (and (integerp (nth i (rp-range-bases n)))
                 (<= 1 (nth i (rp-range-bases n)))
                 (<= (nth i (rp-range-bases n)) n)))
   :rule-classes nil
   :hints (("Goal" :use (rp-1-bases
                         (:instance rp-nth-of-pos-list (xs (rp-range-bases n))))
            :in-theory (disable integer-length rp-sum rp-pos-list-p)))))

;; For n < 2^32 every base is below 2^32 < r: canonical as a scalar (A.7.3.1).
(defthm rp-1-bases-small
  (implies (and (integerp n) (<= 1 n) (< n (expt 2 32))
                (natp i) (< i (len (rp-range-bases n))))
           (and (integerp (nth i (rp-range-bases n)))
                (<= 1 (nth i (rp-range-bases n)))
                (<= (nth i (rp-range-bases n)) n)
                (< (nth i (rp-range-bases n)) (expt 2 32))
                (< (expt 2 32) *mm-r*)))
  :rule-classes nil
  :hints (("Goal" :use (rp-bases-positive-at-most-n)
           :in-theory (disable integer-length))))

;; (e) n < 1 (or n not an integer): range_bases aborts.
(defthm rp-1-bases-abort
  (implies (or (not (integerp n)) (< n 1))
           (equal (rp-range-bases n) :abort))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable rp-range-bases))))

;; ---------------------------------------------------------------------------------------------
;; (b) combinations of bits

(local
 (defthm rp-weighted-sum-bounds
   (implies (and (rp-bit-vector-p b) (rp-pos-list-p bs) (<= (len b) (len bs)))
            (and (<= 0 (rp-weighted-sum b bs))
                 (<= (rp-weighted-sum b bs) (rp-sum bs))))
   :rule-classes nil
   :hints (("Goal" :induct (rp-weighted-sum b bs)))))

(defthm rp-1-sums-in-range
  (implies (and (integerp n) (<= 1 n)
                (rp-bit-vector-p b)
                (equal (len b) (integer-length n)))
           (and (<= 0 (rp-weighted-sum b (rp-range-bases n)))
                (<= (rp-weighted-sum b (rp-range-bases n)) n)))
  :rule-classes nil
  :hints (("Goal" :use (rp-1-bases
                        (:instance rp-weighted-sum-bounds (bs (rp-range-bases n))))
           :in-theory (disable integer-length rp-weighted-sum rp-bit-vector-p rp-sum
                               rp-pos-list-p))))

;; ---------------------------------------------------------------------------------------------
;; (c), (d) the digits

(local
 (defthm len-of-rp-binary-digits
   (implies (and (natp i) (integerp k) (<= i (- k 1)))
            (equal (len (rp-binary-digits i k x)) (- (- k 1) i)))
   :hints (("Goal" :induct (rp-binary-digits i k x)
            :expand ((rp-binary-digits i k x))))))

(local
 (defthm rp-bit-vector-p-of-rp-binary-digits
   (implies (integerp x)
            (rp-bit-vector-p (rp-binary-digits i k x)))
   :hints (("Goal" :induct (rp-binary-digits i k x)
            :expand ((rp-binary-digits i k x))))))

(local
 (defthm rp-bit-vector-p-of-append
   (implies (true-listp a)
            (equal (rp-bit-vector-p (append a b))
                   (and (rp-bit-vector-p a) (rp-bit-vector-p b))))))

(local
 (defthm rp-weighted-sum-of-append
   (implies (equal (len a) (len c))
            (equal (rp-weighted-sum (append a b) (append c d))
                   (+ (rp-weighted-sum a c) (rp-weighted-sum b d))))))

(local
 (defthm true-listp-of-rp-binary-digits
   (true-listp (rp-binary-digits i k x))
   :hints (("Goal" :induct (rp-binary-digits i k x)
            :expand ((rp-binary-digits i k x))))))

;; The digits of v as the sum (binary digits of rest) + last * beta_(k-1).
(local
 (defthm rp-range-digits-form
   (implies (and (integerp n) (<= 1 n) (integerp v) (<= 0 v) (<= v n))
            (let* ((k (integer-length n))
                   (beta (+ (- n (expt 2 (- k 1))) 1))
                   (lastp (not (< v (expt 2 (- k 1)))))
                   (rest (if lastp (- v beta) v)))
              (equal (rp-range-digits v n)
                     (append (rp-binary-digits 0 k rest) (list (if lastp 1 0))))))
   :hints (("Goal" :use rp-k-facts
            :in-theory (e/d (rp-range-bases-form) (integer-length))))))

(local
 (defthm rp-mod-small
   (implies (and (integerp x) (<= 0 x) (integerp m) (< x m))
            (equal (mod x m) x))))

(local
 (defthm rp-mod-1
   (implies (integerp x)
            (equal (mod x 1) 0))))

(defthm rp-1-digits
  (implies (and (integerp n) (<= 1 n)
                (integerp v) (<= 0 v) (<= v n))
           (let ((d (rp-range-digits v n)))
             (and (rp-bit-vector-p d)
                  (equal (len d) (integer-length n))
                  (equal (rp-weighted-sum d (rp-range-bases n)) v))))
  :rule-classes nil
  :hints (("Goal" :use (rp-k-facts
                        (:instance rp-digits-core (e (expt 2 (+ -1 (integer-length n))))))
           :in-theory (e/d (rp-range-bases-form)
                           (integer-length rp-range-digits rp-bit-vector-p)))))

;; v > n: INVALID.
(defthm rp-1-digits-above
  (implies (and (integerp n) (integerp v) (< n v))
           (equal (rp-range-digits v n) :invalid))
  :rule-classes nil)

;; (d) v < 0: INVALID (range_digits' check "IF v < 0 OR v > n").
(defthm rp-1-digits-negative
  (implies (and (integerp v) (< v 0))
           (equal (rp-range-digits v n) :invalid))
  :rule-classes nil)

;; ---------------------------------------------------------------------------------------------
;; Facts for the other books of the range proof (shapes of range_bases and range_digits)

(local
 (defthm rp-integer-listp-of-rp-binary-digits
   (integer-listp (rp-binary-digits i k x))
   :hints (("Goal" :induct (rp-binary-digits i k x)
            :expand ((rp-binary-digits i k x))))))

(local
 (defthm rp-integer-listp-of-rp-pow2-bases
   (implies (natp i)
            (integer-listp (rp-pow2-bases i k)))
   :hints (("Goal" :induct (rp-pow2-bases i k)
            :expand ((rp-pow2-bases i k))))))

(local
 (defthm rp-integer-listp-of-append
   (implies (true-listp a)
            (equal (integer-listp (append a b))
                   (and (integer-listp a) (integer-listp b))))))

(defthm rp-range-bases-shape
  (implies (and (integerp n) (<= 1 n))
           (and (true-listp (rp-range-bases n))
                (integer-listp (rp-range-bases n))
                (equal (len (rp-range-bases n)) (integer-length n))))
  :hints (("Goal" :use (rp-1-bases rp-k-facts)
           :in-theory (e/d (rp-range-bases-form) (integer-length)))))

(defthm rp-range-digits-shape
  (implies (and (integerp n) (<= 1 n)
                (not (equal (rp-range-digits v n) :invalid)))
           (and (true-listp (rp-range-digits v n))
                (integer-listp (rp-range-digits v n))
                (equal (len (rp-range-digits v n)) (integer-length n))))
  :hints (("Goal" :use rp-k-facts
           :in-theory (e/d (rp-range-bases-form) (integer-length)))))
