; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; DR-1: dates of the date instance of the range proof (Annex A clause
; A.7.3.7.2; date_from_yyyymmdd of A.7.3.7.3; acl2/a7/date/encode.lisp).
;
; In words: "pack_date is strictly increasing in calendar order, DatePackedEncode accepts
; exactly the ISO dates of the proleptic Gregorian calendar from 1900 whose value fits bits, and
; comparing packed values compares dates."
;
; Statement, with a grid date (y, m, d): 1900 <= y <= 9999, 1 <= m <= 12,
; 1 <= d <= 31 (dr-grid-date-p), and a real date: a grid date with d <= days_in_month(y, m)
; (dr-real-date-p):
;  (a) pack_date is strictly increasing on grid dates in lexicographic order (dr-date<,
;      dr-date<=); pack_date(a) <= pack_date(b) exactly when a <= b; it is injective, with
;      values in [0, 3013199]          dr-1-pack-order, dr-1-pack-strictly-increasing,
;                                      dr-1-pack-injective, dr-1-pack-range;
;  (b) for every natural n, date_from_yyyymmdd(n) is (y, m, d) exactly when (y, m, d) is a grid
;      date and n = y 10000 + m 100 + d, and INVALID otherwise
;                                      dr-1-from-yyyymmdd-exact;
;  (c) for every octet string input, date_from_iso(input) is (y, m, d) exactly when input is
;      the 10-octet ASCII YYYY-MM-DD (four, two and two decimal digits) of a grid date
;      (dr-iso-of)                     dr-1-from-iso-exact;
;  (d) for a scalars specification with count = 1 and an integer bits with 16 <= bits <= 32,
;      DatePackedEncode(spec, input) returns (v) exactly when input is the ISO text of a real
;      date d with pack_date(d) < 2^bits, and then v = pack_date(d); otherwise INVALID
;                                      dr-1-date-packed-encode;
;  (e) for a real date d with pack_date(d) < 2^bits and grid dates ge, le:
;      pack_date(ge) <= pack_date(d) exactly when ge <= d, and
;      pack_date(d) <= min(pack_date(le), 2^bits - 1) exactly when d <= le
;                                      dr-1-clamp;
;  (f) the examples of A.7.3.7.2: pack_date(1900, 1, 1) = 0, pack_date(2026, 10, 18) = 47168,
;      and the largest real dates with pack_date < 2^17 and < 2^16 are 2252-05-04 and 2076-03-02
;                                      dr-1-examples, dr-1-largest-17, dr-1-largest-16.
; Statement helpers: dr-grid-date-p, dr-real-date-p, dr-date<=,
; dr-date<, dr-iso-of. Hypotheses: none. Assumptions: none. Representation details: in (d), the
; direction "returns (v) only for the ISO text of a real date" assumes that input is an octet
; string (DatePackedEncode's input; as in (c)); in (e), bits is a natural.

(in-package "ETSI-CD")

(include-book "plugin")

;; ---------------------------------------------------------------------------------------------
;; Statement helpers

;; A grid date (A.7.3.7.3, the bounds of decode_date_params): (y m d) with 1900 <= y <= 9999,
;; 1 <= m <= 12, 1 <= d <= 31.
(defun dr-grid-date-p (x)
  (and (true-listp x)
       (equal (len x) 3)
       (integerp (dr-year x)) (<= 1900 (dr-year x)) (<= (dr-year x) 9999)
       (integerp (dr-month x)) (<= 1 (dr-month x)) (<= (dr-month x) 12)
       (integerp (dr-day x)) (<= 1 (dr-day x)) (<= (dr-day x) 31)))

;; A real date: a grid date whose day exists in its month (days_in_month, A.7.3.7.2).
(defun dr-real-date-p (x)
  (and (dr-grid-date-p x)
       (<= (dr-day x) (dr-days-in-month (dr-year x) (dr-month x)))))

;; Calendar order: (y, m, d) compared lexicographically.
(defun dr-date<= (a b)
  (or (< (dr-year a) (dr-year b))
      (and (equal (dr-year a) (dr-year b))
           (or (< (dr-month a) (dr-month b))
               (and (equal (dr-month a) (dr-month b))
                    (<= (dr-day a) (dr-day b)))))))

(defun dr-date< (a b)
  (or (< (dr-year a) (dr-year b))
      (and (equal (dr-year a) (dr-year b))
           (or (< (dr-month a) (dr-month b))
               (and (equal (dr-month a) (dr-month b))
                    (< (dr-day a) (dr-day b)))))))

;; The ASCII octet of a decimal digit.
(defun dr-digit-octet (x) (+ #x30 x))

;; The 10-octet ASCII text YYYY-MM-DD of a grid date (four, two and two decimal digits).
(defun dr-iso-of (date)
  (let ((y (dr-year date))
        (m (dr-month date))
        (d (dr-day date)))
    (list (dr-digit-octet (floor y 1000))
          (dr-digit-octet (mod (floor y 100) 10))
          (dr-digit-octet (mod (floor y 10) 10))
          (dr-digit-octet (mod y 10))
          #x2D
          (dr-digit-octet (floor m 10))
          (dr-digit-octet (mod m 10))
          #x2D
          (dr-digit-octet (floor d 10))
          (dr-digit-octet (mod d 10)))))

(local (include-book "arithmetic-5/top" :dir :system))

;; ---------------------------------------------------------------------------------------------
;; (a) order

(defthm dr-1-pack-range
  (implies (dr-grid-date-p x)
           (and (integerp (dr-pack-date-of x))
                (<= 0 (dr-pack-date-of x))
                (<= (dr-pack-date-of x) 3013199)))
  :rule-classes nil)

(defthm dr-1-pack-order
  (implies (and (dr-grid-date-p a) (dr-grid-date-p b))
           (iff (<= (dr-pack-date-of a) (dr-pack-date-of b))
                (dr-date<= a b))))

(defthm dr-1-pack-strictly-increasing
  (implies (and (dr-grid-date-p a) (dr-grid-date-p b) (dr-date< a b))
           (< (dr-pack-date-of a) (dr-pack-date-of b)))
  :rule-classes nil)

(local
 (defthm dr-grid-date-is-list
   (implies (dr-grid-date-p x)
            (equal (list (dr-year x) (dr-month x) (dr-day x)) x))
   :hints (("Goal" :expand ((len x) (len (cdr x)) (len (cddr x)) (len (cdddr x)))))
   :rule-classes nil))

(local
 (defthm dr-pack-equal-fields
   (implies (and (dr-grid-date-p a) (dr-grid-date-p b)
                 (equal (dr-pack-date-of a) (dr-pack-date-of b)))
            (and (equal (dr-year a) (dr-year b))
                 (equal (dr-month a) (dr-month b))
                 (equal (dr-day a) (dr-day b))))
   :hints (("Goal" :use (dr-1-pack-order (:instance dr-1-pack-order (a b) (b a)))
            :in-theory (disable dr-1-pack-order dr-pack-date-of)))
   :rule-classes nil))

(defthm dr-1-pack-injective
  (implies (and (dr-grid-date-p a) (dr-grid-date-p b))
           (iff (equal (dr-pack-date-of a) (dr-pack-date-of b))
                (equal a b)))
  :hints (("Goal" :use (dr-pack-equal-fields
                        (:instance dr-grid-date-is-list (x a))
                        (:instance dr-grid-date-is-list (x b)))
           :in-theory (disable dr-pack-date-of dr-grid-date-p dr-year dr-month dr-day)))
  :rule-classes nil)

;; ---------------------------------------------------------------------------------------------
;; (b) date_from_yyyymmdd

(local
 (defthm dr-floor-mod-digits
   (implies (and (integerp q) (integerp r) (<= 0 r) (integerp k) (< r k))
            (and (equal (floor (+ r (* k q)) k) q)
                 (equal (mod (+ r (* k q)) k) r)))))

(local
 (defthm dr-yyyymmdd-split
   (implies (natp n)
            (equal (+ (* 10000 (floor n 10000))
                      (* 100 (mod (floor n 100) 100))
                      (mod n 100))
                   n))
   :rule-classes nil))

(defthm dr-1-from-yyyymmdd-exact
  (implies (natp n)
           (and (implies (not (equal (dr-date-from-yyyymmdd n) :invalid))
                         (and (dr-grid-date-p (dr-date-from-yyyymmdd n))
                              (equal (dr-yyyymmdd-of (dr-date-from-yyyymmdd n)) n)))
                (implies (and (dr-grid-date-p x) (equal n (dr-yyyymmdd-of x)))
                         (equal (dr-date-from-yyyymmdd n) x))))
  :rule-classes nil
  :hints (("Goal" :use (dr-yyyymmdd-split
                        (:instance dr-grid-date-is-list)))))

;; INVALID otherwise: a natural that is not the YYYYMMDD number of a grid date.
(defthm dr-1-from-yyyymmdd-invalid
  (implies (and (natp n)
                (not (and (dr-grid-date-p (dr-date-from-yyyymmdd n))
                          (equal (dr-yyyymmdd-of (dr-date-from-yyyymmdd n)) n))))
           (equal (dr-date-from-yyyymmdd n) :invalid))
  :rule-classes nil
  :hints (("Goal" :use dr-1-from-yyyymmdd-exact)))

;; ---------------------------------------------------------------------------------------------
;; (c) date_from_iso

;; The decimal digits of a natural below 10^4 and below 10^2.
(local
 (defthm dr-four-digits
   (implies (and (natp y) (< y 10000))
            (equal (+ (* 1000 (floor y 1000))
                      (* 100 (mod (floor y 100) 10))
                      (* 10 (mod (floor y 10) 10))
                      (mod y 10))
                   y))
   :rule-classes nil))

(local
 (defthm dr-two-digits
   (implies (and (natp y) (< y 100))
            (equal (+ (* 10 (floor y 10)) (mod y 10)) y))
   :rule-classes nil))

;; The theory of the glue lemmas: the built-in rules, without the definitions of floor and mod.
(local (deftheory dr-base-theory
         (set-difference-theories (theory 'ground-zero)
                                  '(floor mod (:executable-counterpart floor)
                                    (:executable-counterpart mod)))))

;; The ISO text of a date with digits d0 d1 d2 d3 - d5 d6 - d8 d9, and its number.
(local (defmacro dr1-text ()
         '(list (+ 48 d0) (+ 48 d1) (+ 48 d2) (+ 48 d3) 45 (+ 48 d5) (+ 48 d6) 45 (+ 48 d8)
                (+ 48 d9))))
(local (defmacro dr1-number ()
         '(+ (* 10000000 d0) (* 1000000 d1) (* 100000 d2) (* 10000 d3) (* 1000 d5) (* 100 d6)
             (* 10 d8) d9)))
(local (defmacro dr1-digits-p ()
         '(and (natp d0) (< d0 10) (natp d1) (< d1 10) (natp d2) (< d2 10) (natp d3) (< d3 10)
               (natp d5) (< d5 10) (natp d6) (< d6 10) (natp d8) (< d8 10) (natp d9) (< d9 10))))

;; The digits of a grid date x, as dr-iso-of writes them.
(local (defmacro dr1-date-digits ()
         '((d0 (floor (dr-year x) 1000)) (d1 (mod (floor (dr-year x) 100) 10))
           (d2 (mod (floor (dr-year x) 10) 10)) (d3 (mod (dr-year x) 10))
           (d5 (floor (dr-month x) 10)) (d6 (mod (dr-month x) 10))
           (d8 (floor (dr-day x) 10)) (d9 (mod (dr-day x) 10)))))

;; dr-iso-digits at a constant position.
(local
 (defthm dr-iso-digits-open
   (implies (and (syntaxp (quotep i)) (natp i))
            (equal (dr-iso-digits input i n)
                   (if (> i 9)
                       n
                     (if (or (equal i 4) (equal i 7))
                         (dr-iso-digits input (+ 1 i) n)
                       (if (or (< (nth i input) 48) (> (nth i input) 57))
                           :invalid
                         (dr-iso-digits input (+ 1 i) (+ (* 10 n) (- (nth i input) 48))))))))
   :hints (("Goal" :expand ((dr-iso-digits input i n))))))

;; date_from_iso of such a text is date_from_yyyymmdd of its number.
(local
 (defthm dr-iso-digits-of-text
   (implies (dr1-digits-p)
            (equal (dr-iso-digits (dr1-text) 0 0) (dr1-number)))
   :hints (("Goal" :in-theory (disable dr-iso-digits)))))

(local
 (defthm dr-from-iso-of-text
   (implies (dr1-digits-p)
            (equal (dr-date-from-iso (dr1-text))
                   (dr-date-from-yyyymmdd (dr1-number))))
   :hints (("Goal" :in-theory (union-theories (theory 'dr-base-theory)
                                              '(dr-date-from-iso dr-iso-digits-of-text))))))

(local
 (defthm dr-digit-sum-generic
   (implies (and (equal (+ (* 1000 a) (* 100 b) (* 10 c) e) y)
                 (equal (+ (* 10 f) g) m)
                 (equal (+ (* 10 h) i) d))
            (equal (+ (* 10000000 a) (* 1000000 b) (* 100000 c) (* 10000 e)
                      (* 1000 f) (* 100 g) (* 10 h) i)
                   (+ (* y 10000) (* m 100) d)))
   :rule-classes nil))

;; The digits of a grid date are decimal digits, and its number is yyyymmdd.
(local
 (defthm dr-date-digit-facts
   (implies (dr-grid-date-p x)
            (let ((y (dr-year x)) (m (dr-month x)) (d (dr-day x)))
              (and (natp (floor y 1000)) (< (floor y 1000) 10)
                   (natp (mod (floor y 100) 10)) (< (mod (floor y 100) 10) 10)
                   (natp (mod (floor y 10) 10)) (< (mod (floor y 10) 10) 10)
                   (natp (mod y 10)) (< (mod y 10) 10)
                   (natp (floor m 10)) (< (floor m 10) 10)
                   (natp (mod m 10)) (< (mod m 10) 10)
                   (natp (floor d 10)) (< (floor d 10) 10)
                   (natp (mod d 10)) (< (mod d 10) 10))))
   :rule-classes nil))

(local
 (defthm dr-date-digit-sum
   (implies (dr-grid-date-p x)
            (let ((y (dr-year x)) (m (dr-month x)) (d (dr-day x)))
              (equal (+ (* 10000000 (floor y 1000)) (* 1000000 (mod (floor y 100) 10))
                        (* 100000 (mod (floor y 10) 10)) (* 10000 (mod y 10))
                        (* 1000 (floor m 10)) (* 100 (mod m 10))
                        (* 10 (floor d 10)) (mod d 10))
                     (dr-yyyymmdd-of x))))
   :rule-classes nil
   :hints (("Goal" :use ((:instance dr-four-digits (y (dr-year x)))
                         (:instance dr-two-digits (y (dr-month x)))
                         (:instance dr-two-digits (y (dr-day x)))
                         (:instance dr-digit-sum-generic
                                    (y (dr-year x)) (m (dr-month x)) (d (dr-day x))
                                    (a (floor (dr-year x) 1000))
                                    (b (mod (floor (dr-year x) 100) 10))
                                    (c (mod (floor (dr-year x) 10) 10))
                                    (e (mod (dr-year x) 10))
                                    (f (floor (dr-month x) 10)) (g (mod (dr-month x) 10))
                                    (h (floor (dr-day x) 10)) (i (mod (dr-day x) 10))))
            :in-theory (union-theories (theory 'dr-base-theory)
                                       '(dr-yyyymmdd-of dr-grid-date-p))))))

;; date_from_iso of the ISO text of a grid date is that date.
(local
 (defthm dr-from-iso-of-iso
   (implies (dr-grid-date-p x)
            (equal (dr-date-from-iso (dr-iso-of x)) x))
   :hints (("Goal" :use (dr-date-digit-facts dr-date-digit-sum
                         (:instance dr-1-from-yyyymmdd-exact
                                    (n (+ (* 10000000 (floor (dr-year x) 1000))
                                          (* 1000000 (mod (floor (dr-year x) 100) 10))
                                          (* 100000 (mod (floor (dr-year x) 10) 10))
                                          (* 10000 (mod (dr-year x) 10))
                                          (* 1000 (floor (dr-month x) 10))
                                          (* 100 (mod (dr-month x) 10))
                                          (* 10 (floor (dr-day x) 10))
                                          (mod (dr-day x) 10)))))
            :in-theory (union-theories (theory 'dr-base-theory)
                                       '(dr-iso-of dr-digit-octet dr-from-iso-of-text))))))

;; The digits of the number of a text: floor and mod recover them.
(local
 (defthm dr-number-digits
   (implies (dr1-digits-p)
            (let ((n (dr1-number)))
              (and (equal (floor (floor n 10000) 1000) d0)
                   (equal (mod (floor (floor n 10000) 100) 10) d1)
                   (equal (mod (floor (floor n 10000) 10) 10) d2)
                   (equal (mod (floor n 10000) 10) d3)
                   (equal (floor (mod (floor n 100) 100) 10) d5)
                   (equal (mod (mod (floor n 100) 100) 10) d6)
                   (equal (floor (mod n 100) 10) d8)
                   (equal (mod (mod n 100) 10) d9))))
   :hints (("Goal"
            :use ((:instance dr-floor-mod-digits (k 10000)
                             (q (+ (* 1000 d0) (* 100 d1) (* 10 d2) d3))
                             (r (+ (* 1000 d5) (* 100 d6) (* 10 d8) d9)))
                  (:instance dr-floor-mod-digits (k 100)
                             (q (+ (* 100000 d0) (* 10000 d1) (* 1000 d2) (* 100 d3)
                                   (* 10 d5) d6))
                             (r (+ (* 10 d8) d9)))
                  (:instance dr-floor-mod-digits (k 100)
                             (q (+ (* 1000 d0) (* 100 d1) (* 10 d2) d3))
                             (r (+ (* 10 d5) d6)))
                  (:instance dr-floor-mod-digits (k 1000) (q d0)
                             (r (+ (* 100 d1) (* 10 d2) d3)))
                  (:instance dr-floor-mod-digits (k 100) (q (+ (* 10 d0) d1))
                             (r (+ (* 10 d2) d3)))
                  (:instance dr-floor-mod-digits (k 10) (q d0) (r d1))
                  (:instance dr-floor-mod-digits (k 10) (q (+ (* 100 d0) (* 10 d1) d2))
                             (r d3))
                  (:instance dr-floor-mod-digits (k 10) (q (+ (* 10 d0) d1)) (r d2))
                  (:instance dr-floor-mod-digits (k 10) (q d5) (r d6))
                  (:instance dr-floor-mod-digits (k 10) (q d8) (r d9)))
            :in-theory (disable dr-floor-mod-digits)))))

;; An accepted text: its date's ISO text is the input.
(local
 (defthm dr-iso-of-from-yyyymmdd-of-number
   (implies (and (dr1-digits-p)
                 (not (equal (dr-date-from-yyyymmdd (dr1-number)) :invalid)))
            (equal (dr-iso-of (dr-date-from-yyyymmdd (dr1-number))) (dr1-text)))
   :hints (("Goal" :use dr-number-digits
            :in-theory (e/d (dr-date-from-yyyymmdd) (dr-number-digits))))))

(local
 (defthm dr-iso-of-from-iso-list
   (implies (and (dr1-digits-p)
                 (not (equal (dr-date-from-iso (dr1-text)) :invalid)))
            (and (dr-grid-date-p (dr-date-from-iso (dr1-text)))
                 (equal (dr-iso-of (dr-date-from-iso (dr1-text))) (dr1-text))))
   :hints (("Goal" :use (dr-iso-of-from-yyyymmdd-of-number
                         (:instance dr-1-from-yyyymmdd-exact (n (dr1-number))))
            :in-theory (union-theories (theory 'dr-base-theory) '(dr-from-iso-of-text))))))

(local
 (defthm dr-octets-10-as-list
   (implies (and (mm-octetsp input) (equal (len input) 10))
            (equal (list (nth 0 input) (nth 1 input) (nth 2 input) (nth 3 input)
                         (nth 4 input) (nth 5 input) (nth 6 input) (nth 7 input)
                         (nth 8 input) (nth 9 input))
                   input))
   :rule-classes nil
   :hints (("Goal" :expand ((len input) (len (cdr input)) (len (cddr input))
                            (len (cdddr input)) (len (cddddr input))
                            (len (nthcdr 5 input)) (len (nthcdr 6 input))
                            (len (nthcdr 7 input)) (len (nthcdr 8 input))
                            (len (nthcdr 9 input)) (len (nthcdr 10 input)))
            :in-theory (enable mm-octetsp nth)))))

(local
 (defthm dr-from-iso-exact-list
   (implies (and (integerp a0) (integerp a1) (integerp a2) (integerp a3) (integerp a4)
                 (integerp a5) (integerp a6) (integerp a7) (integerp a8) (integerp a9)
                 (not (equal (dr-date-from-iso (list a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)) :invalid)))
            (and (dr-grid-date-p (dr-date-from-iso (list a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)))
                 (equal (dr-iso-of (dr-date-from-iso (list a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)))
                        (list a0 a1 a2 a3 a4 a5 a6 a7 a8 a9))))
   :rule-classes nil
   :hints (("Goal" :use ((:instance dr-iso-of-from-iso-list
                                    (d0 (- a0 48)) (d1 (- a1 48)) (d2 (- a2 48))
                                    (d3 (- a3 48)) (d5 (- a5 48)) (d6 (- a6 48))
                                    (d8 (- a8 48)) (d9 (- a9 48))))
            :in-theory (disable dr-iso-of-from-iso-list dr-iso-of dr-grid-date-p
                                dr-date-from-yyyymmdd)))))

(defthm dr-1-from-iso-exact
  (and (implies (and (mm-octetsp input)
                     (not (equal (dr-date-from-iso input) :invalid)))
                (and (dr-grid-date-p (dr-date-from-iso input))
                     (equal input (dr-iso-of (dr-date-from-iso input)))))
       (implies (dr-grid-date-p x)
                (equal (dr-date-from-iso (dr-iso-of x)) x)))
  :rule-classes nil
  :hints (("Goal" :use (dr-octets-10-as-list
                        (:instance dr-from-iso-exact-list
                                   (a0 (nth 0 input)) (a1 (nth 1 input)) (a2 (nth 2 input))
                                   (a3 (nth 3 input)) (a4 (nth 4 input)) (a5 (nth 5 input))
                                   (a6 (nth 6 input)) (a7 (nth 7 input)) (a8 (nth 8 input))
                                   (a9 (nth 9 input))))
           :in-theory (e/d (mm-octetsp)
                           (dr-iso-of dr-grid-date-p dr-date-from-iso)))
          (and stable-under-simplificationp
               '(:in-theory (e/d (mm-octetsp dr-date-from-iso)
                                 (dr-iso-of dr-grid-date-p))))))

;; ---------------------------------------------------------------------------------------------
;; (d) DatePackedEncode

(local
 (defthm dr-iso-of-octets
   (implies (dr-grid-date-p x)
            (mm-octetsp (dr-iso-of x)))
   :hints (("Goal" :use dr-date-digit-facts
            :in-theory (union-theories (theory 'dr-base-theory)
                                       '(mm-octetsp dr-iso-of dr-digit-octet
                                         acl2::unsigned-byte-listp))))))

(defthm dr-1-date-packed-encode
  (let ((bits (a7-spec-bits spec)))
    (implies (and (equal (a7-spec-count spec) 1)
                  (integerp bits) (<= 16 bits) (<= bits 32))
             (and (implies (and (mm-octetsp input)
                                (not (equal (dr-date-packed-encode spec input) :invalid)))
                           (let ((d (dr-date-from-iso input)))
                             (and (dr-real-date-p d)
                                  (equal input (dr-iso-of d))
                                  (< (dr-pack-date-of d) (expt 2 bits))
                                  (equal (dr-date-packed-encode spec input)
                                         (list (dr-pack-date-of d))))))
                  (implies (and (dr-real-date-p d)
                                (< (dr-pack-date-of d) (expt 2 bits)))
                           (equal (dr-date-packed-encode spec (dr-iso-of d))
                                  (list (dr-pack-date-of d)))))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance dr-1-from-iso-exact (x d))
                        (:instance dr-1-pack-range (x d))
                        (:instance dr-1-pack-range (x (dr-date-from-iso input))))
           :in-theory (disable dr-date-from-iso dr-iso-of dr-grid-date-p))))

;; ---------------------------------------------------------------------------------------------
;; (e) bounds

(defthm dr-1-clamp
  (implies (and (dr-real-date-p d)
                (natp bits)
                (< (dr-pack-date-of d) (expt 2 bits))
                (dr-grid-date-p ge)
                (dr-grid-date-p le))
           (and (iff (<= (dr-pack-date-of ge) (dr-pack-date-of d))
                     (dr-date<= ge d))
                (iff (<= (dr-pack-date-of d) (min (dr-pack-date-of le) (- (expt 2 bits) 1)))
                     (dr-date<= d le))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance dr-1-pack-order (a ge) (b d))
                        (:instance dr-1-pack-order (a d) (b le))
                        (:instance dr-1-pack-range (x d)))
           :in-theory (disable dr-1-pack-order dr-pack-date-of dr-date<= dr-grid-date-p))))

;; ---------------------------------------------------------------------------------------------
;; (f) the examples of A.7.3.7.2

(defthm dr-1-examples
  (and (equal (dr-pack-date 1900 1 1) 0)
       (equal (dr-pack-date 2026 10 18) 47168)
       (dr-real-date-p '(2252 5 4))
       (equal (dr-pack-date-of '(2252 5 4)) (- (expt 2 17) 1))
       (not (< (dr-pack-date-of '(2252 5 5)) (expt 2 17)))
       (dr-real-date-p '(2076 3 2))
       (equal (dr-pack-date-of '(2076 3 2)) (- (expt 2 16) 1))
       (not (< (dr-pack-date-of '(2076 3 3)) (expt 2 16))))
  :rule-classes nil)

;; 2252-05-04 is the largest real date with pack_date < 2^17, 2076-03-02 the largest with
;; pack_date < 2^16.
(defthm dr-1-largest-17
  (implies (and (dr-real-date-p d) (< (dr-pack-date-of d) (expt 2 17)))
           (dr-date<= d '(2252 5 4)))
  :rule-classes nil
  :hints (("Goal" :use (:instance dr-1-pack-order (a d) (b '(2252 5 4)))
           :in-theory (disable dr-1-pack-order dr-date<=))))

(defthm dr-1-largest-16
  (implies (and (dr-real-date-p d) (< (dr-pack-date-of d) (expt 2 16)))
           (dr-date<= d '(2076 3 2)))
  :rule-classes nil
  :hints (("Goal" :use (:instance dr-1-pack-order (a d) (b '(2076 3 2)))
           :in-theory (disable dr-1-pack-order dr-date<=))))
