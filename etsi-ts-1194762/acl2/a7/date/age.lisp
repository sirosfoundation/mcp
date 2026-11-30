; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; DR-AGE: age checks with the date instance (Annex A clause A.7.3.7.3:
; "compute the date a given number of years before a date by subtracting that number from the
; year").
;
; In words: "With le = today minus N years, the date proof shows that the subject is at
; least N years old; with ge = the day after, that it is younger, a 29 February birthday falling
; on 1 March in common years."
;
; Statement: for real dates d (birth) and T (today), a natural N with
; 1900 <= Y_T - N <= 9999, and a date attribute attribute (date_attribute_bits accepts it) of
; width bits with pack_date(d) < 2^bits, whenever date_range_setup accepts the request:
;  (a) with le = (Y_T - N, M_T, D_T) (dr-years-before; a grid date, possibly a day the calendar
;      lacks) and (lo, hi) = date_range_setup(attribute, encode_date_params(NONE, le)):
;      pack_date(d) <= hi exactly when T is on or after the N-th birthday of d
;                                                   dr-age-at-least;
;  (b) with ge the next grid date after (Y_T - N, M_T, D_T) (dr-grid-succ; requires
;      Y_T - N + 1 <= 9999 when that is 31 December): lo = pack_date(ge) <= pack_date(d) exactly
;      when T is before the N-th birthday           dr-age-younger.
; The N-th birthday is the same month and day N years later, 29 February falling on 1 March in
; common years (dr-nth-birthday). The calendar facts on dates alone:
; dr-age-calendar-at-least, dr-age-calendar-younger.
; Statement helpers: dr-nth-birthday, dr-years-before, dr-grid-succ.
; Hypotheses: as stated, including the acceptance of date_range_setup. Assumptions: none.
; Representation details: the theorems do not
; assume that date_attribute_bits accepts the attribute or that Y_T - N <= 9999 (the acceptance of
; date_range_setup and today's year give both); in (b), "requires Y_T - N + 1 <= 9999 when that
; is 31 December" is the hypothesis that D_T < 31, M_T < 12 or Y_T - N < 9999.

(in-package "ETSI-CD")

(include-book "params")

;; ---------------------------------------------------------------------------------------------
;; Statement helpers

;; The N-th birthday of the birth date d: the same month and day N years later, 29 February
;; falling on 1 March in common years.
(defun dr-nth-birthday (d n)
  (let ((y (+ (dr-year d) n)))
    (if (and (equal (dr-month d) 2)
             (equal (dr-day d) 29)
             (not (equal (dr-days-in-month y 2) 29)))
        (list y 3 1)
      (list y (dr-month d) (dr-day d)))))

;; Today minus N years: (Y_T - N, M_T, D_T) (A.7.3.7.3: "subtracting that number from the year";
;; the result may be a day the calendar lacks).
(defun dr-years-before (today n)
  (list (- (dr-year today) n) (dr-month today) (dr-day today)))

;; The next date of the 31-day grid: the next day, or day 1 of the next month, or 1 January of
;; the next year.
(defun dr-grid-succ (x)
  (cond ((< (dr-day x) 31) (list (dr-year x) (dr-month x) (+ 1 (dr-day x))))
        ((< (dr-month x) 12) (list (dr-year x) (+ 1 (dr-month x)) 1))
        (t (list (+ 1 (dr-year x)) 1 1))))

(local (include-book "arithmetic-5/top" :dir :system))

;; ---------------------------------------------------------------------------------------------
;; The calendar (dates only)

;; days_in_month: 28 or 29 in February, 30 or 31 otherwise.
(local
 (defthm dr-days-in-month-cases
   (and (implies (equal m 2)
                 (or (equal (dr-days-in-month y m) 28) (equal (dr-days-in-month y m) 29)))
        (implies (not (equal m 2))
                 (<= 30 (dr-days-in-month y m)))
        (<= (dr-days-in-month y m) 31))
   :rule-classes nil))

(local
 (defthm dr-days-in-month-bounds
   (and (<= 28 (dr-days-in-month y m))
        (<= (dr-days-in-month y m) 31))
   :rule-classes :linear))

;; "At least N": the birth date is on or before today minus N years exactly when today is on or
;; after the N-th birthday.
(defthm dr-age-calendar-at-least
  (implies (and (dr-real-date-p d)
                (dr-real-date-p today)
                (natp n))
           (iff (dr-date<= d (dr-years-before today n))
                (dr-date<= (dr-nth-birthday d n) today)))
  :rule-classes nil
  :hints (("Goal" :use ((:instance dr-days-in-month-cases (y (dr-year today)) (m 2))
                        (:instance dr-days-in-month-cases (y (dr-year d)) (m 2)))
           :in-theory (disable dr-days-in-month))))

(local
 (defthm dr-grid-succ-order
   (implies (and (dr-grid-date-p d) (dr-grid-date-p bnd))
            (iff (dr-date<= (dr-grid-succ bnd) d)
                 (not (dr-date<= d bnd))))
   :rule-classes nil))

(local
 (defthm dr-pack-grid-succ
   (implies (and (dr-grid-date-p bnd)
                 (or (< (dr-day bnd) 31) (< (dr-month bnd) 12) (< (dr-year bnd) 9999)))
            (and (dr-grid-date-p (dr-grid-succ bnd))
                 (equal (dr-pack-date-of (dr-grid-succ bnd))
                        (+ 1 (dr-pack-date-of bnd)))))
   :rule-classes nil))

(local
 (defthm dr-years-before-grid
   (implies (and (dr-real-date-p today) (natp n) (<= 1900 (- (dr-year today) n)))
            (dr-grid-date-p (dr-years-before today n)))
   :rule-classes (:rewrite (:rewrite :corollary
                                     (implies (and (dr-real-date-p today) (natp n)
                                                   (<= 1900 (- (dr-year today) n)))
                                              (dr-grid-date-p (dr-years-before today n)))))))

(local
 (defthm dr-real-is-grid
   (implies (dr-real-date-p x) (dr-grid-date-p x))
   :rule-classes nil))

(local
 (defthm dr-grid-fields
   (implies (dr-grid-date-p x)
            (and (integerp (dr-year x)) (integerp (dr-month x)) (integerp (dr-day x))))
   :rule-classes nil))

(local
 (defthm dr-nth-birthday-fields
   (implies (and (dr-real-date-p d) (natp n))
            (and (integerp (dr-year (dr-nth-birthday d n)))
                 (integerp (dr-month (dr-nth-birthday d n)))
                 (integerp (dr-day (dr-nth-birthday d n)))))
   :rule-classes nil))

;; The calendar order on triples of integers is total.
(local
 (defthm dr-date-total
   (implies (and (integerp (dr-year a)) (integerp (dr-month a)) (integerp (dr-day a))
                 (integerp (dr-year b)) (integerp (dr-month b)) (integerp (dr-day b)))
            (iff (dr-date< a b) (not (dr-date<= b a))))
   :rule-classes nil))

;; "Younger than N": the birth date is on or after the grid successor of today minus N years
;; exactly when today is before the N-th birthday.
(defthm dr-age-calendar-younger
  (implies (and (dr-real-date-p d)
                (dr-real-date-p today)
                (natp n)
                (<= 1900 (- (dr-year today) n)))
           (iff (dr-date<= (dr-grid-succ (dr-years-before today n)) d)
                (dr-date< today (dr-nth-birthday d n))))
  :rule-classes nil
  :hints (("Goal" :use (dr-age-calendar-at-least
                        dr-years-before-grid
                        (:instance dr-real-is-grid (x d))
                        (:instance dr-real-is-grid (x today))
                        (:instance dr-grid-fields (x today))
                        (:instance dr-grid-succ-order (bnd (dr-years-before today n)))
                        dr-nth-birthday-fields
                        (:instance dr-date-total (a today) (b (dr-nth-birthday d n))))
           :in-theory (disable dr-days-in-month dr-grid-succ dr-years-before dr-nth-birthday
                               dr-years-before-grid dr-date<= dr-date< dr-grid-date-p
                               dr-real-date-p))))

;; ---------------------------------------------------------------------------------------------
;; The requests (date_range_setup on the encoded bounds)

(local
 (defthm dr-bound-p-of-grid
   (implies (dr-grid-date-p x) (dr-bound-p x))
   :rule-classes nil))

(local
 (defthm dr-bound-p-of-none
   (dr-bound-p :none)
   :rule-classes nil))

(local
 (defthm dr-not-none-of-grid
   (implies (dr-grid-date-p x) (not (equal x :none)))))

(local
 (defthm dr-succ-grid
   (implies (and (dr-grid-date-p bnd)
                 (or (< (dr-day bnd) 31) (< (dr-month bnd) 12) (< (dr-year bnd) 9999)))
            (dr-grid-date-p (dr-grid-succ bnd)))
   :rule-classes nil
   :hints (("Goal" :use dr-pack-grid-succ))))

;; The fields of today minus N years (for the condition of (b)).
(local
 (defthm dr-years-before-fields
   (implies (or (< (dr-day today) 31) (< (dr-month today) 12) (< (- (dr-year today) n) 9999))
            (or (< (dr-day (dr-years-before today n)) 31)
                (< (dr-month (dr-years-before today n)) 12)
                (< (dr-year (dr-years-before today n)) 9999)))
   :rule-classes nil))

(local
 (defthm dr-hi-of-is-min
   (implies (dr-grid-date-p le)
            (equal (dr-hi-of le bits)
                   (min (dr-pack-date-of le) (- (expt 2 bits) 1))))
   :hints (("Goal" :in-theory (disable dr-pack-date-of dr-grid-date-p)))))

;; hi of the "at least" request, as a variable s: pack_date(d) <= hi exactly when d <= le.
(local
 (defthm dr-age-le-abstract
   (implies (and (equal s (list (dr-lo-of :none) (dr-hi-of le bits)))
                 (dr-grid-date-p le) (dr-real-date-p d)
                 (natp bits) (< (dr-pack-date-of d) (expt 2 bits)))
            (iff (<= (dr-pack-date-of d) (nth 1 s))
                 (dr-date<= d le)))
   :rule-classes nil
   :hints (("Goal" :use ((:instance dr-1-clamp (ge le)))
            :in-theory (disable dr-pack-date-of dr-grid-date-p dr-real-date-p
                                dr-date<=)))))

;; lo of the "younger" request, as a variable s: lo = pack_date(ge), and lo <= pack_date(d)
;; exactly when ge <= d.
(local
 (defthm dr-age-ge-abstract
   (implies (and (equal s (list (dr-lo-of ge) (dr-hi-of :none bits)))
                 (dr-grid-date-p ge) (dr-real-date-p d)
                 (natp bits) (< (dr-pack-date-of d) (expt 2 bits)))
            (and (equal (nth 0 s) (dr-pack-date-of ge))
                 (iff (<= (nth 0 s) (dr-pack-date-of d))
                      (dr-date<= ge d))))
   :rule-classes nil
   :hints (("Goal" :use ((:instance dr-1-clamp (le ge)))
            :in-theory (disable dr-pack-date-of dr-grid-date-p dr-real-date-p
                                dr-date<=)))))

(local
 (defthm dr-age-bits-natp
   (implies (and (integerp bits) (<= 16 bits))
            (natp bits))
   :rule-classes nil))

;; (a) "At least N years old": with le = today minus N years and (lo, hi) the setup of the
;; request, pack_date(d) <= hi exactly when today is on or after the N-th birthday of d.
(defthm dr-age-at-least
  (let* ((le (dr-years-before today n))
         (bits (a7-attr-bits attr))
         (setup (dr-date-range-setup attr (dr-encode-date-params :none le)))
         (hi (nth 1 setup)))
    (implies (and (dr-real-date-p d) (dr-real-date-p today) (natp n)
                  (<= 1900 (- (dr-year today) n))
                  (< (dr-pack-date-of d) (expt 2 bits))
                  (not (equal setup :invalid)))
             (iff (<= (dr-pack-date-of d) hi)
                  (dr-date<= (dr-nth-birthday d n) today))))
  :rule-classes nil
  :hints (("Goal"
           :use (dr-age-calendar-at-least
                 dr-years-before-grid
                 (:instance dr-bound-p-of-grid (x (dr-years-before today n)))
                 dr-bound-p-of-none
                 (:instance dr-not-none-of-grid (x (dr-years-before today n)))
                 (:instance dr-2-setup-of-encode (ge :none) (le (dr-years-before today n)))
                 (:instance dr-age-bits-natp (bits (a7-attr-bits attr)))
                 (:instance dr-age-le-abstract
                            (s (dr-date-range-setup attr (dr-encode-date-params
                                                          :none (dr-years-before today n))))
                            (le (dr-years-before today n))
                            (bits (a7-attr-bits attr))))
           :in-theory (theory 'minimal-theory))))

;; (b) "Younger than N": with ge the grid successor of today minus N years (in the grid: not 31
;; December 9999) and (lo, hi) the setup of the request, lo = pack_date(ge), and
;; lo <= pack_date(d) exactly when today is before the N-th birthday of d.
(defthm dr-age-younger
  (let* ((ge (dr-grid-succ (dr-years-before today n)))
         (bits (a7-attr-bits attr))
         (setup (dr-date-range-setup attr (dr-encode-date-params ge :none)))
         (lo (nth 0 setup)))
    (implies (and (dr-real-date-p d) (dr-real-date-p today) (natp n)
                  (<= 1900 (- (dr-year today) n))
                  (or (< (dr-day today) 31) (< (dr-month today) 12)
                      (< (- (dr-year today) n) 9999))
                  (< (dr-pack-date-of d) (expt 2 bits))
                  (not (equal setup :invalid)))
             (and (equal lo (dr-pack-date-of ge))
                  (iff (<= lo (dr-pack-date-of d))
                       (dr-date< today (dr-nth-birthday d n))))))
  :rule-classes nil
  :hints (("Goal"
           :use (dr-age-calendar-younger
                 dr-years-before-grid
                 (:instance dr-succ-grid (bnd (dr-years-before today n)))
                 (:instance dr-years-before-fields)
                 (:instance dr-bound-p-of-grid (x (dr-grid-succ (dr-years-before today n))))
                 dr-bound-p-of-none
                 (:instance dr-not-none-of-grid (x (dr-grid-succ (dr-years-before today n))))
                 (:instance dr-2-setup-of-encode (ge (dr-grid-succ (dr-years-before today n)))
                            (le :none))
                 (:instance dr-age-bits-natp (bits (a7-attr-bits attr)))
                 (:instance dr-age-ge-abstract
                            (s (dr-date-range-setup attr (dr-encode-date-params
                                                          (dr-grid-succ
                                                           (dr-years-before today n))
                                                          :none)))
                            (ge (dr-grid-succ (dr-years-before today n)))
                            (bits (a7-attr-bits attr))))
           :in-theory (theory 'minimal-theory))))
