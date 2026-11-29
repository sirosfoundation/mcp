; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Annex A of ETSI TS 119 476-2, clauses A.7.3.7.1 and A.7.3.7.2 (the date instance of the range
; proof: its identifiers and the date attribute type): Table A.7.3.7.1-1, pack_date,
; DatePackedEncode, date_from_iso, days_in_month, and date_from_yyyymmdd (specified in
; A.7.3.7.3; date_from_iso calls it). Definitions only.
;
; Representation (see ../envelope/encoding.lisp): a date (year, month, day) is the list
; (year month day); NONE is :NONE.

(in-package "ETSI-CD")

(include-book "../envelope/schema")

;; ---------------------------------------------------------------------------------------------
;; Table A.7.3.7.1-1: identifiers of the date instance

(defconst *dr-plugin-id* (mm-ascii "date-range/1"))
(defconst *dr-type-date* (mm-ascii "date-packed"))
(defconst *dr-dst-challenge* (mm-ascii "ETSI-TS-119-476-2/BBS-CD/1/date-range/challenge"))
(defconst *dr-dst-challenge-h2s* (mm-ascii "ETSI-TS-119-476-2/BBS-CD/1/date-range/challenge-h2s"))

(defun dr-year (date) (nth 0 date))
(defun dr-month (date) (nth 1 date))
(defun dr-day (date) (nth 2 date))

;; ---------------------------------------------------------------------------------------------
;; A.7.3.7.2 pack_date(year, month, day)
;;   RETURN (year - 1900) * 372 + (month - 1) * 31 + (day - 1)

(defun dr-pack-date (year month day)
  (+ (* (- year 1900) 372) (* (- month 1) 31) (- day 1)))

;; A.7.3.7.3: "pack_date(ge) stands for pack_date(year, month, day) with (year, month, day) =
;; ge."
(defun dr-pack-date-of (date)
  (dr-pack-date (dr-year date) (dr-month date) (dr-day date)))

;; ---------------------------------------------------------------------------------------------
;; A.7.3.7.3 date_from_yyyymmdd(n)
;;
;;   IF n > 99991231: RETURN INVALID
;;   year = Floor(n / 10000); month = Floor(n / 100) mod 100; day = n mod 100
;;   IF year < 1900 OR year > 9999 OR month < 1 OR month > 12 OR day < 1 OR day > 31:
;;     RETURN INVALID
;;   RETURN (year, month, day)
;;
;; n is a non-negative integer (input).

(defun dr-date-from-yyyymmdd (n)
  (if (> n 99991231)
      :invalid
    (let ((year (floor n 10000))
          (month (mod (floor n 100) 100))
          (day (mod n 100)))
      (if (or (< year 1900) (> year 9999) (< month 1) (> month 12) (< day 1) (> day 31))
          :invalid
        (list year month day)))))

;; ---------------------------------------------------------------------------------------------
;; A.7.3.7.2 date_from_iso(input)
;;
;;   // 0x2D is "-", and 0x30 to 0x39 are the ASCII digits
;;   IF Length(input) != 10 OR input[4] != 0x2D OR input[7] != 0x2D: RETURN INVALID
;;   n = 0
;;   FOR i IN 0 UP TO 9
;;     IF i != 4 AND i != 7
;;       IF input[i] < 0x30 OR input[i] > 0x39: RETURN INVALID
;;       n = 10 * n + (input[i] - 0x30)
;;   RETURN date_from_yyyymmdd(n)

(defun dr-iso-digits (input i n)
  (declare (xargs :measure (nfix (- 10 (nfix i)))))
  (if (or (not (natp i)) (> i 9))
      n
    (if (or (equal i 4) (equal i 7))
        (dr-iso-digits input (+ 1 i) n)
      (let ((o (nth i input)))
        (if (or (< o #x30) (> o #x39))
            :invalid
          (dr-iso-digits input (+ 1 i) (+ (* 10 n) (- o #x30))))))))

(defun dr-date-from-iso (input)
  (if (or (not (equal (len input) 10))
          (not (equal (nth 4 input) #x2D))
          (not (equal (nth 7 input) #x2D)))
      :invalid
    (let ((n (dr-iso-digits input 0 0)))
      (if (eq n :invalid)
          :invalid
        (dr-date-from-yyyymmdd n)))))

;; ---------------------------------------------------------------------------------------------
;; A.7.3.7.2 days_in_month(year, month)
;;
;;   IF month == 2
;;     IF (year mod 4 == 0 AND year mod 100 != 0) OR year mod 400 == 0: RETURN 29
;;     RETURN 28
;;   IF month == 4 OR month == 6 OR month == 9 OR month == 11: RETURN 30
;;   RETURN 31

(defun dr-days-in-month (year month)
  (cond ((equal month 2)
         (if (or (and (equal (mod year 4) 0) (not (equal (mod year 100) 0)))
                 (equal (mod year 400) 0))
             29
           28))
        ((or (equal month 4) (equal month 6) (equal month 9) (equal month 11)) 30)
        (t 31)))

;; ---------------------------------------------------------------------------------------------
;; A.7.3.7.2 DatePackedEncode(spec, input): the procedure encode(spec, input) of the attribute
;; handler of the type TYPE_DATE (A.7.1.5).
;;
;;   IF spec.count != 1 OR spec.bits < 16 OR spec.bits > 32: RETURN INVALID
;;   date = date_from_iso(input); IF date is INVALID: RETURN INVALID
;;   (year, month, day) = date
;;   IF day > days_in_month(year, month): RETURN INVALID
;;   v = pack_date(year, month, day)
;;   IF NOT scalar_fits(v, spec.bits): RETURN INVALID
;;   RETURN (v)

(defun dr-date-packed-encode (spec input)
  (if (or (not (equal (a7-spec-count spec) 1))
          (< (a7-spec-bits spec) 16)
          (> (a7-spec-bits spec) 32))
      :invalid
    (let ((date (dr-date-from-iso input)))
      (if (eq date :invalid)
          :invalid
        (let ((year (dr-year date))
              (month (dr-month date))
              (day (dr-day date)))
          (if (> day (dr-days-in-month year month))
              :invalid
            (let ((v (dr-pack-date year month day)))
              (if (not (a7-scalar-fits v (a7-spec-bits spec)))
                  :invalid
                (list v)))))))))
