; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; DR-2: parameters and bounds of the date instance (Annex A clauses
; A.7.3.7.3, A.7.3.7.5; acl2/a7/date/plugin.lisp).
;
; In words: "date_range_setup accepts exactly the canonical parameters of valid bounds with
; lo < hi for a date attribute, and then lo = pack_date(ge) or 0 and hi is the smaller of
; pack_date(le) and 2^bits - 1, so 0 <= lo < hi < 2^32."
;
; Statement:
;  (a) on octet strings, decode_date_params(params) = (ge, le) exactly when ge, le are each NONE
;      or a grid date, not both NONE, and params = encode_date_params(ge, le)
;                                                   dr-2-decode-params-exact;
;  (b) on octet strings that decode_date_params accepts,
;      encode_date_params(decode_date_params(params)) = params (the decoder accepts only
;      canonical encodings)
;                                                   dr-2-decode-canonical;
;  (c) date_range_setup(attribute, params) = (lo, hi) exactly when attribute is a Scalars
;      attribute with type_id = "date-packed", count = 1, an integer bits with 16 <= bits <= 32,
;      params is as in (a), lo = pack_date(ge) (0 if ge is NONE), hi = min(pack_date(le),
;      2^bits - 1) (2^bits - 1 if le is NONE) and lo < hi; then
;      0 <= lo < hi <= 2^bits - 1 < 2^32 < r      dr-2-setup-accepts, dr-2-setup-when,
;                                                   dr-2-setup-range; on encoded bounds (the
;      requests of DR-AGE), the direction "accepts => conditions" without the octet-string
;      hypothesis                                  dr-2-setup-of-encode;
;  (d) DateRangeCheckRequest returns VALID exactly when date_range_setup accepts
;                                                   dr-2-check-request-exact;
;  (e) with only ge, k(hi - lo) <= bits, with equality exactly when pack_date(ge) < 2^(bits-1)
;      (the NOTE of A.7.3.7.3)                      dr-2-ge-only-k;
;      the rows of Table A.7.3.7.3-1 (ground)       dr-2-table.
; Statement helpers: dr-bound-p (NONE or a grid date), dr-lo-of,
; dr-hi-of. Hypotheses: params an octet string. Assumptions: none.

(in-package "ETSI-CD")

(include-book "dates")

;; ---------------------------------------------------------------------------------------------
;; Statement helpers

;; A bound of the request parameters: NONE or a grid date.
(defun dr-bound-p (x)
  (or (eq x :none) (dr-grid-date-p x)))

;; lo and hi of date_range_setup from the decoded bounds (A.7.3.7.3).
(defun dr-lo-of (ge)
  (if (eq ge :none) 0 (dr-pack-date-of ge)))

(defun dr-hi-of (le bits)
  (let ((max (- (expt 2 bits) 1)))
    (if (and (not (eq le :none)) (< (dr-pack-date-of le) max))
        (dr-pack-date-of le)
      max)))

(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "kestrel/bv-lists/unsigned-byte-listp" :dir :system))
(local (include-book "kestrel/bv/bvchop" :dir :system))

;; ---------------------------------------------------------------------------------------------
;; Octets

(local
 (defthm dr-os2ip-of-i2osp
   (implies (and (natp n) (natp x) (< x (expt 2 (* 8 n))))
            (equal (mm-os2ip (mm-i2osp x n)) x))
   :hints (("Goal" :in-theory (enable unsigned-byte-p mm-os2ip mm-i2osp)))))

(local
 (defthm dr-i2osp-of-os2ip
   (implies (and (mm-octetsp x) (equal n (len x)))
            (equal (mm-i2osp (mm-os2ip x) n) x))
   :hints (("Goal" :in-theory (enable mm-os2ip mm-i2osp mm-octetsp)))))

(local
 (defthm dr-unsigned-byte-p-of-os2ip
   (unsigned-byte-p (* 8 (len x)) (mm-os2ip x))
   :hints (("Goal" :in-theory (enable mm-os2ip)))))

(local
 (defthm dr-os2ip-bound
   (implies (equal (len x) 4)
            (< (mm-os2ip x) (expt 2 32)))
   :rule-classes :linear
   :hints (("Goal" :use dr-unsigned-byte-p-of-os2ip
            :in-theory (e/d (unsigned-byte-p) (dr-unsigned-byte-p-of-os2ip mm-os2ip))))))

(local
 (defthm dr-read-all
   (implies (and (true-listp a) (equal (len a) n))
            (equal (a7-read n a) (mv a nil)))
   :hints (("Goal" :in-theory (enable a7-read)))))

(local
 (defthm dr-os2ip-of-octet
   (implies (unsigned-byte-p 8 x)
            (equal (mm-os2ip (list x)) x))
   :hints (("Goal" :in-theory (enable mm-os2ip unsigned-byte-p)))))

(local
 (defthm dr-append-take-3-cdr-cddddr
   (implies (consp (cddddr x))
            (equal (append (take 3 (cddr x)) (cdr (cddddr x)))
                   (cddr x)))))

(local
 (defthm dr-append-take-3-cddddr
   (implies (consp (cdddr x))
            (equal (append (take 3 (cdr x)) (cddddr x))
                   (cdr x)))))

(local (include-book "arithmetic-5/top" :dir :system))

(local
 (defthm dr-read-1-of-cons
   (equal (a7-read 1 (cons x rest)) (mv (list x) rest))
   :hints (("Goal" :in-theory (enable a7-read)))))

(local
 (defthm dr-read-of-append
   (implies (and (true-listp a) (equal (len a) n))
            (equal (a7-read n (append a b)) (mv a b)))))

(local
 (defthm dr-true-listp-of-i2osp
   (true-listp (mm-i2osp x n))
   :hints (("Goal" :in-theory (enable mm-i2osp)))))

(local
 (defthm dr-yyyymmdd-range
   (implies (dr-grid-date-p x)
            (and (natp (dr-yyyymmdd-of x))
                 (<= (dr-yyyymmdd-of x) 99991231)))
   :rule-classes (:rewrite (:linear :corollary (implies (dr-grid-date-p x)
                                                        (<= (dr-yyyymmdd-of x) 99991231))))))

(local (in-theory (disable mm-i2osp mm-os2ip)))

(local
 (defthm dr-i2osp-not-keyword
   (and (not (equal (mm-i2osp x n) :abort))
        (not (equal (mm-i2osp x n) :invalid)))
   :hints (("Goal" :use dr-true-listp-of-i2osp
            :in-theory (disable dr-true-listp-of-i2osp)))))

(local
 (defthm dr-from-yyyymmdd-of-yyyymmdd
   (implies (dr-grid-date-p x)
            (equal (dr-date-from-yyyymmdd (dr-yyyymmdd-of x)) x))
   :hints (("Goal" :use (:instance dr-1-from-yyyymmdd-exact (n (dr-yyyymmdd-of x)))))))

(local
 (defthm dr-yyyymmdd-of-from-yyyymmdd
   (implies (and (natp n) (not (equal (dr-date-from-yyyymmdd n) :invalid)))
            (and (dr-grid-date-p (dr-date-from-yyyymmdd n))
                 (equal (dr-yyyymmdd-of (dr-date-from-yyyymmdd n)) n)))
   :hints (("Goal" :use dr-1-from-yyyymmdd-exact))))

(local
 (defthm dr-from-yyyymmdd-not-none
   (not (equal (dr-date-from-yyyymmdd n) :none))
   :hints (("Goal" :in-theory (enable dr-date-from-yyyymmdd)))))

(local (in-theory (disable dr-date-from-yyyymmdd dr-yyyymmdd-of)))

;; ---------------------------------------------------------------------------------------------
;; (a) decode_date_params is the inverse of encode_date_params on valid bounds

(local
 (defthm dr-decode-encode
   (implies (and (dr-bound-p ge) (dr-bound-p le)
                 (not (and (eq ge :none) (eq le :none))))
            (equal (dr-decode-date-params (dr-encode-date-params ge le))
                   (list ge le)))
   :hints (("Goal" :in-theory (e/d (a7-u8 a7-u32 a7-uint a7-read-u8 a7-read-u32 a7-read-uint)
                                   (dr-grid-date-p a7-read))
            :cases ((eq ge :none) (eq le :none))))))

(local
 (defthm dr-octetsp-facts
   (implies (mm-octetsp x)
            (and (true-listp x)
                 (mm-octetsp (nthcdr n x))
                 (implies (<= (nfix n) (len x)) (mm-octetsp (take n x)))))
   :hints (("Goal" :in-theory (enable mm-octetsp)))))

(local
 (defthm dr-decode-sound
   (implies (and (mm-octetsp params)
                 (not (equal (dr-decode-date-params params) :invalid)))
            (let ((b (dr-decode-date-params params)))
              (and (equal b (list (nth 0 b) (nth 1 b)))
                   (dr-bound-p (nth 0 b))
                   (dr-bound-p (nth 1 b))
                   (not (and (eq (nth 0 b) :none) (eq (nth 1 b) :none)))
                   (equal (dr-encode-date-params (nth 0 b) (nth 1 b)) params))))
   :hints (("Goal" :in-theory (e/d (a7-u8 a7-u32 a7-uint a7-read-u8 a7-read-u32 a7-read-uint
                                         a7-read)
                                   (dr-grid-date-p))))))

(defthm dr-2-decode-params-exact
  (implies (mm-octetsp params)
           (iff (equal (dr-decode-date-params params) (list ge le))
                (and (dr-bound-p ge)
                     (dr-bound-p le)
                     (not (and (eq ge :none) (eq le :none)))
                     (equal params (dr-encode-date-params ge le)))))
  :rule-classes nil
  :hints (("Goal" :use (dr-decode-sound dr-decode-encode)
           :in-theory (disable dr-decode-sound dr-decode-encode dr-decode-date-params
                               dr-encode-date-params dr-bound-p))))

;; (b) decode_date_params accepts only canonical encodings.
(defthm dr-2-decode-canonical
  (implies (and (mm-octetsp params)
                (not (equal (dr-decode-date-params params) :invalid)))
           (equal (dr-encode-date-params (nth 0 (dr-decode-date-params params))
                                         (nth 1 (dr-decode-date-params params)))
                  params))
  :rule-classes nil
  :hints (("Goal" :use dr-decode-sound
           :in-theory (disable dr-decode-sound dr-decode-date-params dr-encode-date-params))))

;; ---------------------------------------------------------------------------------------------
;; (c) date_range_setup

(local
 (defthm dr-expt-non-integer
   (implies (not (integerp b))
            (equal (expt 2 b) 1))))

(local
 (defthm dr-pack-of-grid-natp
   (implies (dr-grid-date-p x)
            (and (integerp (dr-pack-date-of x)) (<= 0 (dr-pack-date-of x))))
   :rule-classes (:rewrite
                  (:linear :corollary (implies (dr-grid-date-p x)
                                               (<= 0 (dr-pack-date-of x))))
                  (:type-prescription :corollary (implies (dr-grid-date-p x)
                                                          (natp (dr-pack-date-of x)))))))

(defthm dr-2-setup-accepts
  (let* ((setup (dr-date-range-setup attr params))
         (b (dr-decode-date-params params))
         (bits (a7-attr-bits attr)))
    (implies (and (mm-octetsp params)
                  (not (equal setup :invalid)))
             (and (eq (a7-attr-kind attr) :scalars)
                  (equal (a7-attr-type-id attr) *dr-type-date*)
                  (equal (a7-attr-count attr) 1)
                  (integerp bits) (<= 16 bits) (<= bits 32)
                  (not (equal b :invalid))
                  (dr-bound-p (nth 0 b))
                  (dr-bound-p (nth 1 b))
                  (not (and (eq (nth 0 b) :none) (eq (nth 1 b) :none)))
                  (equal params (dr-encode-date-params (nth 0 b) (nth 1 b)))
                  (equal setup (list (dr-lo-of (nth 0 b)) (dr-hi-of (nth 1 b) bits)))
                  (< (dr-lo-of (nth 0 b)) (dr-hi-of (nth 1 b) bits)))))
  :rule-classes nil
  :hints (("Goal" :use (dr-decode-sound)
           :in-theory (e/d (dr-date-range-setup dr-date-attribute-bits a7-scalars-spec)
                           (dr-decode-sound dr-decode-date-params dr-encode-date-params
                                            dr-grid-date-p dr-pack-date-of)))))

(defthm dr-2-setup-when
  (let ((bits (a7-attr-bits attr)))
    (implies (and (eq (a7-attr-kind attr) :scalars)
                  (equal (a7-attr-type-id attr) *dr-type-date*)
                  (equal (a7-attr-count attr) 1)
                  (integerp bits) (<= 16 bits) (<= bits 32)
                  (dr-bound-p ge) (dr-bound-p le)
                  (not (and (eq ge :none) (eq le :none)))
                  (< (dr-lo-of ge) (dr-hi-of le bits)))
             (equal (dr-date-range-setup attr (dr-encode-date-params ge le))
                    (list (dr-lo-of ge) (dr-hi-of le bits)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (e/d (dr-date-range-setup dr-date-attribute-bits a7-scalars-spec)
                                  (dr-decode-date-params dr-encode-date-params
                                   dr-grid-date-p dr-pack-date-of)))))

(local
 (defthm dr-setup-range-abstract
   (implies (and (equal s (list (dr-lo-of ge) (dr-hi-of le bits)))
                 (dr-bound-p ge) (dr-bound-p le)
                 (integerp bits) (<= 16 bits) (<= bits 32)
                 (< (dr-lo-of ge) (dr-hi-of le bits)))
            (and (natp (nth 0 s)) (natp (nth 1 s)) (< (nth 0 s) (nth 1 s))
                 (<= (nth 1 s) (- (expt 2 bits) 1))
                 (< (nth 1 s) (expt 2 32))
                 (< (expt 2 32) *mm-r*)))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (dr-lo-of dr-hi-of) (dr-grid-date-p dr-pack-date-of))))))

(defthm dr-2-setup-range
  (let* ((setup (dr-date-range-setup attr params))
         (lo (nth 0 setup))
         (hi (nth 1 setup))
         (bits (a7-attr-bits attr)))
    (implies (and (mm-octetsp params)
                  (not (equal setup :invalid)))
             (and (natp lo) (natp hi) (< lo hi)
                  (<= hi (- (expt 2 bits) 1))
                  (< hi (expt 2 32))
                  (< (expt 2 32) *mm-r*))))
  :rule-classes nil
  :hints (("Goal" :use (dr-2-setup-accepts
                        (:instance dr-setup-range-abstract
                                   (s (dr-date-range-setup attr params))
                                   (ge (nth 0 (dr-decode-date-params params)))
                                   (le (nth 1 (dr-decode-date-params params)))
                                   (bits (a7-attr-bits attr))))
           :in-theory (theory 'minimal-theory))))

;; date_range_setup on encoded bounds (the form the requests of DR-AGE use): it accepts exactly
;; when (c)'s conditions on the attribute hold and lo < hi, and then returns (lo, hi).
(defthm dr-2-setup-of-encode
  (let* ((setup (dr-date-range-setup attr (dr-encode-date-params ge le)))
         (bits (a7-attr-bits attr)))
    (implies (and (dr-bound-p ge) (dr-bound-p le)
                  (not (and (eq ge :none) (eq le :none)))
                  (not (equal setup :invalid)))
             (and (eq (a7-attr-kind attr) :scalars)
                  (equal (a7-attr-type-id attr) *dr-type-date*)
                  (equal (a7-attr-count attr) 1)
                  (integerp bits) (<= 16 bits) (<= bits 32)
                  (< (dr-lo-of ge) (dr-hi-of le bits))
                  (equal setup (list (dr-lo-of ge) (dr-hi-of le bits))))))
  :rule-classes nil
  :hints (("Goal" :in-theory (e/d (dr-date-range-setup dr-date-attribute-bits a7-scalars-spec)
                                  (dr-decode-date-params dr-encode-date-params
                                   dr-grid-date-p dr-pack-date-of)))))

;; (d) DateRangeCheckRequest.
(defthm dr-2-check-request-exact
  (equal (equal (dr-date-range-check-request attr params) :valid)
         (not (equal (dr-date-range-setup attr params) :invalid)))
  :rule-classes nil)

;; ---------------------------------------------------------------------------------------------
;; (e) the NOTE of A.7.3.7.3 and Table A.7.3.7.3-1

(local
 (encapsulate
   ()
   (local (include-book "kestrel/arithmetic-light/integer-length" :dir :system))
   (defthm dr-integer-length-le
     (implies (and (posp x) (natp b) (< x (expt 2 b)))
              (<= (integer-length x) b))
     :rule-classes nil)
   (defthm dr-integer-length-eq
     (implies (and (posp x) (posp b) (< x (expt 2 b)))
              (iff (equal (integer-length x) b)
                   (<= (expt 2 (- b 1)) x)))
     :rule-classes nil
     :hints (("Goal" :use ((:instance acl2::<-of-integer-length-arg1 (x x) (n b))
                           (:instance acl2::<-of-integer-length-arg1 (x x) (n (+ 1 b))))
              :in-theory (disable acl2::<-of-integer-length-arg1))))))

(local
 (defthm dr-expt-2-split
   (implies (integerp b)
            (and (<= (expt 2 b) (* 2 (expt 2 (+ -1 b))))
                 (<= (* 2 (expt 2 (+ -1 b))) (expt 2 b))))
   :rule-classes :linear))

(local
 (defthm dr-ge-only-abstract
   (implies (and (equal s (list (dr-lo-of ge) (dr-hi-of :none bits)))
                 (dr-grid-date-p ge)
                 (integerp bits) (<= 16 bits) (<= bits 32)
                 (< (dr-lo-of ge) (dr-hi-of :none bits)))
            (and (<= (integer-length (- (nth 1 s) (nth 0 s))) bits)
                 (iff (equal (integer-length (- (nth 1 s) (nth 0 s))) bits)
                      (< (dr-pack-date-of ge) (expt 2 (- bits 1))))))
   :rule-classes nil
   :hints (("Goal" :use ((:instance dr-integer-length-le
                                    (x (- (- (expt 2 bits) 1) (dr-pack-date-of ge)))
                                    (b bits))
                         (:instance dr-integer-length-eq
                                    (x (- (- (expt 2 bits) 1) (dr-pack-date-of ge)))
                                    (b bits))
                         )
            :in-theory (e/d (dr-lo-of dr-hi-of) (dr-grid-date-p dr-pack-date-of integer-length))))))

(local
 (defthm dr-setup-of-encode-ge
   (let* ((setup (dr-date-range-setup attr (dr-encode-date-params ge :none)))
          (bits (a7-attr-bits attr)))
     (implies (and (dr-grid-date-p ge)
                   (not (equal setup :invalid)))
              (and (integerp bits) (<= 16 bits) (<= bits 32)
                   (< (dr-lo-of ge) (dr-hi-of :none bits))
                   (equal setup (list (dr-lo-of ge) (dr-hi-of :none bits))))))
   :rule-classes nil
   :hints (("Goal" :use (:instance dr-2-setup-of-encode (le :none))
            :in-theory (disable dr-date-range-setup dr-encode-date-params dr-lo-of dr-hi-of)))))

(defthm dr-2-ge-only-k
  (let* ((bits (a7-attr-bits attr))
         (setup (dr-date-range-setup attr (dr-encode-date-params ge :none)))
         (lo (nth 0 setup))
         (hi (nth 1 setup)))
    (implies (and (dr-grid-date-p ge)
                  (not (equal setup :invalid)))
             (and (<= (integer-length (- hi lo)) bits)
                  (iff (equal (integer-length (- hi lo)) bits)
                       (< (dr-pack-date-of ge) (expt 2 (- bits 1)))))))
  :rule-classes nil
  :hints (("Goal" :use (dr-setup-of-encode-ge
                        (:instance dr-ge-only-abstract
                                   (s (dr-date-range-setup attr (dr-encode-date-params ge :none)))
                                   (bits (a7-attr-bits attr))))
           :in-theory (theory 'minimal-theory))))

;; Table A.7.3.7.3-1 (bits = 17): (lo, hi, k, octets) for le = 20081018, ge = 20011019, and both.
(defthm dr-2-table
  (let ((attr (list (mm-ascii "birth_date") :scalars *dr-type-date* 1 17 0)))
    (and (equal (dr-date-range-setup attr (dr-encode-date-params :none '(2008 10 18)))
                '(0 40472))
         (equal (integer-length (- 40472 0)) 16)
         (equal (rp-proof-length 16) 2340)
         (equal (dr-date-range-setup attr (dr-encode-date-params '(2001 10 19) :none))
                '(37869 131071))
         (equal (integer-length (- 131071 37869)) 17)
         (equal (rp-proof-length 17) 2484)
         (equal (dr-date-range-setup attr (dr-encode-date-params '(2001 10 19) '(2008 10 18)))
                '(37869 40472))
         (equal (integer-length (- 40472 37869)) 12)
         (equal (rp-proof-length 12) 1764)))
  :rule-classes nil)
