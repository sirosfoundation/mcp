; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; EV-2', part 1: the parsers of the encodings of Annex A clause A.7.1.2
; and EV-2' (a), Tr is injective; with the rules for the model's concatenation (a7-cat) and
; fixed-width encodings (u8, u16, u32, var8, var16, var32) that the other EV-2' books use.
;
; EV-2' (a): "Tr is injective: for DSTs of 1 to 255 octets and fields of
; octet strings (labels below 256, values below 2^32 octets), equal transcripts have equal DSTs
; and equal field lists."                                               ev-2-tr-injective.
; Also, for any arguments: wherever Tr does not fail, ev-parse-tr inverts it up to normal form
; (ev-parse-tr-of-tr), so equal transcripts have equal DSTs and fields up to normal form
; (ev-tr-normal-injective): an octet string as its true-list-fix, a field as the list of exactly
; its label and value.
;
; Method: a parser for each encoding (the ev-parse-* functions here and in injective.lisp; not
; procedures of the text), proved to be a left inverse of the encoding wherever the encoding does
; not fail. The reads of the parsers are ev-rd and ev-sk (take and nthcdr, kept closed).

(in-package "ETSI-CD")

(include-book "encoding")
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/len" :dir :system))
(local (include-book "kestrel/bv/bvchop" :dir :system))
(local (include-book "kestrel/bv-lists/unsigned-byte-listp" :dir :system))

;; =============================================================================================
;; Generic facts
;; =============================================================================================

(local
 (defthm ev-take-of-append-len
   (implies (equal n (len a))
            (equal (take n (append a b)) (true-list-fix a)))))

(local
 (defthm ev-nthcdr-of-append-len
   (implies (equal n (len a))
            (equal (nthcdr n (append a b)) b))))

(defthm ev-os2ip-of-i2osp
  (implies (and (natp n) (natp x) (< x (expt 2 (* 8 n))))
           (equal (mm-os2ip (mm-i2osp x n)) x))
  :hints (("Goal" :in-theory (enable unsigned-byte-p mm-os2ip mm-i2osp))))

(defthm ev-true-listp-of-i2osp
  (true-listp (mm-i2osp x n))
  :hints (("Goal" :use mm-octetsp-of-i2osp
           :in-theory (e/d (mm-octetsp) (mm-octetsp-of-i2osp)))))

(defthm ev-consp-of-i2osp
  (implies (posp n)
           (consp (mm-i2osp x n)))
  :hints (("Goal" :use mm-len-of-i2osp
           :in-theory (disable mm-len-of-i2osp mm-i2osp))))

(defthm ev-append-not-keyword
  (implies (consp a)
           (and (not (equal (append a b) :abort))
                (not (equal (append a b) :invalid)))))

(defun ev-ind-2 (a b)
  (if (or (endp a) (endp b))
      (list a b)
    (ev-ind-2 (cdr a) (cdr b))))

(defthm ev-true-list-fix-when-true-listp
  (implies (true-listp x) (equal (true-list-fix x) x)))

;; The concatenation of the model (encoding.lisp) when it does not fail.
(defthm ev-cat-list-when-not-fail
  (implies (not (mm-failp (a7-cat-list xs)))
           (equal (a7-cat-list xs) (a7-append-all xs))))

(defthm ev-fail-in-nil-when-cat-not-fail
  (implies (not (mm-failp (a7-cat-list xs)))
           (not (a7-fail-in xs))))

(defthm ev-true-listp-of-append-all
  (true-listp (a7-append-all xs)))

(local (in-theory (disable a7-cat-list)))

;; The reads of the parsers below: take and nthcdr, kept closed so that the parse lemmas apply
;; to the encodings as they stand.
(defund ev-rd (n x) (take n x))
(defund ev-sk (n x) (nthcdr n x))

(defthm ev-rd-of-append
  (implies (equal n (len a))
           (equal (ev-rd n (append a b)) (true-list-fix a)))
  :hints (("Goal" :in-theory (enable ev-rd))))

(defthm ev-sk-of-append
  (implies (equal n (len a))
           (equal (ev-sk n (append a b)) b))
  :hints (("Goal" :in-theory (enable ev-sk))))

(defthm ev-rd-1-of-cons
  (equal (ev-rd 1 (cons a b)) (list a))
  :hints (("Goal" :in-theory (enable ev-rd))))

(defthm ev-sk-1-of-cons
  (equal (ev-sk 1 (cons a b)) b)
  :hints (("Goal" :in-theory (enable ev-sk))))

;; =============================================================================================
;; (a) Tr (A.7.1.2)
;; =============================================================================================

;; The normal form of a list of Tr fields (label value): each field the list of the
;; true-list-fixes of its label and value.
(defun ev-normal-fields (fields)
  (if (endp fields)
      nil
    (cons (list (true-list-fix (car (car fields))) (true-list-fix (cadr (car fields))))
          (ev-normal-fields (cdr fields)))))

;; The parser of the field part of a transcript: u8(Length(label)) || label ||
;; u32(Length(value)) || value, repeated to the end; :INVALID if X is not such a sequence.
(defun ev-parse-tr-fields (x)
  (declare (xargs :measure (len x)))
  (if (atom x)
      nil
    (let ((ll (mm-os2ip (take 1 x)))
          (r1 (nthcdr 1 x)))
      (if (< (len r1) (+ ll 4))
          :invalid
        (let* ((label (take ll r1))
               (r2 (nthcdr ll r1))
               (vl (mm-os2ip (take 4 r2)))
               (r3 (nthcdr 4 r2)))
          (if (< (len r3) vl)
              :invalid
            (let ((more (ev-parse-tr-fields (nthcdr vl r3))))
              (if (eq more :invalid)
                  :invalid
                (cons (list label (take vl r3)) more)))))))))

;; The parser of a transcript: (dst fields), or :INVALID.
(defun ev-parse-tr (x)
  (let ((n (mm-os2ip (take 1 x)))
        (r1 (nthcdr 1 x)))
    (if (or (atom x) (< (len r1) n))
        :invalid
      (let ((fields (ev-parse-tr-fields (nthcdr n r1))))
        (if (eq fields :invalid)
            :invalid
          (list (take n r1) fields))))))

(local
 (defthm ev-true-listp-of-tr-loop
   (implies (not (mm-failp (a7-tr-loop fields)))
            (true-listp (a7-tr-loop fields)))
   :hints (("Goal" :induct (a7-tr-loop fields)
            :in-theory (enable a7-cat-list)))))

(local
 (defthm ev-parse-tr-loop
   (implies (not (mm-failp (a7-tr-loop fields)))
            (equal (ev-parse-tr-fields (a7-tr-loop fields))
                   (ev-normal-fields fields)))
   :hints (("Goal" :induct (a7-tr-loop fields)
            :in-theory (enable a7-u8 a7-u32 a7-uint a7-cat-list)))))

;; The parser inverts Tr wherever Tr does not fail.
(defthm ev-parse-tr-of-tr
  (implies (not (mm-failp (a7-tr dst fields)))
           (equal (ev-parse-tr (a7-tr dst fields))
                  (list (true-list-fix dst) (ev-normal-fields fields))))
  :hints (("Goal" :in-theory (enable a7-u8 a7-uint a7-cat-list))))

(defthm ev-true-listp-of-tr
  (implies (not (mm-failp (a7-tr dst fields)))
           (true-listp (a7-tr dst fields)))
  :hints (("Goal" :in-theory (enable a7-u8 a7-uint a7-cat-list))))

;; Equal transcripts that do not fail have equal DSTs and fields up to normal form.
(defthm ev-tr-normal-injective
  (implies (and (not (mm-failp (a7-tr d1 f1)))
                (equal (a7-tr d1 f1) (a7-tr d2 f2)))
           (and (equal (true-list-fix d1) (true-list-fix d2))
                (equal (ev-normal-fields f1) (ev-normal-fields f2))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ev-parse-tr-of-tr (dst d1) (fields f1))
                        (:instance ev-parse-tr-of-tr (dst d2) (fields f2)))
           :in-theory (disable ev-parse-tr-of-tr ev-parse-tr a7-tr))))

;; ---------------------------------------------------------------------------------------------
;; (a) as stated

;; Statement helper: the arguments of Tr(dst, fields) within its limits (A.7.1.2): DST an octet
;; string of 1 to 255 octets; FIELDS a vector of pairs (label value), each a list of exactly
;; those two octet strings, labels below 256 and values below 2^32 octets.
(defun a7-tr-fields-ok (fields)
  (if (atom fields)
      (null fields)
    (let ((f (car fields)))
      (and (true-listp f)
           (equal (len f) 2)
           (mm-octetsp (car f))
           (<= (len (car f)) 255)
           (mm-octetsp (cadr f))
           (< (len (cadr f)) (expt 2 32))
           (a7-tr-fields-ok (cdr fields))))))

(defun a7-tr-args-ok (dst fields)
  (and (mm-octetsp dst)
       (<= 1 (len dst))
       (<= (len dst) 255)
       (a7-tr-fields-ok fields)))

(defthm ev-true-listp-when-octetsp
  (implies (mm-octetsp x) (true-listp x))
  :rule-classes :forward-chaining
  :hints (("Goal" :in-theory (enable mm-octetsp))))

(defthm ev-not-keyword-when-octetsp
  (implies (mm-octetsp x)
           (and (not (equal x :abort)) (not (equal x :invalid))))
  :hints (("Goal" :in-theory (enable mm-octetsp))))

(local (in-theory (disable mm-octetsp)))

(defthm ev-list-of-car-cadr
  (implies (and (true-listp f) (equal (len f) 2))
           (equal (list (car f) (cadr f)) f)))

(defthm ev-normal-fields-when-ok
  (implies (a7-tr-fields-ok fields)
           (equal (ev-normal-fields fields) fields)))

(local
 (defthm ev-tr-loop-not-fail-when-ok
   (implies (a7-tr-fields-ok fields)
            (not (mm-failp (a7-tr-loop fields))))
   :hints (("Goal" :in-theory (enable a7-cat-list a7-u8 a7-u32 a7-uint)))))

(local
 (defthm ev-fail-in-of-ok-values
   (implies (a7-tr-fields-ok fields)
            (not (a7-fail-in (a7-field-values fields))))))

(defthm ev-tr-not-fail-when-ok
  (implies (a7-tr-args-ok dst fields)
           (not (mm-failp (a7-tr dst fields))))
  :hints (("Goal" :use ev-tr-loop-not-fail-when-ok
           :in-theory (e/d (a7-cat-list a7-u8 a7-uint)
                           (ev-tr-loop-not-fail-when-ok a7-tr-loop)))))

;; EV-2' (a): Tr is injective on arguments within its limits.
(defthm ev-2-tr-injective
  (implies (and (a7-tr-args-ok d1 f1)
                (a7-tr-args-ok d2 f2)
                (equal (a7-tr d1 f1) (a7-tr d2 f2)))
           (and (equal d1 d2)
                (equal f1 f2)))
  :rule-classes nil
  :hints (("Goal" :use (ev-tr-normal-injective
                        (:instance ev-tr-not-fail-when-ok (dst d1) (fields f1)))
           :in-theory (disable a7-tr ev-tr-not-fail-when-ok))))

;; =============================================================================================

;; =============================================================================================
;; Rules for the concatenation of the model, used from here on: a concatenation (a7-cat) fails
;; exactly when one of its parts fails, and is the append of its parts otherwise; u8, u16, u32,
;; var8, var16 and var32 fail exactly when the value does not fit.
;; =============================================================================================

(defthm ev-failp-of-cat-list
  (iff (mm-failp (a7-cat-list xs)) (a7-fail-in xs))
  :hints (("Goal" :in-theory (enable a7-cat-list))))

(defthm ev-fail-in-of-cons
  (iff (a7-fail-in (cons a rest))
       (or (mm-failp a) (a7-fail-in rest))))

(defthm ev-fail-in-of-nil
  (equal (a7-fail-in nil) nil))

(defthm ev-cat-list-is-append-all
  (implies (not (a7-fail-in xs))
           (equal (a7-cat-list xs) (a7-append-all xs)))
  :hints (("Goal" :in-theory (enable a7-cat-list))))

(defthm ev-failp-when-true-listp
  (implies (true-listp x) (not (mm-failp x))))

(defthm ev-failp-when-consp
  (implies (consp x) (not (mm-failp x))))

(defthm ev-failp-of-uint
  (iff (mm-failp (a7-uint x n))
       (not (and (natp x) (< x (expt 2 (* 8 n)))))))

(defthm ev-uint-ok
  (implies (and (natp x) (< x (expt 2 (* 8 n))))
           (equal (a7-uint x n) (mm-i2osp x n))))

(defthm ev-failp-of-var8
  (iff (mm-failp (a7-var8 x)) (or (mm-failp x) (<= 256 (len x))))
  :hints (("Goal" :in-theory (enable a7-u8))))

(defthm ev-var8-ok
  (implies (and (not (mm-failp x)) (< (len x) 256))
           (equal (a7-var8 x) (append (mm-i2osp (len x) 1) (true-list-fix x))))
  :hints (("Goal" :in-theory (enable a7-u8))))

(defthm ev-failp-of-var16
  (iff (mm-failp (a7-var16 x)) (or (mm-failp x) (<= 65536 (len x))))
  :hints (("Goal" :in-theory (enable a7-u16))))

(defthm ev-var16-ok
  (implies (and (not (mm-failp x)) (< (len x) 65536))
           (equal (a7-var16 x) (append (mm-i2osp (len x) 2) (true-list-fix x))))
  :hints (("Goal" :in-theory (enable a7-u16))))

(defthm ev-fail-in-when-tr-not-fail
  (implies (not (mm-failp (a7-tr dst fields)))
           (not (a7-fail-in (a7-field-values fields))))
  :hints (("Goal" :in-theory (enable a7-fail-in mm-failp))))

(defthm ev-octetsp-of-append
  (implies (and (mm-octetsp a) (mm-octetsp b))
           (mm-octetsp (append a b)))
  :hints (("Goal" :in-theory (enable mm-octetsp))))

(defthm ev-octetsp-of-cons
  (implies (and (natp a) (< a 256) (mm-octetsp x))
           (mm-octetsp (cons a x)))
  :hints (("Goal" :in-theory (enable mm-octetsp unsigned-byte-p))))

(local
 (defthm ev-octetsp-of-tr-loop
   (implies (a7-tr-fields-ok fields)
            (mm-octetsp (a7-tr-loop fields)))
   :hints (("Goal" :in-theory (enable a7-u8 a7-u32 a7-cat-list a7-fail-in mm-failp)))))

(defthm ev-octetsp-of-tr-when-ok
  (implies (a7-tr-args-ok dst fields)
           (mm-octetsp (a7-tr dst fields)))
  :hints (("Goal" :use (ev-octetsp-of-tr-loop ev-tr-loop-not-fail-when-ok)
           :in-theory (e/d (a7-tr a7-u8 a7-cat-list a7-fail-in mm-failp)
                           (ev-octetsp-of-tr-loop ev-tr-loop-not-fail-when-ok a7-tr-loop)))))

(local (in-theory (disable a7-fail-in a7-var8 a7-var16 a7-var32 a7-uint)))
