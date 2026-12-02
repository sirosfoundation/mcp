; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Annex A.7.2.3 and A.7.2.4: P-256 point decoding and device-key coordinates.
; Affine points are (x y), with canonical coordinates in [0,p).

(in-package "ETSI-CD")

(include-book "../envelope/schema")
(include-book "ihs/basic-definitions" :dir :system)
(include-book "arithmetic-3/floor-mod/mod-expt-fast" :dir :system)
(local (include-book "ihs/logops-lemmas" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

;; NIST SP 800-186, section 3.2.1.3.
(defconst *ep-p256-p* #xffffffff00000001000000000000000000000000ffffffffffffffffffffffff)
(defconst *ep-p256-b* #x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b)
(defconst *ep-device-type-id* (mm-ascii "p256-point-xy.ecdsa-sha256"))

(defun ep-curve-rhs (x prime a b)
  (mod (+ (* x x x) (* a x) b) prime))

(defun ep-affine-point-p (point prime a b)
  (let ((x (car point))
        (y (cadr point)))
    (and (equal point (list x y))
         (natp x)
         (natp y)
         (< x prime)
         (< y prime)
         (equal (mod (* y y) prime) (ep-curve-rhs x prime a b)))))

;; A.7.2.3 decompress. Both specified base fields have prime = 3 mod 4.
;; The all-zero octet string is reserved for the identity.
(defun ep-curve-decompress (octets prime a b allow-identity)
  (cond ((or (not (mm-octetsp octets)) (not (equal (len octets) 33))) :invalid)
        ((equal octets (mm-i2osp 0 33)) (if allow-identity :identity :invalid))
        ((not (or (equal (car octets) 2) (equal (car octets) 3))) :invalid)
        (t (let* ((x (mm-os2ip (cdr octets)))
                  (v (ep-curve-rhs x prime a b))
                  (root (acl2::mod-expt-fast v (floor (+ prime 1) 4) prime))
                  (parity (- (car octets) 2))
                  (y (if (equal (mod root 2) parity) root (- prime root)))
                  (point (list x y)))
             (if (and (< x prime)
                      (equal (mod (* root root) prime) v)
                      (equal (mod y 2) parity)
                      (ep-affine-point-p point prime a b))
                 point
               :invalid)))))

(defthm ep-curve-decompress-point
  (let ((point (ep-curve-decompress octets prime a b allow-identity)))
    (implies (not (eq point :invalid))
             (if (eq point :identity)
                 allow-identity
               (ep-affine-point-p point prime a b))))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable ep-affine-point-p ep-curve-rhs
                                     mm-octetsp mm-os2ip mod floor
                                     acl2::mod-expt-fast-is-mod-expt))))

(defun ep-p256-point-p (q)
  (ep-affine-point-p q *ep-p256-p* -3 *ep-p256-b*))

(defun ep-p256-decompress (octets)
  (ep-curve-decompress octets *ep-p256-p* -3 *ep-p256-b* nil))

(defthm ep-p256-decompress-point
  (implies (not (eq (ep-p256-decompress octets) :invalid))
           (ep-p256-point-p (ep-p256-decompress octets)))
  :hints (("Goal" :use (:instance ep-curve-decompress-point
                         (prime *ep-p256-p*) (a -3) (b *ep-p256-b*) (allow-identity nil))
           :in-theory (disable ep-affine-point-p ep-curve-decompress))))

(in-theory (disable ep-curve-decompress))

(defun ep-limb-bits-p (bits)
  (or (equal bits 64) (equal bits 96) (equal bits 128)))

(defun ep-limbs-per-coordinate (bits)
  (ceiling 256 bits))

(defun ep-coordinate-limbs (x bits k)
  (if (zp k)
      nil
    (cons (acl2::loghead bits x)
          (ep-coordinate-limbs (acl2::logtail bits x) bits (1- k)))))

(defun ep-device-key-limbs (q bits)
  (let ((k (ep-limbs-per-coordinate bits)))
    (append (ep-coordinate-limbs (car q) bits k)
            (ep-coordinate-limbs (cadr q) bits k))))

(defun ep-limbs-p (limbs bits)
  (if (atom limbs)
      (null limbs)
    (and (unsigned-byte-p bits (car limbs))
         (ep-limbs-p (cdr limbs) bits))))

;; Horner form of the little-endian sum, after the limb bounds have been checked.
(defun ep-fold-coordinate (limbs bits)
  (if (endp limbs)
      0
    (acl2::logapp bits (car limbs) (ep-fold-coordinate (cdr limbs) bits))))

(defun ep-point-from-limbs (limbs bits)
  (let ((k (ep-limbs-per-coordinate bits)))
    (if (or (not (equal (len limbs) (* 2 k)))
            (not (ep-limbs-p limbs bits)))
        :invalid
      (let ((q (list (ep-fold-coordinate (take k limbs) bits)
                     (ep-fold-coordinate (nthcdr k limbs) bits))))
        (if (ep-p256-point-p q) q :invalid)))))

(local
 (defthm ep-coordinate-limbs-length
   (equal (len (ep-coordinate-limbs x bits k)) (nfix k))))

(local
 (defthm ep-coordinate-limbs-bounded
   (implies (and (natp bits) (integerp x))
            (ep-limbs-p (ep-coordinate-limbs x bits k) bits))
   :hints (("Goal" :in-theory (disable unsigned-byte-p acl2::loghead acl2::logtail)))))

(local
 (defthm ep-limbs-p-append
   (implies (and (ep-limbs-p xs bits) (ep-limbs-p ys bits))
            (ep-limbs-p (append xs ys) bits))))

(local
 (defthm ep-limbs-p-implies-true-listp
   (implies (ep-limbs-p xs bits) (true-listp xs))
   :rule-classes :forward-chaining))

(defthm ep-device-key-limbs-shape
  (implies (and (ep-p256-point-p q) (ep-limb-bits-p bits))
           (and (ep-limbs-p (ep-device-key-limbs q bits) bits)
                (true-listp (ep-device-key-limbs q bits))
                (equal (len (ep-device-key-limbs q bits))
                       (* 2 (ep-limbs-per-coordinate bits)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable ep-curve-rhs ep-coordinate-limbs ep-limbs-p))))

(local
 (defun ep-limb-at-induction (x bits k j)
   (if (or (zp k) (zp j))
       x
     (ep-limb-at-induction (acl2::logtail bits x) bits (1- k) (1- j)))))

(local (encapsulate ()
 (local (include-book "arithmetic/equalities" :dir :system))
 (defthm ep-cancel-sum
   (implies (and (acl2-numberp a) (acl2-numberp b))
            (equal (+ a (* -1 a) b) b))
   :hints (("Goal" :use ((:instance associativity-of-+ (x a) (y (* -1 a)) (z b))
                        (:instance acl2::functional-commutativity-of-minus-*-left
                                   (x 1) (y a))))))))

(local
 (defthm ep-nth-coordinate-limbs
   (implies (and (integerp x) (natp bits) (natp j) (natp k) (< j k))
            (equal (nth j (ep-coordinate-limbs x bits k))
                   (acl2::loghead bits (acl2::logtail (* bits j) x))))
   :hints (("Goal" :induct (ep-limb-at-induction x bits k j)
            :nonlinearp t
            :in-theory (disable acl2::loghead acl2::logtail))
           ("Subgoal *1/1" :expand ((ep-coordinate-limbs x bits k))))))

(local (include-book "kestrel/arithmetic-light/expt" :dir :system))

(defthm ep-device-key-limbs-order
  (let ((k (ep-limbs-per-coordinate bits)))
    (implies (and (ep-p256-point-p q) (ep-limb-bits-p bits) (natp j) (< j (* 2 k)))
             (equal (nth j (ep-device-key-limbs q bits))
                    (if (< j k)
                        (mod (floor (car q) (expt 2 (* bits j))) (expt 2 bits))
                      (mod (floor (cadr q) (expt 2 (* bits (- j k)))) (expt 2 bits))))))
  :rule-classes nil
  :hints (("Goal" :in-theory (e/d (acl2::logtail acl2::loghead)
                                  (ep-curve-rhs ep-coordinate-limbs floor mod expt)))))

(local
 (defthm ep-fold-coordinate-of-limbs
   (implies (and (integerp x) (natp bits))
            (equal (ep-fold-coordinate (ep-coordinate-limbs x bits k) bits)
                   (acl2::loghead (* bits (nfix k)) x)))
   :hints (("Goal" :induct (ep-coordinate-limbs x bits k)
            :nonlinearp t
            :in-theory (disable acl2::loghead acl2::logtail acl2::logapp)))))

(local
 (defthm ep-coordinate-limbs-cover-256
   (implies (and (natp x) (< x *ep-p256-p*))
            (and (equal (acl2::loghead 256 x) x)
                 (equal (acl2::loghead 288 x) x)))
   :hints (("Goal" :use ((:instance acl2::loghead-identity (size 256) (i x))
                        (:instance acl2::loghead-identity (size 288) (i x)))
            :in-theory (e/d (unsigned-byte-p) (acl2::loghead))))))

(local (encapsulate ()
 (local (include-book "kestrel/lists-light/append" :dir :system))
 (defthm ep-nthcdr-at-append-boundary
   (implies (equal n (len xs))
            (equal (nthcdr n (append xs ys)) ys))
   :hints (("Goal" :use (:instance acl2::nthcdr-of-len-and-append (x xs) (y ys)))))))

(defthm ep-point-from-device-key-limbs
  (implies (and (ep-p256-point-p q) (ep-limb-bits-p bits))
           (equal (ep-point-from-limbs (ep-device-key-limbs q bits) bits) q))
  :hints (("Goal" :use ep-device-key-limbs-shape
           :in-theory (disable ep-curve-rhs ep-coordinate-limbs ep-limbs-p mod
                               nthcdr acl2::open-small-nthcdr
                               ep-fold-coordinate acl2::loghead acl2::logtail acl2::logapp))))

(defthm ep-point-from-limbs-canonical
  (implies (not (eq (ep-point-from-limbs limbs bits) :invalid))
           (ep-p256-point-p (ep-point-from-limbs limbs bits)))
  :hints (("Goal" :in-theory (disable ep-p256-point-p ep-fold-coordinate ep-limbs-p))))

(defthm ep-p256-point-coordinate-bounds
  (implies (ep-p256-point-p q)
           (and (natp (car q)) (< (car q) *ep-p256-p*)
                (natp (cadr q)) (< (cadr q) *ep-p256-p*)))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable ep-curve-rhs mod))))

(defthm ep-limb-at-is-bounded
  (implies (and (ep-limbs-p limbs bits) (natp j) (< j (len limbs)))
           (unsigned-byte-p bits (nth j limbs)))
  :rule-classes nil
  :hints (("Goal" :induct (nth j limbs) :in-theory (disable unsigned-byte-p))))

;; The radix multiplier is 2^bits; bounded digits in the low part are preserved.
(defthm ep-fold-coordinate-step
  (implies (and (natp bits) (ep-limbs-p limbs bits) (consp limbs))
           (equal (ep-fold-coordinate limbs bits)
                  (+ (car limbs) (* (expt 2 bits) (ep-fold-coordinate (cdr limbs) bits)))))
  :rule-classes nil
  :hints (("Goal" :use (:instance acl2::loghead-identity (size bits) (i (car limbs)))
           :in-theory (e/d (acl2::logapp) (unsigned-byte-p acl2::loghead)))))

;; The standard generator exercises the compressed-key path and all limb widths.
(local
 (assert-event
  (let* ((x #x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296)
         (y #x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5)
         (q (list x y))
         (key (cons 3 (mm-i2osp x 32))))
    (and (equal (ep-p256-decompress key) q)
         (equal (ep-point-from-limbs (ep-device-key-limbs q 64) 64) q)
         (equal (ep-point-from-limbs (ep-device-key-limbs q 96) 96) q)
         (equal (ep-point-from-limbs (ep-device-key-limbs q 128) 128) q)))))

;; Downstream books use the interface theorems instead of expanding key arithmetic.
(in-theory (disable ep-curve-rhs ep-p256-decompress ep-p256-point-p
                    ep-coordinate-limbs ep-device-key-limbs ep-point-from-limbs
                    ep-fold-coordinate ep-limbs-p))
