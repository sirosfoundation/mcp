; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "socket-p256-scale-normalized")
(include-book "point-framing")
(local (include-book "kestrel/arithmetic-light/mod" :dir :system))

;; Tom's group scalars use the P-256 base prime. Its coordinates use the
;; distinct Tom base prime, and the short Weierstrass coefficient is -3.
(defthm ep-tom-source-parameters
  (and (equal *ep-tom-p* #xffffffff0000000100000000000000017e72b42b30e7317793135661b1c4b117)
       (equal *ep-p256-p* #xffffffff00000001000000000000000000000000ffffffffffffffffffffffff)
       (not (equal *ep-tom-p* *ep-p256-p*))
       (equal *ep-tom-a* (mod -3 *ep-tom-p*))
       (equal *ep-tom-b* 81531206846337786915455327229510804132577517753388365729879493166393691077718))
  :rule-classes nil)

(local
 (defthm ep-tom-source-power
   (implies (and (integerp x) (natp k))
            (equal (acl2::mod-expt-fast-1 x k *ep-tom-p* 1)
                   (mod (expt x k) *ep-tom-p*)))
   :rule-classes nil
   :hints (("Goal" :use (:instance acl2::mod-expt-fast-is-mod-expt
                                  (acl2::a x) (acl2::i k) (acl2::n *ep-tom-p*))
                   :in-theory (e/d (acl2::mod-expt)
                                   (mod acl2::mod-expt-fast-1))))))

(defun ep-tom-source-field-div (x y)
  (mod (* x (acl2::mod-expt-fast-1 y (- *ep-tom-p* 2) *ep-tom-p* 1))
       *ep-tom-p*))

(defthm ep-tom-source-field-div-word
  (implies (integerp y)
           (equal (ep-tom-source-field-div x y)
                  (mod (* x (mod (expt y (- *ep-tom-p* 2)) *ep-tom-p*)) *ep-tom-p*)))
  :rule-classes nil
  :hints (("Goal" :use (:instance ep-tom-source-power (x y) (k (- *ep-tom-p* 2)))
                  :in-theory (e/d (ep-tom-source-field-div)
                                  (mod acl2::mod-expt-fast-1)))))

(local
 (defthm ep-tom-source-field-div-is-kestrel
   (implies (and (pfield::fep x *ep-tom-p*) (pfield::fep y *ep-tom-p*))
            (equal (pfield::div x y *ep-tom-p*) (ep-tom-source-field-div x y)))
   :hints (("Goal" :use ((:instance ep-p256-field-div-word (p *ep-tom-p*))
                         ep-tom-source-field-div-word)
                   :in-theory (e/d (pfield::fep)
                                   (ep-tom-source-field-div pfield::div mod))))))

;; Kestrel's affine pair representation has :INFINITY as its identity.
;; Its field operations below are the canonical residue operations established
;; in the preceding P-256 book, applied at the Tom coordinate prime instead.
(defun ep-tom-source-affine-add (left right)
  (let ((p *ep-tom-p*))
    (cond ((eq left :infinity) right)
          ((eq right :infinity) left)
          (t (acl2::b* ((x1 (car left))
                       (y1 (cdr left))
                       (x2 (car right))
                       (y2 (cdr right)))
               (if (= x1 x2)
                   (if (= (pfield::add y1 y2 p) 0)
                       :infinity
                     (let* ((slope (ep-tom-source-field-div
                                    (pfield::add (pfield::mul 3 (pfield::mul x1 x1 p) p) (- p 3) p)
                                    (pfield::mul 2 y1 p)))
                            (x3 (pfield::sub (pfield::mul slope slope p) (pfield::mul 2 x1 p) p)))
                       (cons x3 (pfield::sub (pfield::mul slope (pfield::sub x1 x3 p) p) y1 p))))
                 (let* ((slope (ep-tom-source-field-div (pfield::sub y2 y1 p) (pfield::sub x2 x1 p)))
                        (x3 (pfield::sub (pfield::sub (pfield::mul slope slope p) x1 p) x2 p)))
                   (cons x3 (pfield::sub (pfield::mul slope (pfield::sub x1 x3 p) p) y1 p)))))))))

(defthm ep-tom-source-affine-add-is-kestrel
  (equal (ecurve::curve-group-+ left right *ep-tom-p* *ep-tom-a* *ep-tom-b*)
         (ep-tom-source-affine-add left right))
  :hints (("Goal" :in-theory (e/d (ecurve::curve-group-+ ep-tom-source-affine-add)
                                    (ep-tom-source-field-div pfield::sub mod floor)))))

(defun ep-tom-source-affine-negate (point)
  (if (eq point :infinity)
      :infinity
    (cons (car point) (mod (- (ifix (cdr point))) *ep-tom-p*))))

(defthm ep-tom-source-affine-negate-is-kestrel
  (equal (ecurve::curve-negate point *ep-tom-p*)
         (ep-tom-source-affine-negate point))
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
    '(ecurve::curve-negate ep-tom-source-affine-negate pfield::neg acl2::pos-fix (:executable-counterpart posp))))))

(defun ep-tom-source-natural-scale (scalar point)
  (declare (xargs :measure (nfix scalar)))
  (cond ((zp scalar) :infinity)
        ((= scalar 1) point)
        ((evenp scalar)
         (let ((half (ep-tom-source-natural-scale (/ scalar 2) point)))
           (ep-tom-source-affine-add half half)))
        (t (ep-tom-source-affine-add
            point (ep-tom-source-natural-scale (- scalar 1) point)))))

(defthm ep-tom-source-natural-scale-is-kestrel
  (equal (ecurve::curve-scalar-* scalar point *ep-tom-p* *ep-tom-a* *ep-tom-b*)
         (ep-tom-source-natural-scale scalar point))
  :hints (("Goal" :induct (ecurve::curve-scalar-* scalar point *ep-tom-p* *ep-tom-a* *ep-tom-b*)
                  :in-theory (union-theories (theory 'minimal-theory)
                    '(ecurve::curve-scalar-* ep-tom-source-natural-scale ep-tom-source-affine-add-is-kestrel)))))

(defthm ep-tom-source-normalized-add
  (equal (ep-tom-add left right)
         (ep-from-ecurve (ep-tom-source-affine-add (ep-to-ecurve left) (ep-to-ecurve right))))
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
    '(ep-tom-add ep-tom-source-affine-add-is-kestrel)))))

(defthm ep-tom-source-normalized-sub
  (equal (ep-tom-sub left right)
         (ep-from-ecurve
          (ep-tom-source-affine-add (ep-to-ecurve left)
                                   (ep-tom-source-affine-negate (ep-to-ecurve right)))))
  :hints (("Goal" :in-theory (e/d (ep-tom-sub ep-tom-source-affine-negate
                                     ep-from-ecurve ep-to-ecurve)
                                    (ep-tom-add ep-tom-source-affine-add
                                     mod floor)))))

(defthm ep-tom-source-normalized-scale
  (equal (ep-tom-scale point scalar)
         (ep-from-ecurve (ep-tom-source-natural-scale (mod scalar *ep-p256-p*)
                                                    (ep-to-ecurve point))))
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
    '(ep-tom-scale ep-tom-source-natural-scale-is-kestrel)))))

(local
 (defthm ep-tom-source-rhs-shift
   (implies (and (integerp x) (integerp b) (integerp p))
            (equal (mod (+ (* x x x) (* (- p 3) x) b) p)
                   (mod (+ (* x x x) (* -3 x) b) p)))
   :rule-classes nil
   :hints (("Goal" :use (:instance acl2::mod-of-+-of-*-same-arg2-arg1
                                 (acl2::x1 (+ (* x x x) (* -3 x) b))
                                 (acl2::x2 x) (acl2::y p))
                   :in-theory (union-theories (theory 'minimal-theory)
                     '(distributivity associativity-of-+ commutativity-of-+
                       acl2::commutativity-2-of-+ commutativity-of-*))))))

(defthm ep-tom-source-rhs-word
  (implies (integerp x)
           (equal (ep-curve-rhs x *ep-tom-p* *ep-tom-a* *ep-tom-b*)
                  (mod (+ (* x x x) (* -3 x) *ep-tom-b*) *ep-tom-p*)))
  :rule-classes nil
  :hints (("Goal" :use (:instance ep-tom-source-rhs-shift (p *ep-tom-p*) (b *ep-tom-b*))
                  :in-theory (e/d (ep-curve-rhs) (mod floor)))))

;; The wire uses SEC1 parity and a 32-byte big-endian x for finite points.
;; The Annex reserves a 33-byte all-zero word for its identity.
(defun ep-tom-source-sec1 (point)
  (if (eq point :identity)
      (mm-i2osp 0 33)
    (ep-frame-finite-point point)))

(defconst *ep-tom-source-sec1-exponent* (floor (+ *ep-tom-p* 1) 4))

(defun ep-tom-source-sec1-read (octets)
  (let ((p *ep-tom-p*))
    (cond ((or (not (mm-octetsp octets)) (not (equal (len octets) 33))) :invalid)
          ((equal octets (mm-i2osp 0 33)) :identity)
          ((not (or (equal (car octets) 2) (equal (car octets) 3))) :invalid)
          (t (let* ((x (mm-os2ip (cdr octets)))
                    (rhs (ep-curve-rhs x p (- p 3) *ep-tom-b*))
                    (root (acl2::mod-expt-fast-1 rhs *ep-tom-source-sec1-exponent* p 1))
                    (parity (- (car octets) 2))
                    (y (if (equal (mod root 2) parity) root (- p root)))
                    (point (list x y)))
               (if (and (< x p)
                        (equal (mod (* root root) p) rhs)
                        (equal (mod y 2) parity)
                        (ep-affine-point-p point p (- p 3) *ep-tom-b*))
                   point
                 :invalid))))))

(local
 (defthm ep-tom-source-decode-root
   (implies (integerp x)
            (equal (acl2::mod-expt-fast x *ep-tom-source-sec1-exponent* *ep-tom-p*)
                   (acl2::mod-expt-fast-1 x *ep-tom-source-sec1-exponent* *ep-tom-p* 1)))
   :hints (("Goal" :use (:instance ep-tom-source-power (k *ep-tom-source-sec1-exponent*))
                   :in-theory (e/d (acl2::mod-expt-fast)
                                   (mod acl2::mod-expt-fast-1))))))

(local
 (defthm ep-tom-source-rhs-integer
   (integerp (ep-curve-rhs (mm-os2ip octets) *ep-tom-p* *ep-tom-a* *ep-tom-b*))
   :rule-classes :type-prescription
   :hints (("Goal" :in-theory (e/d (ep-curve-rhs) (mm-os2ip mod floor))))))

(defthm ep-tom-source-sec1-read-is-decompress
  (equal (ep-tom-decompress octets) (ep-tom-source-sec1-read octets))
  :hints (("Goal" :in-theory (e/d (ep-tom-decompress ep-curve-decompress ep-tom-source-sec1-read)
                                 (ep-curve-rhs ep-affine-point-p mm-os2ip mm-i2osp mod
                                  acl2::mod-expt-fast acl2::mod-expt-fast-1 acl2::mod-expt-fast-is-mod-expt)))))

(defthm ep-tom-source-decode-reframe
  (let ((point (ep-tom-decompress octets)))
    (implies (not (eq point :invalid))
             (and (equal (ep-tom-source-sec1 point) octets)
                  (or (eq point :identity)
                      (ep-affine-point-p point *ep-tom-p* *ep-tom-a* *ep-tom-b*)))))
  :rule-classes nil
  :hints (("Goal" :use ep-tom-decompress-reframe
                  :in-theory (enable ep-tom-source-sec1))))

(defthm ep-tom-source-generator-coordinates
  (and (equal *ep-tom-gt*
              (list 3 40902200210088653215032584946694356296222563095503428277299570638400093548589))
       (equal *ep-tom-ht*
              (list 5 28281484859698624956664858566852274012236038028101624500031073655422126514829))
       (ep-affine-point-p *ep-tom-gt* *ep-tom-p* *ep-tom-a* *ep-tom-b*)
       (ep-affine-point-p *ep-tom-ht* *ep-tom-p* *ep-tom-a* *ep-tom-b*))
  :rule-classes nil)

(defthm ep-tom-source-generator-sec1
  (and (equal (ep-tom-source-sec1 *ep-tom-gt*) (cons 3 (mm-i2osp 3 32)))
       (equal (ep-tom-source-sec1 *ep-tom-ht*) (cons 3 (mm-i2osp 5 32)))
       (equal (ep-tom-decompress (cons 3 (mm-i2osp 3 32))) *ep-tom-gt*)
       (equal (ep-tom-decompress (cons 3 (mm-i2osp 5 32))) *ep-tom-ht*)
       (equal (ep-tom-decompress (mm-i2osp 0 33)) :identity))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable ep-tom-decompress
                                     (:executable-counterpart ep-tom-decompress)))))
