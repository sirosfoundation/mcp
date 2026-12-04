; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "socket-read-only-equations")
(local (include-book "kestrel/arithmetic-light/mod" :dir :system))

;; These field formulas are the canonical residue operations used in the
;; Lean source model, before their interpretation in ZMod.
(defthm ep-p256-field-add-word
  (implies (and (integerp x) (integerp y) (posp p))
           (equal (pfield::add x y p) (mod (+ x y) p)))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable pfield::add))))

(defthm ep-p256-field-sub-word
  (implies (and (integerp x) (integerp y) (posp p))
           (equal (pfield::sub x y p) (mod (- x y) p)))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable pfield::sub pfield::add pfield::neg))))

(defthm ep-p256-field-mul-word
  (implies (and (integerp x) (integerp y) (posp p))
           (equal (pfield::mul x y p) (mod (* x y) p)))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable pfield::mul))))

(defthm ep-p256-field-inverse-word
  (implies (and (pfield::fep y p) (integerp p) (< 2 p))
           (equal (pfield::inv y p) (mod (expt y (- p 2)) p)))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable pfield::inv pfield::pow-rewrite pfield::minus1))))

(defthm ep-p256-field-div-word
  (implies (and (pfield::fep x p) (pfield::fep y p) (integerp p) (< 2 p))
           (equal (pfield::div x y p) (mod (* x (mod (expt y (- p 2)) p)) p)))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ep-p256-field-inverse-word)
                        (:instance ep-p256-field-mul-word (y (pfield::inv y p))))
                   :in-theory (enable pfield::div))))

;; The Kestrel operand format is the pair (x . y), with :infinity as the
;; identity. This is the same case split used in the Lean source model.
(defun ep-p256-source-affine-add (left right)
  (let ((p *ep-p256-p*))
    (cond ((eq left :infinity) right)
          ((eq right :infinity) left)
          (t (acl2::b* ((x1 (car left))
                       (y1 (cdr left))
                       (x2 (car right))
                       (y2 (cdr right)))
               (if (= x1 x2)
                   (if (= (pfield::add y1 y2 p) 0)
                       :infinity
                     (let* ((lambda-value (pfield::div
                                          (pfield::add (pfield::mul 3 (pfield::mul x1 x1 p) p) (- p 3) p)
                                          (pfield::mul 2 y1 p) p))
                            (x3 (pfield::sub (pfield::mul lambda-value lambda-value p) (pfield::mul 2 x1 p) p)))
                       (cons x3 (pfield::sub (pfield::mul lambda-value (pfield::sub x1 x3 p) p) y1 p))))
                 (let* ((lambda-value (pfield::div (pfield::sub y2 y1 p) (pfield::sub x2 x1 p) p))
                        (x3 (pfield::sub (pfield::sub (pfield::mul lambda-value lambda-value p) x1 p) x2 p)))
                   (cons x3 (pfield::sub (pfield::mul lambda-value (pfield::sub x1 x3 p) p) y1 p)))))))))

(defthm ep-p256-source-affine-add-is-kestrel
  (equal (ecurve::curve-group-+ left right *ep-p256-p* (- *ep-p256-p* 3) *ep-p256-b*)
         (ep-p256-source-affine-add left right))
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
     '(ecurve::curve-group-+ ep-p256-source-affine-add)))))

(defun ep-p256-source-natural-scale (s point)
  (declare (xargs :measure (nfix s)))
  (if (zp s)
      :infinity
    (if (= s 1)
        point
      (if (evenp s)
          (let ((half (ep-p256-source-natural-scale (/ s 2) point)))
            (ep-p256-source-affine-add half half))
        (ep-p256-source-affine-add point (ep-p256-source-natural-scale (- s 1) point))))))

(defthm ep-p256-source-natural-scale-is-kestrel
  (equal (ecurve::curve-scalar-* s point *ep-p256-p* (- *ep-p256-p* 3) *ep-p256-b*)
         (ep-p256-source-natural-scale s point))
  :hints (("Goal" :induct (ecurve::curve-scalar-* s point *ep-p256-p* (- *ep-p256-p* 3) *ep-p256-b*)
                   :in-theory (union-theories (theory 'minimal-theory)
                     '(ecurve::curve-scalar-* ep-p256-source-natural-scale ep-p256-source-affine-add-is-kestrel)))))

(defthm ep-p256-source-normalized-scale
  (equal (ep-p256-scale point scalar)
         (ep-from-ecurve (ep-p256-source-natural-scale (mod scalar *ep-p256-n*) (ep-to-ecurve point))))
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
     '(ep-p256-scale ep-p256-source-natural-scale-is-kestrel)))))

;; Successful preparation fixes H at the original representative and the
;; actual parsed nonce x-residue. No equation acceptance is used here.
(defthm ep-p256-source-prepared-link-scale
  (let* ((prepared (ep-read-only-device-inputs sha shake msg pr decoded bits))
         (key (ep-logical-device-address msg pr))
         (obs (ep-read-only-device-observation sha shake key))
         (h-msg (nth 1 obs))
         (sig-r (mod (car (ep-pr-k pr)) *ep-p256-n*)))
    (implies (not (mm-failp prepared))
             (and (equal (nth 3 prepared) h-msg)
                  (equal (nth 4 prepared) sig-r)
                  (not (equal h-msg 0))
                  (not (equal sig-r 0))
                  (equal (nth 5 prepared)
                         (ep-from-ecurve (ep-p256-source-natural-scale
                          (mod (* h-msg (pfield::inv sig-r *ep-p256-n*)) *ep-p256-n*)
                          (ep-to-ecurve *ep-p256-generator*)))))))
  :rule-classes nil
  :hints (("Goal" :in-theory (e/d (ep-read-only-device-inputs ep-p256-source-normalized-scale)
       (ep-read-only-device-observation ep-logical-device-address ep-read-only-ecdsa-pop-challenges
        ep-from-ecurve ep-to-ecurve ep-p256-source-natural-scale pfield::inv)))))

;; The actual source round's point is computed with the unmodified alpha.
;; The source equations then consume this exact result.
(defthm ep-p256-source-sm-scale-check
  (let* ((scaled (ep-from-ecurve
                  (ep-p256-source-natural-scale (mod alpha *ep-p256-n*) (ep-to-ecurve k-point))))
         (c-u (take 2 first))
         (c-v (take 2 (nthcdr 2 first))))
    (implies (equal (ep-sm-round-verify k-point c-w first alpha rr pa-z bit e) :valid)
             (and (not (equal alpha 0))
                  (< alpha *ep-p256-n*)
                  (not (eq scaled :identity))
                  (equal (ep-commit-point scaled rr) (if (equal bit 0) c-u c-v)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
     '(ep-sm-round-verify ep-p256-source-normalized-scale)))))

(defthm ep-p256-source-signing-representative
  (let* ((key (ep-logical-device-address msg pr))
         (obs (ep-read-only-device-observation sha shake key)))
    (implies (not (mm-failp obs))
             (equal (nth 1 obs) (mod (mm-os2ip (ep-read-only-sha256 sha msg)) *ep-p256-n*))))
  :rule-classes nil
  :hints (("Goal" :in-theory (e/d (ep-logical-device-address ep-read-only-device-observation)
     (ep-read-only-sha256 ep-root-input-with-digest ep-read-only-raw-digest ep-derivation-address
      mm-os2ip)))))

;; The selected nonce's x coordinate is an admitted natural number. Here
;; the actual source H cell uses the same modular-exponentiation inverse
;; as the normalized Lean source computation.
(defthm ep-p256-source-prepared-link-scale-integer
  (let* ((prepared (ep-read-only-device-inputs sha shake msg pr decoded bits))
         (x (car (ep-pr-k pr)))
         (sig-r (mod x *ep-p256-n*))
         (h-msg (nth 3 prepared)))
    (implies (and (natp x) (not (mm-failp prepared)))
             (equal (nth 5 prepared)
                    (ep-from-ecurve (ep-p256-source-natural-scale
                     (mod (* h-msg (mod (expt sig-r (- *ep-p256-n* 2)) *ep-p256-n*)) *ep-p256-n*)
                     (ep-to-ecurve *ep-p256-generator*))))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ep-p256-source-prepared-link-scale)
                        (:instance ep-p256-field-inverse-word (y (mod (car (ep-pr-k pr)) *ep-p256-n*))
                                                             (p *ep-p256-n*)))
                   :in-theory (e/d (pfield::fep)
                    (ep-pr-k ep-read-only-device-inputs ep-read-only-device-observation
                     ep-logical-device-address ep-p256-source-natural-scale ep-from-ecurve pfield::inv)))))
