; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "proof-encoding")
(local (include-book "../envelope/read-framing"))

(defun ep-frame-finite-point (point)
  (cons (+ 2 (mod (cadr point) 2))
        (mm-i2osp (car point) 32)))

(local
 (defthm ep-restore-point-tag
   (implies (and (consp octets) (equal (car octets) tag))
            (equal (cons tag (cdr octets)) octets))))

;; Successful finite decompression fixes the original canonical x and the
;; tag's y parity. The identity case preserves the reserved all-zero word.
(defthm ep-curve-decompress-reframe
  (let ((point (ep-curve-decompress octets prime a b allow-identity)))
    (implies (not (eq point :invalid))
             (if (eq point :identity)
                 (and allow-identity (equal octets (mm-i2osp 0 33)))
               (and (ep-affine-point-p point prime a b)
                    (equal octets (ep-frame-finite-point point))))))
  :rule-classes nil
  :hints (("Goal"
           :use (:instance a7-frame-integer-word (input (cdr octets)) (width 32))
           :in-theory (e/d (ep-curve-decompress mm-octetsp)
                           (ep-affine-point-p ep-curve-rhs mm-os2ip mm-i2osp mod floor
                            acl2::mod-expt-fast-is-mod-expt)))))

(defthm ep-p256-decompress-reframe
  (let ((point (ep-p256-decompress octets)))
    (implies (not (eq point :invalid))
             (and (ep-p256-point-p point)
                  (equal octets (ep-frame-finite-point point)))))
  :rule-classes nil
  :hints (("Goal"
           :use (:instance ep-curve-decompress-reframe
                           (prime *ep-p256-p*) (a -3) (b *ep-p256-b*) (allow-identity nil))
           :in-theory (e/d (ep-p256-decompress ep-p256-point-p)
                           (ep-curve-decompress ep-affine-point-p ep-frame-finite-point)))))

(defthm ep-tom-decompress-reframe
  (let ((point (ep-tom-decompress octets)))
    (implies (not (eq point :invalid))
             (if (eq point :identity)
                 (equal octets (mm-i2osp 0 33))
               (and (ep-affine-point-p point *ep-tom-p* *ep-tom-a* *ep-tom-b*)
                    (equal octets (ep-frame-finite-point point))))))
  :rule-classes nil
  :hints (("Goal"
           :use (:instance ep-curve-decompress-reframe
                           (prime *ep-tom-p*) (a *ep-tom-a*) (b *ep-tom-b*) (allow-identity t))
           :in-theory (e/d (ep-tom-decompress)
                           (ep-curve-decompress ep-affine-point-p ep-frame-finite-point)))))
