; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; The deterministic checks of Annex A.7.2.7.2 through A.7.2.7.5. P-256
; and Tom-256 use Kestrel's short-Weierstrass group operations on the
; specified curves. G1 uses the same primitives as the BBS envelope.

(in-package "ETSI-CD")

(include-book "proof-encoding")
(include-book "../../mm/interface")
(include-book "kestrel/crypto/ecurve/short-weierstrass" :dir :system)

;; NIST SP 800-186, section 3.2.1.3, and Annex A.7.2.2.
(defconst *ep-p256-generator*
  (list #x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296
        #x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5))

(defconst *ep-tom-gt*
  (list 3 40902200210088653215032584946694356296222563095503428277299570638400093548589))

(defconst *ep-tom-ht*
  (list 5 28281484859698624956664858566852274012236038028101624500031073655422126514829))

;; The parser represents an affine point as a two-element list. The
;; Kestrel operations use the pair (x . y) with :INFINITY as the identity.
(defun ep-to-ecurve (point)
  (if (eq point :identity) :infinity (cons (car point) (cadr point))))

(defun ep-from-ecurve (point)
  (if (eq point :infinity) :identity (list (car point) (cdr point))))

(defun ep-p256-scale (point scalar)
  (ep-from-ecurve (ecurve::curve-scalar-* (mod scalar *ep-p256-n*)
                                         (ep-to-ecurve point) *ep-p256-p*
                                         (- *ep-p256-p* 3) *ep-p256-b*)))

(defun ep-tom-scale (point scalar)
  (ep-from-ecurve (ecurve::curve-scalar-* (mod scalar *ep-p256-p*)
                                         (ep-to-ecurve point) *ep-tom-p*
                                         *ep-tom-a* *ep-tom-b*)))

(defun ep-tom-add (left right)
  (ep-from-ecurve (ecurve::curve-group-+ (ep-to-ecurve left) (ep-to-ecurve right)
                                        *ep-tom-p* *ep-tom-a* *ep-tom-b*)))

(defun ep-tom-sub (left right)
  (ep-tom-add left (ep-from-ecurve (ecurve::curve-negate (ep-to-ecurve right) *ep-tom-p*))))

(defun ep-commit-t (value opening)
  (ep-tom-add (ep-tom-scale *ep-tom-gt* value) (ep-tom-scale *ep-tom-ht* opening)))

(defun ep-commit-point (point openings)
  (list (ep-commit-t (car point) (car openings))
        (ep-commit-t (cadr point) (cadr openings))))

(defun ep-fold-tom-coordinate (points bits i acc)
  (if (endp points)
      acc
    (ep-fold-tom-coordinate (cdr points) bits (1+ i)
                            (ep-tom-add acc (ep-tom-scale (car points)
                                                          (expt 2 (* bits i)))))))

(defun ep-fold-tom-commitments (points bits)
  (let ((k (floor (len points) 2)))
    (list (ep-fold-tom-coordinate (take k points) bits 0 :identity)
          (ep-fold-tom-coordinate (nthcdr k points) bits 0 :identity))))

;; A.7.2.7.2 TransferVerify, with the envelope's BBS commitment generators.
(defun ep-transfer-verify (d tm k1 k2 c z s1 s2 bits b-c b-f)
  (let* ((z-low (expt 2 (+ bits b-c)))
         (z-high (expt 2 (+ bits b-c b-f)))
         (gens (mm-commitment-generators *mm-api-id*))
         (y0 (nth 0 gens))
         (y1 (nth 1 gens)))
    (if (or (< z z-low) (>= z z-high) (>= c (expt 2 b-c))
            (mm-failp gens)
            (not (equal (mm-g1-add (mm-g1-mul y0 z) (mm-g1-mul y1 s1))
                        (mm-g1-add k1 (mm-g1-mul d c))))
            (not (equal (ep-commit-t z s2) (ep-tom-add k2 (ep-tom-scale tm c)))))
        :invalid
      :valid)))

;; The right-hand side of a linear Tom-256 verification equation.
(defun ep-tom-challenge-check (left first statement challenge)
  (equal left (ep-tom-add first (ep-tom-scale statement challenge))))

(defun ep-pa-derived (c)
  (acl2::b* (((list c-ax c-ay c-bx c-by c-sx c-sy) c))
    (list (ep-tom-sub c-bx c-ax)
          (ep-tom-sub c-by c-ay)
          (ep-tom-add (ep-tom-add c-ax c-bx) c-sx)
          (ep-tom-sub c-ax c-sx)
          (ep-tom-add c-ay c-sy))))

;; A.7.2.7.3 PAVerify.
(defun ep-pa-verify (c ann e pa-z)
  (acl2::b* (((list ct t1 t2 t3 t4 t5 t6 u1 u2 u3) ann)
             ((list z-t z-rt z-f z-rf z-e1 z-e2 z-g z-rg z-e3 v1 v2 v3) pa-z)
             ((list f1 p1 p2 f3 p3) (ep-pa-derived c)))
    (if (and (not (eq u1 :identity))
             (ep-tom-challenge-check (ep-commit-t z-t z-rt) t1 ct e)
             (ep-tom-challenge-check (ep-commit-t z-f z-rf) t2 f1 e)
             (ep-tom-challenge-check
              (ep-tom-add (ep-tom-scale f1 z-t) (ep-tom-scale *ep-tom-ht* z-e1)) t3 p1 e)
             (ep-tom-challenge-check
              (ep-tom-add (ep-tom-scale ct z-t) (ep-tom-scale *ep-tom-ht* z-e2)) t4 p2 e)
             (ep-tom-challenge-check (ep-commit-t z-g z-rg) t5 f3 e)
             (ep-tom-challenge-check
              (ep-tom-add (ep-tom-scale ct z-g) (ep-tom-scale *ep-tom-ht* z-e3)) t6 p3 e)
             (ep-tom-challenge-check (ep-tom-scale *ep-tom-gt* v3) u3 u1 e)
             (ep-tom-challenge-check
              (ep-tom-add (ep-tom-scale f1 v1) (ep-tom-scale *ep-tom-ht* v2)) u2 u1 e))
        :valid
      :invalid)))

;; A.7.2.7.4 SMRoundVerify.
(defun ep-sm-round-verify (k-point c-w first alpha rr pa-z bit e)
  (if (or (equal alpha 0) (>= alpha *ep-p256-n*)
          (not (or (equal bit 0) (equal bit 1))))
      :invalid
    (acl2::b* ((point (ep-p256-scale k-point alpha))
               ((when (eq point :identity)) :invalid)
               (c-u (take 2 first))
               (c-v (take 2 (nthcdr 2 first)))
               (c-open (if (equal bit 0) c-u c-v))
               ((unless (equal (ep-commit-point point rr) c-open)) :invalid))
      (ep-pa-verify (append c-w c-v c-u) (nthcdr 4 first) e pa-z))))

;; A.7.2.7.5 OnCurveVerify.
(defun ep-on-curve-verify (c-xy oc-first e oc-z)
  (acl2::b* (((list cx cy) c-xy)
             ((list c2 c3 c4 a1 a2 a3 a4 a5 a6) oc-first)
             ((list z0 z1 z2 z3 z4 z5 z6 z7) oc-z)
             (l-oc (ep-tom-sub (ep-tom-add (ep-tom-sub c4 c3) (ep-tom-scale cx 3))
                               (ep-tom-scale *ep-tom-gt* *ep-p256-b*))))
    (if (and (ep-tom-challenge-check (ep-commit-t z0 z1) a1 cx e)
             (ep-tom-challenge-check (ep-commit-t z2 z3) a2 cy e)
             (ep-tom-challenge-check
              (ep-tom-add (ep-tom-scale cx z0) (ep-tom-scale *ep-tom-ht* z4)) a3 c2 e)
             (ep-tom-challenge-check
              (ep-tom-add (ep-tom-scale c2 z0) (ep-tom-scale *ep-tom-ht* z5)) a4 c3 e)
             (ep-tom-challenge-check
              (ep-tom-add (ep-tom-scale cy z2) (ep-tom-scale *ep-tom-ht* z6)) a5 c4 e)
             (ep-tom-challenge-check (ep-tom-scale *ep-tom-ht* z7) a6 l-oc e))
        :valid
      :invalid)))

;; Keep the group computations closed when a downstream proof opens a
;; verifier's control flow.
(in-theory (disable ep-p256-scale ep-tom-scale ep-tom-add ep-tom-sub
                    ep-commit-t ep-commit-point ep-fold-tom-commitments))
