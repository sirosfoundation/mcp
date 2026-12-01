; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; PM-5: fixed-challenge honest-verifier zero knowledge conditioned on accepted
; masks for pseudonym/1 (Annex A clauses A.7.4.6 to A.7.4.8.1).
;
; Fix the ordered commitments D_i = Y_0 * m_i + Y_1 * s_i, one scope point
; OP, the scalar evaluation point z, the admissible nym = OP * poly_eval(m,z)
; and a canonical challenge c. Accepted masks have a nonidentity
; Ut = OP * poly_eval(a,z). Accepted responses have a nonidentity
; Uv = OP * poly_eval(z_m,z) - nym*c. The response filter uses public data.
;
; The affine response map and its inverse give a bijection between these
; two domains (pm-5-bijection). On accepted responses the verifier
; recomputes the prover's first messages (pm-5-sim-transcript).
;
; The bijection concerns ideal uniform masks, conditioned on passing the
; mask check at fixed c. The sampler's modulo-r bias and the Fiat-Shamir
; step are treated separately (clause A.9.5 and lean/pseudonym).

(in-package "ETSI-CD")

(include-book "completeness")
(local (include-book "kestrel/arithmetic-light/mod" :dir :system))

(local (in-theory (disable mm-core-sign-a)))

;; ---------------------------------------------------------------------------------------------
;; Statement helpers

(defun pm-unmask (zs c xs)
  (if (endp zs)
      nil
    (cons (mod (- (car zs) (* c (car xs))) *mm-r*)
          (pm-unmask (cdr zs) c (cdr xs)))))

(defun pm-phi (as bs ms ss c)
  (list (pm-responses as c ms) (pm-responses bs c ss)))

(defun pm-psi (zm zs ms ss c)
  (list (pm-unmask zm c ms) (pm-unmask zs c ss)))

(defun pm-rand-pair-p (k pair)
  (and (true-listp pair)
       (equal (len pair) 2)
       (true-listp (nth 0 pair))
       (mm-valid-scalars (nth 0 pair))
       (equal (len (nth 0 pair)) k)
       (true-listp (nth 1 pair))
       (mm-valid-scalars (nth 1 pair))
       (equal (len (nth 1 pair)) k)))

(defun pm-accepted-mask-p (k op z pair)
  (and (pm-rand-pair-p k pair)
       (not (equal (pm-polynomial-point op z (nth 0 pair)) (mm-g1-identity)))))

(defun pm-accepted-response-p (k op z nym c pair)
  (and (pm-rand-pair-p k pair)
       (not (equal (pm-recompute-t2 op z (nth 0 pair) nym c) (mm-g1-identity)))))

;; ---------------------------------------------------------------------------------------------
;; Modular scalar inverse identities

(local
 (encapsulate
   ()
   (local (include-book "arithmetic-5/top" :dir :system))

   (defthm pm-mod-unmask-of-resp
     (implies (and (mm-canonical-scalar a)
                   (integerp c) (integerp x))
              (equal (mod (- (mod (+ a (* c x)) *mm-r*) (* c x)) *mm-r*)
                     a))
     :hints (("Goal" :in-theory (enable mm-canonical-scalar))))

   (defthm pm-mod-resp-of-unmask
     (implies (and (mm-canonical-scalar z)
                   (integerp c) (integerp x))
              (equal (mod (+ (mod (- z (* c x)) *mm-r*) (* c x)) *mm-r*)
                     z))
     :hints (("Goal" :in-theory (enable mm-canonical-scalar))))))

(local
 (defthm pm-unmask-shape
   (implies (and (integer-listp zs) (integer-listp xs) (integerp c)
                 (equal (len zs) (len xs)))
            (and (true-listp (pm-unmask zs c xs))
                 (equal (len (pm-unmask zs c xs)) (len zs))
                 (mm-valid-scalars (pm-unmask zs c xs))))
   :hints (("Goal" :induct (pm-unmask zs c xs)
            :in-theory (enable mm-canonical-scalar)))))

(local
 (defthm pm-responses-shape-pub
   (implies (and (integer-listp as) (integer-listp xs) (integerp c)
                 (equal (len as) (len xs)))
            (and (true-listp (pm-responses as c xs))
                 (equal (len (pm-responses as c xs)) (len as))
                 (mm-valid-scalars (pm-responses as c xs))))
   :hints (("Goal" :induct (pm-responses as c xs)
            :in-theory (enable mm-canonical-scalar)))))

(local
 (defthm pm-unmask-of-responses
   (implies (and (true-listp as) (mm-valid-scalars as)
                 (integer-listp xs) (integerp c)
                 (equal (len as) (len xs)))
            (equal (pm-unmask (pm-responses as c xs) c xs)
                   as))
   :hints (("Goal" :induct (pm-responses as c xs)))))

(local
 (defthm pm-responses-of-unmask
   (implies (and (true-listp zs) (mm-valid-scalars zs)
                 (integer-listp xs) (integerp c)
                 (equal (len zs) (len xs)))
            (equal (pm-responses (pm-unmask zs c xs) c xs)
                   zs))
   :hints (("Goal" :induct (pm-unmask zs c xs)))))

;; ---------------------------------------------------------------------------------------------
;; The affine scalar inverse on the ambient domain.

(local
 (defthm pm-mask-response-affine-inverse
  (implies (and (natp k)
                (true-listp ms) (mm-valid-scalars ms) (equal (len ms) k)
                (true-listp ss) (mm-valid-scalars ss) (equal (len ss) k)
                (mm-canonical-scalar c))
           (and (implies (pm-rand-pair-p k u)
                         (and (pm-rand-pair-p k (pm-phi (nth 0 u) (nth 1 u) ms ss c))
                              (equal (pm-psi (nth 0 (pm-phi (nth 0 u) (nth 1 u) ms ss c))
                                             (nth 1 (pm-phi (nth 0 u) (nth 1 u) ms ss c))
                                             ms ss c)
                                     u)))
                (implies (pm-rand-pair-p k z)
                         (and (pm-rand-pair-p k (pm-psi (nth 0 z) (nth 1 z) ms ss c))
                              (equal (pm-phi (nth 0 (pm-psi (nth 0 z) (nth 1 z) ms ss c))
                                             (nth 1 (pm-psi (nth 0 z) (nth 1 z) ms ss c))
                                             ms ss c)
                                     z)))))
  :hints (("Goal" :in-theory (enable pm-phi pm-psi pm-rand-pair-p mm-canonical-scalar)))))

(local
 (defthm pm-sim-recompute-t2
   (implies (and (mm-g1p op) (integerp z)
                 (true-listp zm) (mm-valid-scalars zm)
                 (integer-listp ms)
                 (integerp c)
                 (equal (len zm) (len ms)))
            (equal (pm-recompute-t2 op z zm (pm-polynomial-point op z ms) c)
                   (pm-polynomial-point op z (pm-unmask zm c ms))))
   :hints (("Goal" :use ((:instance pm-recompute-t2-of-honest (as (pm-unmask zm c ms))))
            :in-theory (disable pm-recompute-t2-of-honest pm-recompute-t2 pm-unmask
                                pm-polynomial-point-cons)))))

;; PM-5 (a): The response maps preserve the nonidentity first-message domains.
(defthm pm-5-bijection
  (let* ((nym (pm-polynomial-point op z ms))
         (phi (pm-phi (nth 0 u) (nth 1 u) ms ss c))
         (psi (pm-psi (nth 0 responses) (nth 1 responses) ms ss c)))
    (implies (and (natp k)
                  (mm-g1p op) (mm-canonical-scalar z)
                  (true-listp ms) (mm-valid-scalars ms) (equal (len ms) k)
                  (true-listp ss) (mm-valid-scalars ss) (equal (len ss) k)
                  (mm-canonical-scalar c)
                  (pm-nym-point-p nym))
             (and (implies (pm-accepted-mask-p k op z u)
                           (and (pm-accepted-response-p k op z nym c phi)
                                (equal (pm-psi (nth 0 phi) (nth 1 phi) ms ss c) u)))
                  (implies (pm-accepted-response-p k op z nym c responses)
                           (and (pm-accepted-mask-p k op z psi)
                                (equal (pm-phi (nth 0 psi) (nth 1 psi) ms ss c)
                                       responses))))))
  :hints (("Goal"
           :use ((:instance pm-mask-response-affine-inverse (z responses))
                 (:instance pm-recompute-t2-of-honest (as (nth 0 u)))
                 (:instance pm-sim-recompute-t2 (zm (nth 0 responses))))
           :in-theory (e/d (pm-accepted-mask-p pm-accepted-response-p pm-rand-pair-p
                            pm-phi pm-psi mm-canonical-scalar)
                           (pm-recompute-t2 pm-recompute-t2-of-honest pm-sim-recompute-t2
                            pm-mask-response-affine-inverse pm-responses pm-unmask
                            pm-polynomial-point-cons)))))

;; ---------------------------------------------------------------------------------------------
;; PM-5 (b): Verifier recomputation on (zm, zs) equals prover first messages on psi(zm, zs)

(local
 (defun pm-sim-t1-ind (ds zm zs ms ss)
   (if (endp ds)
       (list zm zs ms ss)
     (pm-sim-t1-ind (cdr ds) (cdr zm) (cdr zs) (cdr ms) (cdr ss)))))

(defthm-m-lincomb pm-sim-t1-single
  :instance g1
  :hyps ((mm-g1p y0) (mm-g1p y1)
         (integerp zm) (integerp zs) (integerp m) (integerp s) (integerp c))
  :given (((mm-g1-identity) (mm-g1-identity) 0))
  :concl ((mm-g1-sub (mm-g1-add (mm-g1-mul y0 zm) (mm-g1-mul y1 zs))
                     (mm-g1-mul (mm-g1-add (mm-g1-mul y0 m) (mm-g1-mul y1 s)) c))
          (mm-g1-add (mm-g1-mul y0 (- zm (* c m)))
                     (mm-g1-mul y1 (- zs (* c s))))))

(local
 (defthm pm-sim-recompute-t1
   (implies (and (mm-g1p y0) (mm-g1p y1)
                 (integer-listp zm) (integer-listp zs)
                 (integer-listp ms) (integer-listp ss)
                 (integerp c)
                 (equal (len zm) (len ds))
                 (equal (len zs) (len ds))
                 (pm-commitments-match-p ds ms ss y0 y1))
            (equal (pm-recompute-t1 ds zm zs c y0 y1)
                   (pm-commit-masks (pm-unmask zm c ms) (pm-unmask zs c ss) y0 y1)))
   :hints (("Goal" :induct (pm-sim-t1-ind ds zm zs ms ss))
           ("Subgoal *1/2"
            :use ((:instance pm-sim-t1-single
                             (zm (car zm)) (zs (car zs)) (m (car ms)) (s (car ss)) (c c)))))))

(defthm pm-5-sim-transcript
  (implies (and (natp k)
                (mm-g1p y0) (mm-g1p y1)
                (mm-g1p op) (mm-canonical-scalar z)
                (true-listp ms) (mm-valid-scalars ms) (equal (len ms) k)
                (true-listp ss) (mm-valid-scalars ss) (equal (len ss) k)
                (true-listp ds) (equal (len ds) k)
                (pm-commitments-match-p ds ms ss y0 y1)
                (mm-canonical-scalar c)
                (pm-nym-point-p (pm-polynomial-point op z ms))
                (pm-accepted-response-p k op z (pm-polynomial-point op z ms) c (list zm zs)))
           (let ((as (pm-unmask zm c ms))
                 (bs (pm-unmask zs c ss)))
             (and (equal (pm-recompute-t1 ds zm zs c y0 y1)
                         (pm-commit-masks as bs y0 y1))
                  (equal (pm-recompute-t2 op z zm (pm-polynomial-point op z ms) c)
                         (pm-polynomial-point op z as))
                  (not (equal (pm-polynomial-point op z as) (mm-g1-identity))))))
  :hints (("Goal"
           :use (pm-sim-recompute-t1 pm-sim-recompute-t2)
           :in-theory (e/d (pm-accepted-response-p pm-rand-pair-p mm-canonical-scalar)
                           (pm-sim-recompute-t1 pm-sim-recompute-t2
                            pm-recompute-t1 pm-recompute-t2 pm-commit-masks
                            pm-polynomial-point-cons pm-unmask pm-commitments-match-p)))))
