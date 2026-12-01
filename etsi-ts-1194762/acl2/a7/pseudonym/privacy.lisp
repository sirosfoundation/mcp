; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; PM-5: fixed-challenge honest-verifier zero knowledge (bijection) of the pseudonym plugin
; "pseudonym/1" (Annex A clauses A.7.4.6, A.7.4.7 and A.7.4.8.1; model.lisp); RP-5 and NP-2
; analogue.
;
; Statement:
;  Fix k >= 1, generators Y_0, Y_1 in G1, bases OP_0..OP_(k-1) in G1, canonical seed vector
;  ms = (m_0..m_(k-1)), canonical openings ss = (s_0..s_(k-1)), commitments
;  D_i = Y_0 * m_i + Y_1 * s_i, pseudonym nym = dot(OP, ms), and a canonical challenge c.
;  Define:
;    - pm-phi(as, bs, ms, ss, c) = (pm-responses(as, c, ms), pm-responses(bs, c, ss))
;    - pm-psi(zm, zs, ms, ss, c) = (pm-unmask(zm, c, ms), pm-unmask(zs, c, ss))
;  where pm-unmask computes (z_i - c * x_i) mod r.
;  Then:
;   (a) pm-phi and pm-psi are mutual inverses between Z_r^k x Z_r^k and Z_r^k x Z_r^k
;       (pm-5-bijection);
;   (b) for every (zm, zs) in Z_r^k x Z_r^k, letting (as, bs) = pm-psi(zm, zs, ms, ss, c),
;       the verifier-recomputed first messages equal the prover first messages for (as, bs):
;         pm-recompute-t1(ds, zm, zs, c, Y_0, Y_1) = pm-commit-masks(as, bs, Y_0, Y_1)
;         pm-recompute-t2(ops, zm, nym, c)         = dot(ops, as)
;       (pm-5-sim-transcript).
;
; Scope: ideal uniform masks (a, b) in Z_r^k x Z_r^k for fixed challenge c; the modulo-r
; reduction statistical distance of calculate_random_scalars (~2^-131.2 per scalar) and the
; Fiat-Shamir step are handled separately (clause A.9.5 and lean/pseudonym).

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
;; PM-5 (a): Exact bijection on Z_r^k x Z_r^k

(defthm pm-5-bijection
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
  :hints (("Goal" :in-theory (enable pm-phi pm-psi pm-rand-pair-p mm-canonical-scalar))))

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

(local
 (defun pm-sim-dot-ind (ops zm ms)
   (if (endp ops)
       (list zm ms)
     (pm-sim-dot-ind (cdr ops) (cdr zm) (cdr ms)))))

(defthm-m-lincomb pm-sim-dot-step
  :instance g1
  :hyps ((mm-g1p p) (mm-g1p rz) (mm-g1p rm)
         (integerp z) (integerp m) (integerp c))
  :given (((mm-g1-identity) (mm-g1-identity) 0))
  :concl ((mm-g1-add (mm-g1-mul p (- z (* c m)))
                     (mm-g1-sub rz (mm-g1-mul rm c)))
          (mm-g1-sub (mm-g1-add (mm-g1-mul p z) rz)
                     (mm-g1-mul (mm-g1-add (mm-g1-mul p m) rm) c))))

(local
 (defthm pm-sim-recompute-t2
   (implies (and (mm-in-g1 ops)
                 (integer-listp zm) (integer-listp ms)
                 (integerp c)
                 (equal (len zm) (len ops))
                 (equal (len ms) (len ops)))
            (equal (mm-dot ops (pm-unmask zm c ms))
                   (pm-recompute-t2 ops zm (mm-dot ops ms) c)))
   :hints (("Goal" :induct (pm-sim-dot-ind ops zm ms)
            :in-theory (e/d (pm-recompute-t2) (mm-dot)))
           ("Subgoal *1/2"
            :use ((:instance pm-sim-dot-step
                             (p (car ops))
                             (rz (mm-dot (cdr ops) (cdr zm)))
                             (rm (mm-dot (cdr ops) (cdr ms)))
                             (z (car zm)) (m (car ms)) (c c)))))))

(defthm pm-5-sim-transcript
  (implies (and (natp k)
                (mm-g1p y0) (mm-g1p y1)
                (mm-in-g1 ops) (equal (len ops) k)
                (true-listp ms) (mm-valid-scalars ms) (equal (len ms) k)
                (true-listp ss) (mm-valid-scalars ss) (equal (len ss) k)
                (true-listp ds) (equal (len ds) k)
                (pm-commitments-match-p ds ms ss y0 y1)
                (true-listp zm) (mm-valid-scalars zm) (equal (len zm) k)
                (true-listp zs) (mm-valid-scalars zs) (equal (len zs) k)
                (mm-canonical-scalar c))
           (let ((as (pm-unmask zm c ms))
                 (bs (pm-unmask zs c ss)))
             (and (equal (pm-recompute-t1 ds zm zs c y0 y1)
                         (pm-commit-masks as bs y0 y1))
                  (equal (pm-recompute-t2 ops zm (mm-dot ops ms) c)
                         (mm-dot ops as)))))
  :hints (("Goal"
           :use (pm-sim-recompute-t1 pm-sim-recompute-t2)
           :in-theory (disable pm-sim-recompute-t1 pm-sim-recompute-t2
                               pm-recompute-t1 pm-recompute-t2 pm-commit-masks
                               pm-unmask pm-commitments-match-p))))
