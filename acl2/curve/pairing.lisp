; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; The pairing h and GT of the curve model (curve/model.lisp, G-1): the facts the completeness
; and extraction proofs about the pseudocode of the ETSI profile "BBS with Committed
; Disclosures" (TS 119 476-2 Annex A) use (CD-9, CD-10). Proved from the
; model's constraints (GT an abelian group; h bilinear, nondegenerate at BP2) and the G1, G2
; instances of the module library (algebra.lisp).
;
; GT (enabled rewrite rules): gt-mul-identity-left, gt-mul-identity-right, gt-mul-inv-left,
;   gt-mul-cancel-left (x y = x z <=> y = z), gt-mul-comm-2; rule-classes nil: gt-inv-unique
;   (x y = 1 ==> x^-1 = y), gt-idempotent (x x = x ==> x = 1).
; The pairing at the identities and at negations (enabled):
;   pairing-of-g2-identity   h(P, Identity_G2) = Identity_GT
;   pairing-of-g1-identity   h(Identity_G1, Q) = Identity_GT
;   pairing-of-g1-neg        h(-P, Q) = h(P, Q)^-1
;   pairing-of-g2-neg        h(P, -Q) = h(P, Q)^-1
;   pairing-neg-left-product, pairing-neg-right-product (rule-classes nil)
;                            h(P, Q) h(-P, Q) = Identity_GT, h(P, Q) h(P, -Q) = Identity_GT
;   pairing-neg-right-to-left (disabled)  h(P, -Q) = h(-P, Q)
; Powers: (mm-gt-pow x k) = x * ... * x (k factors; Identity_GT for k = 0 or k not a natural):
;   gtp-of-mm-gt-pow, mm-gt-pow-of-identity (1^k = 1), mm-gt-pow-of-mul ((x y)^k = x^k y^k),
;   mm-gt-pow-of-sum (x^(a+b) = x^a x^b), mm-gt-pow-of-inverse-pair (x y = 1 ==> x^k y^k = 1),
;   mm-gt-pow-of-pairing-mod (h(P, Q)^(k mod r) = h(P, Q)^k), all enabled;
;   disabled (enable or :use them):
;   pairing-of-g1-mul-natp   h(P * k, Q) = h(P, Q)^k              (natural k)
;   pairing-of-g1-mul        h(P * k, Q) = h(P, Q)^(ifix(k) mod r)  (any k, as the model reads
;                                                                    scalars)
;   pairing-of-g2-mul-natp, pairing-of-g2-mul: the same for h(P, Q * k);
;   pairing-mul-right-to-left  h(P, Q * s) = h(P * s, Q)            (integer s)
;   pairing-add-left-collect   h(P, Q) h(P2, Q) = h(P + P2, Q).
; Every statement about h has hypotheses (mm-g1p P), (mm-g2p Q).
;
; The facts of the proofs (rule-classes nil, for :use). CoreVerify's equation is written as
; mm/core.lisp writes it, h(A, W) * h(A * e - B, BP2) = Identity_GT with A * e - B =
; (mm-g1-sub (mm-g1-mul a e) b); ProofVerify's pairing check is cd7-pairing-ok
; (cd7/verify.lisp), h(A_bar, W) * h(B_bar, -BP2) = Identity_GT.
;  (a) completeness:
;   cd7-pairing-ok-of-core-equation      A, B in G1, W in G2, e an integer, CoreVerify's
;                                        equation for (A, e), B, W  ==>  for every k,
;                                        cd7-pairing-ok(A * k, (B - A * e) * k, W);
;   cd7-pairing-ok-of-proof-init-points  the same with ProofInit's formulas: D = B * r2,
;                                        A_bar = A * (r1 * r2 mod r), B_bar = D * r1 - A_bar * e
;                                        (integers r1, r2);
;   cd7-pairing-ok-of-proof-init         about the procedure: ProofInit's A_bar, B_bar
;                                        ((nth 0 init-res), (nth 1 init-res) of
;                                        cd7-proof-init-body) pass the check when the signature
;                                        (A, e) satisfies CoreVerify's equation with
;                                        B = P1 + Q_1 * domain + dot(msg_generators, messages);
;   core-equation-of-core-sign           CoreSign's A = B * inverse(SK + e) satisfies
;                                        CoreVerify's equation with W = BP2 * SK
;                                        (SK + e != 0 mod r);
;  (b) extraction:
;   cd7-pairing-ok-extract               A_bar, B_bar in G1, x an integer,
;                                        cd7-pairing-ok(A_bar, B_bar, BP2 * x)
;                                        ==>  A_bar * x = B_bar;
;   core-equation-of-extracted           A in G1, x, e integers, A * (x + e) = B  ==>
;                                        CoreVerify's equation for (A, e), B, W = BP2 * x.

(in-package "ETSI-CD")

(include-book "algebra")
(include-book "../cd7/verify")
(local (include-book "kestrel/arithmetic-light/mod" :dir :system))

;; ---------------------------------------------------------------------------------------------
;; GT (A.2.5): an abelian group (curve-gt-* of the model)

(local (in-theory (enable curve-gtp-booleanp curve-gtp-of-identity curve-gtp-of-mul
                          curve-gtp-of-inv curve-gtp-of-pairing)))

(defthm gt-mul-identity-left
  (implies (mm-gtp x)
           (equal (mm-gt-mul (mm-gt-identity) x) x))
  :hints (("Goal" :use ((:instance curve-gt-mul-comm (x (mm-gt-identity)) (y x))
                        curve-gt-mul-identity))))

(defthm gt-mul-identity-right
  (implies (mm-gtp x)
           (equal (mm-gt-mul x (mm-gt-identity)) x))
  :hints (("Goal" :use curve-gt-mul-identity)))

(defthm gt-mul-inv-left
  (implies (mm-gtp x)
           (equal (mm-gt-mul (mm-gt-inv x) x) (mm-gt-identity)))
  :hints (("Goal" :use ((:instance curve-gt-mul-comm (x (mm-gt-inv x)) (y x))
                        curve-gt-mul-inv))))

;; x y = x z  <=>  y = z
(defthm gt-mul-cancel-left
  (implies (and (mm-gtp x) (mm-gtp y) (mm-gtp z))
           (equal (equal (mm-gt-mul x y) (mm-gt-mul x z))
                  (equal y z)))
  :hints (("Goal" :use ((:instance curve-gt-mul-assoc (x (mm-gt-inv x)) (y x) (z y))
                        (:instance curve-gt-mul-assoc (x (mm-gt-inv x)) (y x) (z z))))))

;; x y = 1  ==>  y = x^-1
(defthm gt-inv-unique
  (implies (and (mm-gtp x) (mm-gtp y)
                (equal (mm-gt-mul x y) (mm-gt-identity)))
           (equal (mm-gt-inv x) y))
  :rule-classes nil
  :hints (("Goal" :use ((:instance gt-mul-cancel-left (y (mm-gt-inv x)) (z y))
                        curve-gt-mul-inv)
           :in-theory (disable gt-mul-cancel-left))))

;; x x = x  ==>  x = 1
(defthm gt-idempotent
  (implies (and (mm-gtp x)
                (equal (mm-gt-mul x x) x))
           (equal x (mm-gt-identity)))
  :rule-classes nil
  :hints (("Goal" :use ((:instance gt-mul-cancel-left (y x) (z (mm-gt-identity)))
                        curve-gt-mul-identity)
           :in-theory (disable gt-mul-cancel-left))))

(defthm gt-mul-comm-2
  (implies (and (mm-gtp x) (mm-gtp y) (mm-gtp z))
           (equal (mm-gt-mul x (mm-gt-mul y z))
                  (mm-gt-mul y (mm-gt-mul x z))))
  :rule-classes ((:rewrite :loop-stopper ((x y mm-gt-mul))))
  :hints (("Goal" :use ((:instance curve-gt-mul-assoc (x x) (y y) (z z))
                        (:instance curve-gt-mul-assoc (x y) (y x) (z z))
                        (:instance curve-gt-mul-comm (x x) (y y))))))

;; ---------------------------------------------------------------------------------------------
;; The pairing at the identities and at negated points

;; h(P, Identity_G2) = Identity_GT
(defthm pairing-of-g2-identity
  (implies (mm-g1p p)
           (equal (mm-pairing p (mm-g2-identity)) (mm-gt-identity)))
  :hints (("Goal" :use ((:instance gt-idempotent (x (mm-pairing p (mm-g2-identity))))
                        (:instance curve-pairing-add-right
                                   (q (mm-g2-identity)) (q2 (mm-g2-identity)))
                        (:instance curve-g2-add-identity (p (mm-g2-identity))))
           :in-theory (enable curve-g2p-of-identity))))

;; h(Identity_G1, Q) = Identity_GT
(defthm pairing-of-g1-identity
  (implies (mm-g2p q)
           (equal (mm-pairing (mm-g1-identity) q) (mm-gt-identity)))
  :hints (("Goal" :use ((:instance gt-idempotent (x (mm-pairing (mm-g1-identity) q)))
                        (:instance curve-pairing-add-left
                                   (p (mm-g1-identity)) (p2 (mm-g1-identity)))
                        (:instance curve-g1-add-identity (p (mm-g1-identity))))
           :in-theory (enable curve-g1p-of-identity))))

;; h(-P, Q) = h(P, Q)^-1
(defthm pairing-of-g1-neg
  (implies (and (mm-g1p p) (mm-g2p q))
           (equal (mm-pairing (mm-g1-neg p) q)
                  (mm-gt-inv (mm-pairing p q))))
  :hints (("Goal" :use ((:instance gt-inv-unique (x (mm-pairing p q))
                                   (y (mm-pairing (mm-g1-neg p) q)))
                        (:instance curve-pairing-add-left (p2 (mm-g1-neg p))))
           :in-theory (enable curve-g1p-of-neg g1-bridge-add-neg-right))))

;; h(P, -Q) = h(P, Q)^-1
(defthm pairing-of-g2-neg
  (implies (and (mm-g1p p) (mm-g2p q))
           (equal (mm-pairing p (mm-g2-neg q))
                  (mm-gt-inv (mm-pairing p q))))
  :hints (("Goal" :use ((:instance gt-inv-unique (x (mm-pairing p q))
                                   (y (mm-pairing p (mm-g2-neg q))))
                        (:instance curve-pairing-add-right (q2 (mm-g2-neg q))))
           :in-theory (enable curve-g2p-of-neg g2-bridge-add-neg-right))))

;; h(P, -Q) = h(-P, Q)
(defthm pairing-neg-right-to-left
  (implies (and (mm-g1p p) (mm-g2p q))
           (equal (mm-pairing p (mm-g2-neg q))
                  (mm-pairing (mm-g1-neg p) q))))

(in-theory (disable pairing-neg-right-to-left))

;; h(P, Q) h(-P, Q) = Identity_GT
(defthm pairing-neg-left-product
  (implies (and (mm-g1p p) (mm-g2p q))
           (equal (mm-gt-mul (mm-pairing p q) (mm-pairing (mm-g1-neg p) q))
                  (mm-gt-identity)))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable curve-gt-mul-inv))))

;; h(P, Q) h(P, -Q) = Identity_GT
(defthm pairing-neg-right-product
  (implies (and (mm-g1p p) (mm-g2p q))
           (equal (mm-gt-mul (mm-pairing p q) (mm-pairing p (mm-g2-neg q)))
                  (mm-gt-identity)))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable curve-gt-mul-inv))))

;; ---------------------------------------------------------------------------------------------
;; Powers in GT

;; x^k in GT (A.2.5, written multiplicatively): x * ... * x (k factors), Identity_GT for
;; k = 0 (and for k not a natural).
(defun mm-gt-pow (x k)
  (if (zp k)
      (mm-gt-identity)
    (mm-gt-mul x (mm-gt-pow x (- k 1)))))

(defthm gtp-of-mm-gt-pow
  (mm-gtp (mm-gt-pow x k)))

(defthm mm-gt-pow-of-identity
  (equal (mm-gt-pow (mm-gt-identity) k)
         (mm-gt-identity)))

(defthm mm-gt-pow-of-mul
  (implies (and (mm-gtp x) (mm-gtp y))
           (equal (mm-gt-pow (mm-gt-mul x y) k)
                  (mm-gt-mul (mm-gt-pow x k) (mm-gt-pow y k))))
  :hints (("Goal" :in-theory (enable curve-gt-mul-assoc curve-gt-mul-comm))))

(defthm mm-gt-pow-of-sum
  (implies (and (mm-gtp x) (natp a) (natp b))
           (equal (mm-gt-pow x (+ a b))
                  (mm-gt-mul (mm-gt-pow x a) (mm-gt-pow x b))))
  :hints (("Goal" :induct (mm-gt-pow x a)
           :in-theory (enable curve-gt-mul-assoc))))

;; ---------------------------------------------------------------------------------------------
;; The pairing and scalar multiplication

;; P * k = P * (k - 1) + P, for a variable k (one step).
(local
 (defthm g1-mul-step
   (implies (and (mm-g1p p) (integerp k))
            (equal (mm-g1-mul p k)
                   (mm-g1-add (mm-g1-mul p (+ -1 k)) p)))
   :rule-classes nil))

(local
 (defthm g1-mul-step-rewrite
   (implies (and (syntaxp (symbolp k))
                 (mm-g1p p) (integerp k) (< 0 k))
            (equal (mm-g1-mul p k)
                   (mm-g1-add (mm-g1-mul p (+ -1 k)) p)))
   :hints (("Goal" :use g1-mul-step))))

(local (in-theory (disable g1-mul-step-rewrite)))

;; h(P * k, Q) = h(P, Q)^k for a natural k.
(defthm pairing-of-g1-mul-natp
  (implies (and (mm-g1p p) (mm-g2p q) (natp k))
           (equal (mm-pairing (mm-g1-mul p k) q)
                  (mm-gt-pow (mm-pairing p q) k)))
  :hints (("Goal" :induct (mm-gt-pow (mm-pairing p q) k)
           :in-theory (enable g1-mul-step-rewrite curve-pairing-add-left curve-gt-mul-comm))))

;; h(P * k, Q) = h(P, Q)^(k mod r) for every k (the model reads a scalar mod r).
(defthm pairing-of-g1-mul
  (implies (and (mm-g1p p) (mm-g2p q))
           (equal (mm-pairing (mm-g1-mul p k) q)
                  (mm-gt-pow (mm-pairing p q) (mod (ifix k) *r*))))
  :hints (("Goal" :use (:instance pairing-of-g1-mul-natp (k (mod (ifix k) *r*)))
           :in-theory (disable pairing-of-g1-mul-natp))))

;; h(P, Q * k) = h(P, Q)^(k mod r)
(defthm pairing-of-g2-mul
  (implies (and (mm-g1p p) (mm-g2p q))
           (equal (mm-pairing p (mm-g2-mul q k))
                  (mm-gt-pow (mm-pairing p q) (mod (ifix k) *r*))))
  :hints (("Goal" :use ((:instance pairing-of-g1-mul (k (ifix k)))
                        (:instance curve-pairing-mul (s (ifix k))))
           :in-theory (disable pairing-of-g1-mul))))

;; h(P, Q * k) = h(P, Q)^k for a natural k.
(defthm pairing-of-g2-mul-natp
  (implies (and (mm-g1p p) (mm-g2p q) (natp k))
           (equal (mm-pairing p (mm-g2-mul q k))
                  (mm-gt-pow (mm-pairing p q) k)))
  :hints (("Goal" :use ((:instance pairing-of-g1-mul-natp)
                        (:instance curve-pairing-mul (s k)))
           :in-theory (disable pairing-of-g1-mul-natp pairing-of-g2-mul pairing-of-g1-mul))))

;; A value of the pairing has order dividing r: h(P, Q)^k = h(P, Q)^(k mod r).
(defthm mm-gt-pow-of-pairing-mod
  (implies (and (mm-g1p p) (mm-g2p q) (natp k))
           (equal (mm-gt-pow (mm-pairing p q) (mod k *r*))
                  (mm-gt-pow (mm-pairing p q) k)))
  :hints (("Goal" :use (pairing-of-g1-mul-natp pairing-of-g1-mul)
           :in-theory (disable pairing-of-g1-mul-natp pairing-of-g1-mul))))

;; h(P, Q * s) = h(P * s, Q), oriented to move scalars to G1.
(defthm pairing-mul-right-to-left
  (implies (and (mm-g1p p) (mm-g2p q) (integerp s))
           (equal (mm-pairing p (mm-g2-mul q s))
                  (mm-pairing (mm-g1-mul p s) q)))
  :hints (("Goal" :use curve-pairing-mul)))

;; h(P, Q) h(P2, Q) = h(P + P2, Q), oriented to collect pairings with the same right argument.
(defthm pairing-add-left-collect
  (implies (and (mm-g1p p) (mm-g1p p2) (mm-g2p q))
           (equal (mm-gt-mul (mm-pairing p q) (mm-pairing p2 q))
                  (mm-pairing (mm-g1-add p p2) q)))
  :hints (("Goal" :use curve-pairing-add-left)))

(in-theory (disable pairing-of-g1-mul-natp pairing-of-g1-mul pairing-of-g2-mul
                    pairing-of-g2-mul-natp pairing-mul-right-to-left pairing-add-left-collect))

;; x y = 1  ==>  x^n y^n = 1
(defthm mm-gt-pow-of-inverse-pair
  (implies (and (mm-gtp x) (mm-gtp y)
                (equal (mm-gt-mul x y) (mm-gt-identity)))
           (equal (mm-gt-mul (mm-gt-pow x n) (mm-gt-pow y n))
                  (mm-gt-identity)))
  :hints (("Goal" :use (gt-inv-unique
                        (:instance mm-gt-pow-of-mul (y (mm-gt-inv x)) (k n)))
           :in-theory (enable curve-gt-mul-inv))))

;; ---------------------------------------------------------------------------------------------
;; (a) Completeness: CoreVerify's equation gives ProofVerify's pairing check

;; CoreVerify's pairing equation (A.5.6.3), as mm/core.lisp writes it:
;;   h(A, W) * h(A * e - B, BP2) = Identity_GT.
;; ProofVerify's (A.5.6.5), cd7-pairing-ok (cd7/verify.lisp):
;;   h(A_bar, W) * h(B_bar, -BP2) = Identity_GT.

;; -((B - A e) k) = (A e - B) k
(local
 (defthm neg-of-b-bar
   (implies (and (mm-g1p a) (mm-g1p b) (integerp e) (integerp k))
            (equal (mm-g1-neg (mm-g1-mul (mm-g1-sub b (mm-g1-mul a e)) k))
                   (mm-g1-mul (mm-g1-sub (mm-g1-mul a e) b) k)))))

(local (in-theory (disable neg-of-b-bar)))

(local
 (defthm cd7-pairing-ok-of-core-equation-integer
   (implies (and (mm-g1p a) (mm-g1p b) (mm-g2p w) (integerp e) (integerp k)
                 (equal (mm-gt-mul (mm-pairing a w)
                                   (mm-pairing (mm-g1-sub (mm-g1-mul a e) b) (mm-g2-bp2)))
                        (mm-gt-identity)))
            (cd7-pairing-ok (mm-g1-mul a k)
                            (mm-g1-mul (mm-g1-sub b (mm-g1-mul a e)) k)
                            w))
   :hints (("Goal" :in-theory (union-theories
                               (theory 'minimal-theory)
                               '(cd7-pairing-ok pairing-neg-right-to-left neg-of-b-bar
                                 pairing-of-g1-mul mm-gt-pow-of-inverse-pair
                                 curve-g1p-of-add curve-g1p-of-neg curve-g1p-of-mul
                                 curve-g2p-of-bp2 curve-gtp-of-pairing
                                 curve-g1p-booleanp curve-g2p-booleanp curve-gtp-booleanp))))))

;; (a) For every k: if CoreVerify's equation holds for (A, e) and B, then ProofVerify's pairing
;; check holds for A_bar = A * k and B_bar = (B - A * e) * k.
(defthm cd7-pairing-ok-of-core-equation
  (implies (and (mm-g1p a) (mm-g1p b) (mm-g2p w) (integerp e)
                (equal (mm-gt-mul (mm-pairing a w)
                                  (mm-pairing (mm-g1-sub (mm-g1-mul a e) b) (mm-g2-bp2)))
                       (mm-gt-identity)))
           (cd7-pairing-ok (mm-g1-mul a k)
                           (mm-g1-mul (mm-g1-sub b (mm-g1-mul a e)) k)
                           w))
  :rule-classes nil
  :hints (("Goal" :use (:instance cd7-pairing-ok-of-core-equation-integer (k (ifix k)))
           :in-theory (disable cd7-pairing-ok-of-core-equation-integer))))

;; B_bar of ProofInit: D * r1 - A_bar * e = (B - A e) (r1 r2), with D = B * r2 and
;; A_bar = A * (r1 * r2 mod r) = A * (r1 r2) (g1-smul-mod).
(local
 (defthm proof-init-b-bar-form
   (implies (and (mm-g1p a) (mm-g1p b) (integerp e) (integerp r1) (integerp r2))
            (equal (mm-g1-sub (mm-g1-mul (mm-g1-mul b r2) r1)
                              (mm-g1-mul (mm-g1-mul a (* r1 r2)) e))
                   (mm-g1-mul (mm-g1-sub b (mm-g1-mul a e)) (* r1 r2))))))

(local (in-theory (disable proof-init-b-bar-form)))

;; (a) in the form ProofInit computes A_bar and B_bar (A.5.7.2).
(defthm cd7-pairing-ok-of-proof-init-points
  (implies (and (mm-g1p a) (mm-g1p b) (mm-g2p w) (integerp e) (integerp r1) (integerp r2)
                (equal (mm-gt-mul (mm-pairing a w)
                                  (mm-pairing (mm-g1-sub (mm-g1-mul a e) b) (mm-g2-bp2)))
                       (mm-gt-identity)))
           (let* ((d (mm-g1-mul b r2))
                  (a-bar (mm-g1-mul a (mod (* r1 r2) *mm-r*)))
                  (b-bar (mm-g1-sub (mm-g1-mul d r1) (mm-g1-mul a-bar e))))
             (cd7-pairing-ok a-bar b-bar w)))
  :rule-classes nil
  :hints (("Goal" :use (:instance cd7-pairing-ok-of-core-equation (k (* r1 r2)))
           :in-theory (enable proof-init-b-bar-form))))

;; (a) about the procedure: ProofInit's A_bar, B_bar (cd7-proof-init-body, cd7/prover.lisp)
;; pass ProofVerify's pairing check whenever the signature (A, e) satisfies CoreVerify's
;; equation for B = P1 + Q_1 * domain + dot(msg_generators, messages) (A.5.6.3).
(defthm cd7-pairing-ok-of-proof-init
  (let ((init-res (cd7-proof-init-body p1 q1 msg-generators domain messages
                                       undisclosed-indexes commitment-indexes a e
                                       random-scalars s-tildes commitment-gens))
        (b (mm-g1-add (mm-g1-add p1 (mm-g1-mul q1 domain))
                      (mm-dot msg-generators messages))))
    (implies (and (not (mm-failp init-res))
                  (mm-g1p a) (mm-g2p w) (integerp e)
                  (integerp (nth 0 random-scalars)) (integerp (nth 1 random-scalars))
                  (equal (mm-gt-mul (mm-pairing a w)
                                    (mm-pairing (mm-g1-sub (mm-g1-mul a e) b) (mm-g2-bp2)))
                         (mm-gt-identity)))
             (cd7-pairing-ok (nth 0 init-res) (nth 1 init-res) w)))
  :rule-classes nil
  :hints (("Goal" :use ((:instance cd7-pairing-ok-of-proof-init-points
                                   (b (mm-g1-add (mm-g1-add p1 (mm-g1-mul q1 domain))
                                                 (cd7-recompute-dot msg-generators messages)))
                                   (r1 (nth 0 random-scalars))
                                   (r2 (nth 1 random-scalars)))))))

;; ---------------------------------------------------------------------------------------------
;; (b) Extraction

;; h(A_bar, BP2 * x) h(B_bar, -BP2) = h(A_bar * x - B_bar, BP2)
(local
 (defthm cd7-pairing-ok-as-one-pairing
   (implies (and (mm-g1p a-bar) (mm-g1p b-bar) (integerp x))
            (equal (cd7-pairing-ok a-bar b-bar (mm-g2-mul (mm-g2-bp2) x))
                   (equal (mm-pairing (mm-g1-sub (mm-g1-mul a-bar x) b-bar) (mm-g2-bp2))
                          (mm-gt-identity))))
   :hints (("Goal" :in-theory (union-theories
                               (theory 'minimal-theory)
                               '(cd7-pairing-ok pairing-neg-right-to-left
                                 pairing-mul-right-to-left pairing-add-left-collect
                                 curve-g1p-of-add curve-g1p-of-neg curve-g1p-of-mul
                                 curve-g2p-of-bp2 curve-gtp-of-pairing
                                 curve-g1p-booleanp curve-g2p-booleanp curve-gtp-booleanp))))))

;; (b) If W = BP2 * x and ProofVerify's pairing check holds, then A_bar * x = B_bar
;; (nondegeneracy at BP2).
(defthm cd7-pairing-ok-extract
  (implies (and (mm-g1p a-bar) (mm-g1p b-bar) (integerp x)
                (cd7-pairing-ok a-bar b-bar (mm-g2-mul (mm-g2-bp2) x)))
           (equal (mm-g1-mul a-bar x) b-bar))
  :rule-classes nil
  :hints (("Goal" :use (cd7-pairing-ok-as-one-pairing
                        (:instance curve-pairing-nondegenerate
                                   (p (mm-g1-sub (mm-g1-mul a-bar x) b-bar)))
                        (:instance g1-equal-iff-difference (x (mm-g1-mul a-bar x)) (y b-bar)))
           :in-theory (disable cd7-pairing-ok-as-one-pairing))))

;; A x + (A e - A (x + e)) = Identity_G1
(local
 (defthm extracted-sum-is-identity
   (implies (and (mm-g1p a) (integerp x) (integerp e))
            (equal (mm-g1-add (mm-g1-mul a x)
                              (mm-g1-sub (mm-g1-mul a e) (mm-g1-mul a (+ x e))))
                   (mm-g1-identity)))))

(local (in-theory (disable extracted-sum-is-identity)))

;; (b) Conversely: if A * (x + e) = B, then CoreVerify's equation holds for (A, e), B and
;; W = BP2 * x.
(defthm core-equation-of-extracted
  (implies (and (mm-g1p a) (integerp x) (integerp e)
                (equal (mm-g1-mul a (+ x e)) b))
           (equal (mm-gt-mul (mm-pairing a (mm-g2-mul (mm-g2-bp2) x))
                             (mm-pairing (mm-g1-sub (mm-g1-mul a e) b) (mm-g2-bp2)))
                  (mm-gt-identity)))
  :rule-classes nil
  :hints (("Goal" :in-theory (union-theories
                              (theory 'minimal-theory)
                              '(pairing-mul-right-to-left pairing-add-left-collect
                                extracted-sum-is-identity pairing-of-g1-identity
                                curve-g1p-of-add curve-g1p-of-neg curve-g1p-of-mul
                                curve-g2p-of-bp2 curve-gtp-of-pairing
                                curve-g1p-booleanp curve-g2p-booleanp curve-gtp-booleanp)))))

;; CoreSign's signature (A.5.6.2) satisfies CoreVerify's equation: A = B * inverse(SK + e) and
;; W = BP2 * SK, for SK + e != 0 mod r.
(defthm core-equation-of-core-sign
  (implies (and (mm-g1p b) (integerp sk) (integerp e)
                (not (equal (mod (+ sk e) *mm-r*) 0)))
           (let ((a (mm-g1-mul b (mm-inverse (+ sk e)))))
             (equal (mm-gt-mul (mm-pairing a (mm-g2-mul (mm-g2-bp2) sk))
                               (mm-pairing (mm-g1-sub (mm-g1-mul a e) b) (mm-g2-bp2)))
                    (mm-gt-identity))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance core-equation-of-extracted
                                   (a (mm-g1-mul b (mm-inverse (+ sk e)))) (x sk))
                        (:instance g1-smul-zr-inv-smul (p b) (d (+ sk e))))
           :in-theory (enable mm-inverse-is-zr-inv))))
