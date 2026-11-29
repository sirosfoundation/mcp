; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; The group algebra of the curve model (curve/model.lisp, G-1) for the completeness and
; extraction proofs about the pseudocode of the ETSI profile "BBS with Committed Disclosures"
; (TS 119 476-2 Annex A; CD-9, CD-10): the Z_r-module library of ../lib
; (module.lisp, module-normalize.lisp, module-dot.lisp, module-transfer.lisp) instantiated for
; G1 and G2, with its dot product identified with the dot products of the procedures (A.2.2).
; The pairing and GT are in pairing.lisp.
;
; Instances (def-module-theory, lib/module-transfer.lisp; every name M-<rest> of the library
; becomes G1-<rest>, resp. G2-<rest>):
;  - G1: :p mm-g1p :id mm-g1-identity :add mm-g1-add :neg mm-g1-neg :smul mm-g1-mul
;    :inv mm-inverse, with the library's dot product mapped to cd7-recompute-dot and
;    cd7-recompute-dot-acc (cd7/recompute.lisp: the dot of ProofInit, ProofVerifyInit and,
;    through g1-mm-dot-is-dot below, of CoreSign, CoreVerify and compute_commitments);
;  - G2: :p mm-g2p :id mm-g2-identity :add mm-g2-add :neg mm-g2-neg :smul mm-g2-mul
;    :inv mm-inverse (dot product G2-DOT, unused by the procedures).
; Each instance provides
;  - the normalizer: the meta rule G1-LC-META-CORRECT (enabled; theory
;    G1-NORMALIZE-THEORY). It proves (equal X Y) for G1 terms when X - Y is 0 as a linear
;    combination of the atomic points with polynomial coefficients mod r, the atomic points
;    being points (mm-g1p), the atomic scalars integers, and each u cancelled against
;    (mm-inverse u) an integer with u != 0 mod r. It does not use equations in the context;
;  - defthm-m-lincomb with :instance g1: X = Y from equations Ui = Vi with
;    X - Y = sum (Ui - Vi) Ki (lib/module-transfer.lisp);
;  - the rewrite rules G1-ALGEBRA-RULES (the constraints as G1-BRIDGE-*, disabled, and their
;    consequences G1-ADD-ID-LEFT, G1-NEG-NEG, G1-SMUL-ZERO, G1-SMUL-MOD, ..., enabled);
;    (in-theory (disable g1-algebra-rules)) leaves the terms to the normalizer;
;  - the library's theorems under the prefix, among them G1-SOLVE-SMUL (P d = Q ==>
;    P = Q zr-inv(d)), G1-EQUAL-IFF-DIFFERENCE (disabled), G1-SMUL-INJECTIVE-POINT, and for
;    dot: G1-DOT-ACC-IS-ADD, G1-DOT-WHEN-CONSP, G1-DOT-OF-CONS, G1-P-OF-M-DOT,
;    G1-DOT-OF-RESPONSES (dot(P, responses(t, x, c)) = dot(P, t) + dot(P, x) c),
;    G1-DOT-OF-SCALARS-ADD, G1-DOT-OF-POINTS-SCALE, G1-DOT-OF-APPEND, and the disclosure split
;    G1-DOT-SPLIT, G1-DOT-SPLIT-VALID-INDEXES, G1-DOT-SPLIT-DISCLOSED (rule-classes nil).
;    def-module-theory disables cd7-recompute-dot and cd7-recompute-dot-acc (the rules above
;    replace their definitions).
;
; This book also proves:
;  - mm-inverse-is-zr-inv (disabled): inverse(s) (mm/group.lisp) is the library's zr-inv, so
;    the library's zr-inv lemmas apply to it;
;  - the dot products of mm/core.lisp are the instance's: g1-mm-dot-is-dot,
;    g1-mm-dot-acc-is-dot-acc, g1-mm-bbs12-sum-is-dot-acc (enabled: mm-dot, mm-dot-acc and
;    mm-bbs12-sum are rewritten to cd7-recompute-dot(-acc), so CoreVerify's B and ProofInit's
;    B are the same term);
;  - vector facts: cd7-responses-is-m-responses (enabled: ProofFinalize's response loop is
;    the library's m-responses), len-of-m-responses, nth-of-m-responses,
;    g1-p-listp-is-mm-in-g1, mm-in-g1-of-mm-select, integer-listp-of-mm-select,
;    m-index-listp-of-mm-complement, m-index-listp-when-mm-valid-indexes-loop,
;    integer-listp-when-mm-valid-scalars, mod-of-mm-canonical-scalar, the length and
;    integrality of m_tildes = random_scalars[5..U+4], and
;    subsetp-of-commitment-indexes-and-complement (C_idx ⊆ complement(D_idx, L));
;  - the demonstration on the model's procedures (rule-classes nil, for :use): Recompute
;    (ProofVerifyInit, cd7/recompute.lisp) on the proof tuple of ProofFinalize
;    (cd7-finalize-tuple, cd7/prover.lisp) returns ProofInit's T1, T2 and C_tildes
;    (cd7-proof-init-body), for symbolic inputs, with the indexes of CoreProofGen
;    (undisclosed = complement(disclosed, L)), the messages split by select, and the
;    commitments of compute_commitments' loop:
;      g1-recompute-t1-of-proof-init, g1-recompute-t2-of-proof-init,
;      g1-recompute-c-tildes-of-proof-init, and all three: g1-recompute-of-proof-init.

(in-package "ETSI-CD")

(include-book "../lib/module-transfer")
(include-book "../cd7/prover")
(include-book "../cd7/indexes")
(include-book "../mm/core")
(include-book "../mm/interface")

;; ---------------------------------------------------------------------------------------------
;; inverse(s) (A.2.7)

;; mm-inverse (mm/group.lisp) and zr-inv (lib/module.lisp) have the same body. Disabled: the
;; normalizer of the instances cancels (mm-inverse u) against u, so mm-inverse must stay.
(defthm mm-inverse-is-zr-inv
  (equal (mm-inverse s) (zr-inv s))
  :hints (("Goal" :in-theory (enable mm-inverse zr-inv))))

(in-theory (disable mm-inverse-is-zr-inv))

;; ---------------------------------------------------------------------------------------------
;; G1 (A.2.5, A.2.7): the library for the model's G1, with A.2.2 dot as the procedures
;; compute it (cd7-def-recompute's body, cd7/recompute.lisp)

(def-module-theory g1
  :p mm-g1p :id mm-g1-identity :add mm-g1-add :neg mm-g1-neg :smul mm-g1-mul
  :inv mm-inverse
  :inv-hints (("Goal" :in-theory (enable mm-inverse-is-zr-inv)))
  :fns ((m-dot cd7-recompute-dot) (m-dot-acc cd7-recompute-dot-acc))
  :constraint-thms ((:p-booleanp curve-g1p-booleanp)
                    (:p-of-id curve-g1p-of-identity)
                    (:p-of-add curve-g1p-of-add)
                    (:p-of-neg curve-g1p-of-neg)
                    (:p-of-smul curve-g1p-of-mul)
                    (:smul-mod curve-g1-mul-mod)
                    (:add-assoc curve-g1-add-assoc)
                    (:add-comm curve-g1-add-comm)
                    (:add-id-right curve-g1-add-identity)
                    (:add-neg-right curve-g1-add-neg)
                    (:smul-add-points curve-g1-mul-add-point)
                    (:smul-add-scalars curve-g1-mul-add-scalar)
                    (:smul-smul curve-g1-mul-mul)
                    (:smul-one curve-g1-mul-1)
                    (:prime-order curve-g1-prime-order)))

;; ---------------------------------------------------------------------------------------------
;; G2 (A.2.5, A.2.7): the library for the model's G2 (W * k, BP2 * SK)

(def-module-theory g2
  :p mm-g2p :id mm-g2-identity :add mm-g2-add :neg mm-g2-neg :smul mm-g2-mul
  :inv mm-inverse
  :inv-hints (("Goal" :in-theory (enable mm-inverse-is-zr-inv)))
  :constraint-thms ((:p-booleanp curve-g2p-booleanp)
                    (:p-of-id curve-g2p-of-identity)
                    (:p-of-add curve-g2p-of-add)
                    (:p-of-neg curve-g2p-of-neg)
                    (:p-of-smul curve-g2p-of-mul)
                    (:smul-mod curve-g2-mul-mod)
                    (:add-assoc curve-g2-add-assoc)
                    (:add-comm curve-g2-add-comm)
                    (:add-id-right curve-g2-add-identity)
                    (:add-neg-right curve-g2-add-neg)
                    (:smul-add-points curve-g2-mul-add-point)
                    (:smul-add-scalars curve-g2-mul-add-scalar)
                    (:smul-smul curve-g2-mul-mul)
                    (:smul-one curve-g2-mul-1)
                    (:prime-order curve-g2-prime-order)))

;; ---------------------------------------------------------------------------------------------
;; A.2.2 dot of mm/core.lisp (CoreSign, CoreVerify) and BBS-12's sum: the same bodies as
;; cd7-recompute-dot(-acc). Enabled, so that every dot product of the model is the instance's.

(defthm g1-mm-dot-acc-is-dot-acc
  (equal (mm-dot-acc acc ps xs)
         (cd7-recompute-dot-acc acc ps xs))
  :hints (("Goal" :in-theory (e/d (cd7-recompute-dot-acc) (mm-dot-acc-is-bbs12-sum)))))

(defthm g1-mm-bbs12-sum-is-dot-acc
  (equal (mm-bbs12-sum acc ps xs)
         (cd7-recompute-dot-acc acc ps xs))
  :hints (("Goal" :use (mm-dot-acc-is-bbs12-sum g1-mm-dot-acc-is-dot-acc)
           :in-theory nil)))

(defthm g1-mm-dot-is-dot
  (equal (mm-dot ps xs)
         (cd7-recompute-dot ps xs))
  :hints (("Goal" :in-theory '(mm-dot cd7-recompute-dot)
           :use (:instance g1-mm-dot-acc-is-dot-acc
                           (acc (mm-g1-mul (car ps) (car xs))) (ps (cdr ps)) (xs (cdr xs))))))

;; ---------------------------------------------------------------------------------------------
;; Scalars and vectors

;; A.6.1.4 valid_scalars: a vector of integers.
(defthm integer-listp-when-mm-valid-scalars
  (implies (and (mm-valid-scalars x)
                (true-listp x))
           (integer-listp x)))

;; A.6.1.4 canonical_scalar(x): 0 <= x < r, so x mod r = x.
(encapsulate
  ()
  (local (include-book "kestrel/arithmetic-light/mod" :dir :system))

  (defthm mod-of-mm-canonical-scalar
    (implies (mm-canonical-scalar x)
             (equal (mod x *mm-r*) x))))

;; ProofFinalize's response loops (cd7-responses, cd7/prover.lisp) are the library's
;; m-responses (lib/module-dot.lisp).
(defthm cd7-responses-is-m-responses
  (equal (cd7-responses tildes xs c)
         (m-responses tildes xs c)))

(defthm len-of-m-responses
  (equal (len (m-responses tildes xs c))
         (len xs)))

(defthm nth-of-m-responses
  (implies (and (natp k)
                (< k (len xs)))
           (equal (nth k (m-responses tildes xs c))
                  (mod (+ (nth k tildes) (* (nth k xs) c)) *m-r*))))

;; The instance's list of points is in_g1's (mm/core.lisp).
(defthm g1-p-listp-is-mm-in-g1
  (equal (g1-p-listp ps)
         (mm-in-g1 ps)))

(defthm mm-g1p-of-nth-when-mm-in-g1
  (implies (and (mm-in-g1 h)
                (natp k)
                (< k (len h)))
           (mm-g1p (nth k h))))

(encapsulate
  ()
  (local (include-book "kestrel/typed-lists-light/integer-listp" :dir :system))

  (defthm integerp-of-nth-when-integer-listp
    (implies (and (integer-listp m)
                  (natp k)
                  (< k (len m)))
             (integerp (nth k m)))
    :hints (("Goal" :use (:instance acl2::integerp-of-nth-when-integer-listp-cheap
                                    (acl2::x m) (acl2::n k))))))

(defthm m-index-listp-when-mm-valid-indexes-loop
  (implies (mm-valid-indexes-loop i l)
           (m-index-listp i l)))

(defthm m-index-listp-member
  (implies (and (m-index-listp u l)
                (member-equal x u))
           (and (natp x) (< x l)))
  :rule-classes ((:forward-chaining :trigger-terms ((member-equal x u)))))

;; A.6.1.4 valid_indexes(I, L): Length(I) <= L.
(defthm mm-valid-indexes-loop-len-bound
  (implies (and (mm-valid-indexes-loop i l)
                (natp l))
           (<= (len i) l))
  :rule-classes :linear
  :hints (("Goal" :cases ((consp i))
           :use (:instance mm-valid-indexes-loop-len (idx i)))))

(defthm m-index-listp-of-mm-complement-loop
  (implies (natp l)
           (m-index-listp (mm-complement-loop x l d) l)))

(defthm m-index-listp-of-mm-complement
  (implies (natp l)
           (m-index-listp (mm-complement d l) l)))

(defthm mm-in-g1-of-mm-select
  (implies (and (mm-in-g1 h)
                (m-index-listp i (len h)))
           (mm-in-g1 (mm-select h i))))

(defthm integer-listp-of-mm-select
  (implies (and (integer-listp m)
                (m-index-listp i (len m)))
           (integer-listp (mm-select m i))))

;; m_tildes = random_scalars[5..U+4] (A.5.7.2, A.5.7.3).
(encapsulate
  ()
  (local (include-book "arithmetic/top-with-meta" :dir :system))
  (local (include-book "std/lists/take" :dir :system))
  (local (include-book "std/lists/nthcdr" :dir :system))
  (local (include-book "kestrel/typed-lists-light/integer-listp" :dir :system))

  (defthm len-of-mm-slice-tildes
    (implies (natp u)
             (equal (len (mm-slice x 5 (+ 4 u))) u))
    :hints (("Goal" :in-theory (enable mm-slice))))

  (defthm integer-listp-of-mm-slice-tildes
    (implies (and (integer-listp x)
                  (natp u)
                  (<= (+ 5 u) (len x)))
             (integer-listp (mm-slice x 5 (+ 4 u))))
    :hints (("Goal" :in-theory (enable mm-slice)))))

(defthm mm-compute-commitments-loop-not-abort
  (not (equal (mm-compute-commitments-loop scalars rands y0 y1) :abort)))

(local
 (defthm intersectp-equal-of-cdr
   (implies (intersectp-equal a (cdr b))
            (intersectp-equal a b))))

;; A.5.3.1.1: committed indexes are undisclosed, C_idx ⊆ J = complement(D_idx, L).
(defthm subsetp-of-commitment-indexes-and-complement
  (implies (and (mm-valid-indexes-loop ci l)
                (mm-disjoint d ci)
                (natp l))
           (subsetp-equal ci (mm-complement d l)))
  :hints (("Goal" :induct (len ci) :in-theory (disable mm-complement))
          ("Subgoal *1/1" :use ((:instance cd7-committed-are-undisclosed
                                           (x (car ci)) (commitment-indexes ci)
                                           (disclosed-indexes d)))
           :in-theory (disable cd7-committed-are-undisclosed mm-complement))))

;; =============================================================================================
;; Demonstration: Recompute (ProofVerifyInit, A.5.7.4) on ProofFinalize's proof tuple (A.5.7.3)
;; returns ProofInit's T1, T2 and C_tildes (A.5.7.2)
;;
;; init-res = cd7-proof-init-body(...) is ProofInit after its validation, (A_bar, B_bar, D, T1,
;; T2, domain, C_tildes); proof = cd7-finalize-tuple(init-res, c, e, ...) is the proof tuple
;; ProofFinalize serializes, with the same e and random_scalars; cd7-recompute(...) is
;; ProofVerifyInit's (T1, T2, C_tildes) on that tuple. The challenge c is any integer.
;; =============================================================================================

;; ---------------------------------------------------------------------------------------------
;; T1

;; With B_bar = D r1 - A_bar e, e_hat = e~ + e c and r1_hat = r1~ - r1 c (mod r):
;;   B_bar c + A_bar e_hat + D r1_hat = A_bar e~ + D r1~.
(defthm g1-t1-identity
  (implies (and (mm-g1p a-bar) (mm-g1p d)
                (integerp c) (integerp e) (integerp r1) (integerp e~) (integerp r1~))
           (equal (mm-g1-add (mm-g1-add (mm-g1-mul (mm-g1-add (mm-g1-mul d r1)
                                                              (mm-g1-neg (mm-g1-mul a-bar e)))
                                                   c)
                                        (mm-g1-mul a-bar (mod (+ e~ (* e c)) *mm-r*)))
                             (mm-g1-mul d (mod (- r1~ (* r1 c)) *mm-r*)))
                  (mm-g1-add (mm-g1-mul a-bar e~) (mm-g1-mul d r1~))))
  :rule-classes nil)

(defthm g1-recompute-t1-of-proof-init
  (let* ((init-res (cd7-proof-init-body p1 q1 msg-generators domain messages
                                        undisclosed-indexes commitment-indexes a e
                                        random-scalars s-tildes commitment-gens))
         (proof (cd7-finalize-tuple init-res c e random-scalars undisclosed-messages
                                    commitments commitment-rands s-tildes)))
    (implies (and (not (mm-failp init-res))
                  (integerp c) (integerp e)
                  (integerp (nth 0 random-scalars))
                  (integerp (nth 2 random-scalars))
                  (integerp (nth 3 random-scalars)))
             (equal (car (cd7-recompute p1 q1 msg-generators y0 y1 domain disclosed-messages
                                        disclosed-indexes commitment-indexes proof))
                    (nth 3 init-res))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance g1-t1-identity
                                   (a-bar (mm-g1-mul a (mod (* (nth 0 random-scalars)
                                                               (nth 1 random-scalars))
                                                            *mm-r*)))
                                   (d (mm-g1-mul (mm-g1-add (mm-g1-add p1 (mm-g1-mul q1 domain))
                                                            (cd7-recompute-dot msg-generators
                                                                               messages))
                                                 (nth 1 random-scalars)))
                                   (r1 (nth 0 random-scalars))
                                   (e~ (nth 2 random-scalars))
                                   (r1~ (nth 3 random-scalars))))
           :in-theory (disable g1-lc-meta-correct g1-algebra-rules))))

;; ---------------------------------------------------------------------------------------------
;; T2

;; With B = X + H_dot, H_dot = P + Q (the disclosure split), D = B r2, Bv = X + P,
;; r3_hat = r3~ - r2^-1 c (mod r) and dot(H_U, m_hats) = M~ + Q c (the responses):
;;   Bv c + D r3_hat + (M~ + Q c) = D r3~ + M~.
(defthm g1-t2-identity
  (implies (and (mm-g1p x) (mm-g1p p) (mm-g1p q) (mm-g1p mt)
                (integerp c) (integerp r2) (integerp r3~)
                (not (equal (mod r2 *mm-r*) 0))
                (equal hd (mm-g1-add p q)))
           (equal (mm-g1-add (mm-g1-add (mm-g1-mul (mm-g1-add x p) c)
                                        (mm-g1-mul (mm-g1-mul (mm-g1-add x hd) r2)
                                                   (mod (- r3~ (* (mm-inverse r2) c))
                                                        *mm-r*)))
                             (mm-g1-add mt (mm-g1-mul q c)))
                  (mm-g1-add (mm-g1-mul (mm-g1-mul (mm-g1-add x hd) r2) r3~) mt)))
  :rule-classes nil)

;; The indexes of CoreProofGen: undisclosed_indexes = complement(disclosed_indexes, L),
;; undisclosed_messages = select(messages, undisclosed_indexes), disclosed messages
;; select(messages, disclosed_indexes).
(defthm g1-recompute-t2-of-proof-init
  (let* ((undisclosed-indexes (mm-complement disclosed-indexes l))
         (init-res (cd7-proof-init-body p1 q1 msg-generators domain messages
                                        undisclosed-indexes commitment-indexes a e
                                        random-scalars s-tildes commitment-gens))
         (proof (cd7-finalize-tuple init-res c e random-scalars
                                    (mm-select messages undisclosed-indexes)
                                    commitments commitment-rands s-tildes)))
    (implies (and (not (mm-failp init-res))
                  (natp l)
                  (equal (len msg-generators) l)
                  (equal (len messages) l)
                  (mm-in-g1 msg-generators)
                  (integer-listp messages)
                  (mm-valid-indexes-loop disclosed-indexes l)
                  (integer-listp random-scalars)
                  (<= (+ 5 (len undisclosed-indexes)) (len random-scalars))
                  (integerp c)
                  (not (equal (mod (nth 1 random-scalars) *mm-r*) 0)))
             (equal (nth 1 (cd7-recompute p1 q1 msg-generators y0 y1 domain
                                          (mm-select messages disclosed-indexes)
                                          disclosed-indexes commitment-indexes proof))
                    (nth 4 init-res))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance g1-t2-identity
                                   (x (mm-g1-add p1 (mm-g1-mul q1 domain)))
                                   (p (cd7-recompute-dot
                                       (mm-select msg-generators disclosed-indexes)
                                       (mm-select messages disclosed-indexes)))
                                   (q (cd7-recompute-dot
                                       (mm-select msg-generators
                                                  (mm-complement disclosed-indexes l))
                                       (mm-select messages
                                                  (mm-complement disclosed-indexes l))))
                                   (mt (cd7-recompute-dot
                                        (mm-select msg-generators
                                                   (mm-complement disclosed-indexes l))
                                        (mm-slice random-scalars 5
                                                  (+ 4 (len (mm-complement disclosed-indexes
                                                                           l))))))
                                   (hd (cd7-recompute-dot msg-generators messages))
                                   (r2 (nth 1 random-scalars))
                                   (r3~ (nth 4 random-scalars)))
                        (:instance g1-dot-split (h msg-generators) (m messages)
                                   (d disclosed-indexes)))
           :in-theory (disable g1-lc-meta-correct g1-algebra-rules mm-complement mm-select
                               mm-slice cd7-recompute-c-tildes cd7-proof-init-c-tildes
                               m-responses))))

;; ---------------------------------------------------------------------------------------------
;; C_tildes

;; One commitment: with m_hat = m~ + m c, s_hat = s~ + s c (mod r) and C = Y0 m + Y1 s,
;;   Y0 m_hat + Y1 s_hat - C c = Y0 m~ + Y1 s~.
(defthm g1-c-tilde-identity
  (implies (and (mm-g1p y0) (mm-g1p y1)
                (integerp m~) (integerp m) (integerp s~) (integerp s) (integerp c))
           (equal (mm-g1-add (mm-g1-add (mm-g1-mul y0 (mod (+ m~ (* m c)) *m-r*))
                                        (mm-g1-mul y1 (mod (+ s~ (* s c)) *m-r*)))
                             (mm-g1-neg (mm-g1-mul (mm-g1-add (mm-g1-mul y0 m)
                                                              (mm-g1-mul y1 s))
                                                   c)))
                  (mm-g1-add (mm-g1-mul y0 m~) (mm-g1-mul y1 s~))))
  :rule-classes nil)

;; The induction of the commitment loops.
(defun g1-c-tildes-induct (ci s-tildes rands)
  (if (endp ci)
      (list s-tildes rands)
    (g1-c-tildes-induct (cdr ci) (cdr s-tildes) (cdr rands))))

;; The commitment loops of ProofVerifyInit and ProofInit (A.5.7.4, A.5.7.2) agree on the
;; commitments of compute_commitments' loop (A.6.1.1) and the responses of ProofFinalize
;; (A.5.7.3): for undisclosed indexes U ⊇ C_idx, m_hats = responses(m~, select(messages, U), c)
;; and s_hats = responses(s~, rands, c).
(defthm g1-c-tildes-of-responses
  (implies (and (mm-g1p y0) (mm-g1p y1) (integerp c)
                (subsetp-equal ci u)
                (integer-listp messages)
                (m-index-listp u (len messages))
                (integer-listp m-tildes)
                (<= (len u) (len m-tildes))
                (integer-listp s-tildes) (integer-listp rands)
                (<= (len ci) (len s-tildes))
                (<= (len ci) (len rands))
                (not (mm-failp (mm-compute-commitments-loop (mm-select messages ci) rands
                                                            y0 y1))))
           (equal (cd7-recompute-c-tildes
                   ci
                   (mm-compute-commitments-loop (mm-select messages ci) rands y0 y1)
                   (m-responses s-tildes rands c)
                   u
                   (m-responses m-tildes (mm-select messages u) c)
                   c y0 y1)
                  (cd7-proof-init-c-tildes ci s-tildes u m-tildes y0 y1)))
  :hints (("Goal" :induct (g1-c-tildes-induct ci s-tildes rands)
           :in-theory (disable g1-lc-meta-correct g1-algebra-rules))
          ("Subgoal *1/2"
           :use ((:instance g1-c-tilde-identity
                            (m~ (nth (cd7-position u (car ci)) m-tildes))
                            (m (nth (car ci) messages))
                            (s~ (car s-tildes))
                            (s (car rands)))))))

;; The commitments are those of compute_commitments' loop with ProofInit's (Y_0, Y_1) =
;; commitment_gens, on select(messages, commitment_indexes) and commitment_rands.
(defthm g1-recompute-c-tildes-of-proof-init
  (let* ((undisclosed-indexes (mm-complement disclosed-indexes l))
         (init-res (cd7-proof-init-body p1 q1 msg-generators domain messages
                                        undisclosed-indexes commitment-indexes a e
                                        random-scalars s-tildes commitment-gens))
         (y0 (nth 0 commitment-gens))
         (y1 (nth 1 commitment-gens))
         (commitments (mm-compute-commitments-loop (mm-select messages commitment-indexes)
                                                   commitment-rands y0 y1))
         (proof (cd7-finalize-tuple init-res c e random-scalars
                                    (mm-select messages undisclosed-indexes)
                                    commitments commitment-rands s-tildes)))
    (implies (and (not (mm-failp init-res))
                  (not (mm-failp commitments))
                  (natp l)
                  (equal (len messages) l)
                  (mm-g1p y0) (mm-g1p y1)
                  (integer-listp messages)
                  (mm-valid-indexes-loop disclosed-indexes l)
                  (mm-valid-indexes-loop commitment-indexes l)
                  (mm-disjoint disclosed-indexes commitment-indexes)
                  (integer-listp random-scalars)
                  (<= (+ 5 (len undisclosed-indexes)) (len random-scalars))
                  (integer-listp s-tildes)
                  (integer-listp commitment-rands)
                  (<= (len commitment-indexes) (len s-tildes))
                  (<= (len commitment-indexes) (len commitment-rands))
                  (integerp c))
             (equal (nth 2 (cd7-recompute p1 q1 msg-generators y0 y1 domain
                                          (mm-select messages disclosed-indexes)
                                          disclosed-indexes commitment-indexes proof))
                    (nth 6 init-res))))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable g1-lc-meta-correct g1-algebra-rules mm-complement
                                      mm-select mm-slice cd7-recompute-c-tildes
                                      cd7-proof-init-c-tildes m-responses
                                      mm-compute-commitments-loop mm-disjoint))))

;; ---------------------------------------------------------------------------------------------
;; T1, T2 and C_tildes together

(local
 (defthm list-of-3-parts
   (implies (and (true-listp x) (equal (len x) 3))
            (equal (list (car x) (nth 1 x) (nth 2 x)) x))
   :rule-classes nil
   :hints (("Goal" :expand ((nth 1 x) (nth 2 x) (len x) (len (cdr x)) (len (cddr x)))))))

(defthm g1-recompute-of-proof-init
  (let* ((undisclosed-indexes (mm-complement disclosed-indexes l))
         (init-res (cd7-proof-init-body p1 q1 msg-generators domain messages
                                        undisclosed-indexes commitment-indexes a e
                                        random-scalars s-tildes commitment-gens))
         (y0 (nth 0 commitment-gens))
         (y1 (nth 1 commitment-gens))
         (commitments (mm-compute-commitments-loop (mm-select messages commitment-indexes)
                                                   commitment-rands y0 y1))
         (proof (cd7-finalize-tuple init-res c e random-scalars
                                    (mm-select messages undisclosed-indexes)
                                    commitments commitment-rands s-tildes)))
    (implies (and (not (mm-failp init-res))
                  (not (mm-failp commitments))
                  (natp l)
                  (equal (len msg-generators) l)
                  (equal (len messages) l)
                  (mm-in-g1 msg-generators)
                  (mm-g1p y0) (mm-g1p y1)
                  (integer-listp messages)
                  (mm-valid-indexes-loop disclosed-indexes l)
                  (mm-valid-indexes-loop commitment-indexes l)
                  (mm-disjoint disclosed-indexes commitment-indexes)
                  (integer-listp random-scalars)
                  (<= (+ 5 (len undisclosed-indexes)) (len random-scalars))
                  (not (equal (mod (nth 1 random-scalars) *mm-r*) 0))
                  (integer-listp s-tildes)
                  (integer-listp commitment-rands)
                  (<= (len commitment-indexes) (len s-tildes))
                  (<= (len commitment-indexes) (len commitment-rands))
                  (integerp c)
                  (integerp e))
             (equal (cd7-recompute p1 q1 msg-generators y0 y1 domain
                                   (mm-select messages disclosed-indexes)
                                   disclosed-indexes commitment-indexes proof)
                    (list (nth 3 init-res) (nth 4 init-res) (nth 6 init-res)))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance g1-recompute-t1-of-proof-init
                            (undisclosed-indexes (mm-complement disclosed-indexes l))
                            (y0 (nth 0 commitment-gens)) (y1 (nth 1 commitment-gens))
                            (disclosed-messages (mm-select messages disclosed-indexes))
                            (undisclosed-messages
                             (mm-select messages (mm-complement disclosed-indexes l)))
                            (commitments (mm-compute-commitments-loop
                                          (mm-select messages commitment-indexes)
                                          commitment-rands (nth 0 commitment-gens)
                                          (nth 1 commitment-gens))))
                 (:instance g1-recompute-t2-of-proof-init
                            (y0 (nth 0 commitment-gens)) (y1 (nth 1 commitment-gens))
                            (commitments (mm-compute-commitments-loop
                                          (mm-select messages commitment-indexes)
                                          commitment-rands (nth 0 commitment-gens)
                                          (nth 1 commitment-gens))))
                 g1-recompute-c-tildes-of-proof-init
                 (:instance list-of-3-parts
                            (x (cd7-recompute
                                p1 q1 msg-generators (nth 0 commitment-gens)
                                (nth 1 commitment-gens) domain
                                (mm-select messages disclosed-indexes)
                                disclosed-indexes commitment-indexes
                                (cd7-finalize-tuple
                                 (cd7-proof-init-body p1 q1 msg-generators domain messages
                                                      (mm-complement disclosed-indexes l)
                                                      commitment-indexes a e
                                                      random-scalars s-tildes
                                                      commitment-gens)
                                 c e random-scalars
                                 (mm-select messages (mm-complement disclosed-indexes l))
                                 (mm-compute-commitments-loop
                                  (mm-select messages commitment-indexes)
                                  commitment-rands (nth 0 commitment-gens)
                                  (nth 1 commitment-gens))
                                 commitment-rands s-tildes)))))
           :in-theory (disable cd7-recompute cd7-finalize-tuple cd7-proof-init-body
                               g1-lc-meta-correct g1-algebra-rules mm-complement
                               mm-select mm-compute-commitments-loop))))
