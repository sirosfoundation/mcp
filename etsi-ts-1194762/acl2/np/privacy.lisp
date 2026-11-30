; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; NP-2: privacy of the ETSI profile "BBS with Committed Disclosures" (TS 119 476-2 Annex A)
; on the pseudocode, as a bijection, without a probability library.
;
; The plain-language statement (NP-2), in short: for a fixed challenge, the proof
; tuple that ProofInit (A.5.7.2) and ProofFinalize (A.5.7.3) compute, wired as CoreProofGen
; (A.5.6.4) wires them, is a bijective image of the randomness the pseudocode accepts onto a set
; S of tuples defined from x, the challenge, the commitments and the number U of undisclosed
; messages only (no witness value); for CoreProofGen's outputs with x = dlog2(W) (NP-9); and
; compute_commitments(m, .) (A.6.1.1) is a bijection from the openings it accepts onto the
; vectors of points of G1 other than the identity, for every m. On paper (not mechanized):
; uniform randomness on the accepted set is mapped to the uniform distribution on S, which does
; not depend on the witness (given the commitments, the proof tuple's distribution depends on
; no witness value, including through the rejections of zero responses and identity points), and
; uniform openings to uniform commitment vectors.
;
; Definitions (the statement):
;  - Phi  np2-proof-tuple: CoreProofGen's "// Proof Generation" with the challenge given;
;  - U    np2-accepted-p: the randomness (random_scalars, s_tildes) on which neither ProofInit
;         nor ProofFinalize fails;
;  - S    np2-transcript-p: the proof tuples proof_to_octets accepts with B_bar = A_bar * x,
;         U m_hats, the given commitments and challenge;
;  - psi  np2-psi (with np2-unmask): r2 = dlog1(D) / dlog1(B), r1 = dlog1(A_bar) /
;         (dlog1(A) r2), the masks = the responses minus the witness terms;
;  - np2-bijection-at: Phi maps U into S with psi(Phi(u)) = u, and psi maps S into U with
;         Phi(psi(t)) = t, at one point each (the theorems quantify the point);
;  - np2-commitment-vector-p, np2-openings: the commitments' S_C and inverse.
; Theorems:
;  - np2-privacy: for a witness with A a point of G1 and A (x + e) = B, if U is not empty for
;    some challenge, the bijection for every challenge;
;  - np2-core-proof-gen: whenever CoreProofGen returns a proof, its randomness is in U at its
;    challenge, its proof parses to Phi there, and the bijection holds for every challenge,
;    with x = dlog2(octets_to_pubkey(PK)) (NP-9: np9-provenance);
;  - np2-commitments: the commitments' bijection.
; The proof uses the curve model's constraints including G-1's cyclic extension (mm-g1-gen,
; dlog1, dlog2: curve-g1-cyclic, curve-dlog1-range, curve-dlog2-range), the Z_r-module
; normalizer of curve/algebra.lisp, and no other curve fact. The lemmas are local:
;  - dlog1 is the discrete logarithm mod r (np2-dlog1-of-gen-mul, np2-dlog1-of-mul,
;    np2-dlog1-equal-0); psi recovers r1, r2 (np2-recover-r1, np2-recover-r2) and the masks
;    (np2-msub-of-madd, np2-madd-of-msub, np2-unmask-of-responses, np2-responses-of-unmask);
;  - Phi's formula np2-formula (the tuple of cd7-proof-init-body and cd7-finalize-tuple) and
;    psi invert each other (np2-psi-of-formula, np2-formula-of-psi; B_bar = A_bar x:
;    np2-b-bar-generic);
;  - Phi is INVALID or the formula once the checks that read no randomness pass
;    (np2-proof-tuple-normal-form, with np2-static-ok and np2-rand-ok), and those checks pass
;    when some randomness is accepted (np2-static-ok-when-accepted; B != Identity_G1 by
;    np9-proof-init-b);
;  - the two directions (np2-direction-a, np2-direction-b) and CoreProofGen's link
;    (np2-core-proof-gen-link).

(in-package "ETSI-CD")

(include-book "provenance")

;; =============================================================================================
;; The statement
;; =============================================================================================

;; ---------------------------------------------------------------------------------------------
;; Phi, U, S

;; Phi: CoreProofGen's "// Proof Generation" (A.5.6.4) after its sampling, with CHALLENGE in
;; place of ProofChallengeCalculate's (the honest verifier's challenge): undisclosed_indexes =
;; complement(disclosed_indexes, L), undisclosed_messages = select(messages,
;; undisclosed_indexes), init_res = ProofInit(PK, (A, e), generators, random_scalars, header,
;; messages, undisclosed_indexes, commitment_indexes, s_tildes, api_id), proof =
;; ProofFinalize(init_res, challenge, e, random_scalars, undisclosed_messages, commitments,
;; commitment_rands, s_tildes); returns octets_to_proof(proof), or the failure.
(defun np2-proof-tuple (pk a e generators header messages disclosed-indexes commitment-indexes
                           api-id commitments commitment-rands challenge random-scalars
                           s-tildes)
  (let* ((l (len messages))
         (undisclosed-indexes (mm-complement disclosed-indexes l))
         (undisclosed-messages (mm-select messages undisclosed-indexes))
         (init-res (cd7-proof-init pk (list a e) generators random-scalars header messages
                                   undisclosed-indexes commitment-indexes s-tildes api-id)))
    (if (mm-failp init-res)
        init-res
      (let ((proof (cd7-proof-finalize init-res challenge e random-scalars
                                       undisclosed-messages commitments commitment-rands
                                       s-tildes)))
        (if (eq proof :invalid)
            :invalid
          (octets-to-proof proof))))))

;; U: (random_scalars, s_tildes), two vectors (true lists, as calculate_random_scalars,
;; A.6.2.1, returns them), on which neither ProofInit nor ProofFinalize fails. ProofInit's
;; validation restricts them to U + 5 and N scalars in [0, r-1] with r1, r2 != 0; its identity
;; check and proof_to_octets' checks reject the rest.
(defun np2-accepted-p (pk a e generators header messages disclosed-indexes commitment-indexes
                          api-id commitments commitment-rands challenge random-scalars
                          s-tildes)
  (and (true-listp random-scalars)
       (true-listp s-tildes)
       (not (mm-failp (np2-proof-tuple pk a e generators header messages disclosed-indexes
                                       commitment-indexes api-id commitments
                                       commitment-rands challenge random-scalars
                                       s-tildes)))))

;; S: the proof tuples proof_to_octets accepts (valid-proof-tuple, A.6.2.4.5: A_bar, B_bar, D
;; and the commitments points of G1 other than Identity_G1, every scalar in [1, r-1], N and
;; the lengths) with B_bar = A_bar * x, U m_hats, the commitments COMMITMENTS and the challenge
;; CHALLENGE. No witness value occurs.
(defun np2-transcript-p (tuple x challenge commitments u)
  (and (valid-proof-tuple tuple)
       (equal (nth 1 tuple) (mm-g1-mul (nth 0 tuple) x))
       (equal (len (nth 6 tuple)) u)
       (equal (nth 8 tuple) commitments)
       (equal (nth 10 tuple) challenge)))

;; ---------------------------------------------------------------------------------------------
;; psi

;; The masks of responses: (hats[k] - xs[k] c) mod r, for k < Length(xs) (the inverse of
;; ProofFinalize's loops "tildes[k] + xs[k] * challenge", cd7-responses).
(defun np2-unmask (hats xs c)
  (if (endp xs)
      nil
    (cons (mod (- (car hats) (* (car xs) c)) *mm-r*)
          (np2-unmask (cdr hats) (cdr xs) c))))

;; psi: the randomness (random_scalars, s_tildes) that gives TUPLE, for the witness (A, e, B,
;; the undisclosed messages, the openings) and the challenge. D = B r2 and A_bar = A (r1 r2)
;; give r2 = dlog1(D) / dlog1(B) and r1 = dlog1(A_bar) / (dlog1(A) r2) (G-1's cyclic
;; extension); the masks are the responses minus the witness terms.
(defun np2-psi (tuple a b e undisclosed-messages commitment-rands challenge)
  (let* ((a-bar (nth 0 tuple))
         (d (nth 2 tuple))
         (e-hat (nth 3 tuple))
         (r1-hat (nth 4 tuple))
         (r3-hat (nth 5 tuple))
         (m-hats (nth 6 tuple))
         (s-hats (nth 9 tuple))
         (r2 (mod (* (dlog1 d) (mm-inverse (dlog1 b))) *mm-r*))
         (r1 (mod (* (dlog1 a-bar) (mm-inverse (dlog1 a)) (mm-inverse r2)) *mm-r*)))
    (list (list* r1
                 r2
                 (mod (- e-hat (* e challenge)) *mm-r*)                    ; e~
                 (mod (+ r1-hat (* r1 challenge)) *mm-r*)                  ; r1~
                 (mod (+ r3-hat (* (mm-inverse r2) challenge)) *mm-r*)     ; r3~
                 (np2-unmask m-hats undisclosed-messages challenge))       ; m~
          (np2-unmask s-hats commitment-rands challenge))))                ; s~

;; ---------------------------------------------------------------------------------------------
;; The bijection, at one point each: CHALLENGE, a candidate randomness (RS, ST), a candidate
;; transcript TUPLE. A theorem that concludes it with CHALLENGE, RS, ST, TUPLE free states it
;; for all of them:
;;   (a) Phi maps U into S, and psi(Phi(u)) = u on U (Phi is injective on U);
;;   (b) psi maps S into U, and Phi(psi(t)) = t on S (Phi maps U onto S).
;; B is ProofInit's (and CoreVerify's) B = P1 + Q_1 * domain + dot(msg_generators, messages).
(defun np2-bijection-at (pk a e generators header messages disclosed-indexes
                            commitment-indexes api-id commitments commitment-rands x
                            challenge rs st tuple)
  (let* ((l (len messages))
         (q1 (nth 0 generators))
         (msg-generators (mm-slice generators 1 l))
         (domain (mm-calculate-domain pk q1 msg-generators header api-id))
         (b (mm-g1-add (mm-g1-add (mm-g1-p1) (mm-g1-mul q1 domain))
                       (mm-dot msg-generators messages)))
         (undisclosed-indexes (mm-complement disclosed-indexes l))
         (u (len undisclosed-indexes))
         (undisclosed-messages (mm-select messages undisclosed-indexes))
         (phi (np2-proof-tuple pk a e generators header messages disclosed-indexes
                               commitment-indexes api-id commitments commitment-rands
                               challenge rs st))
         (psi (np2-psi tuple a b e undisclosed-messages commitment-rands challenge)))
    (and
     ;; (a)
     (implies (np2-accepted-p pk a e generators header messages disclosed-indexes
                              commitment-indexes api-id commitments commitment-rands
                              challenge rs st)
              (and (np2-transcript-p phi x challenge commitments u)
                   (equal (np2-psi phi a b e undisclosed-messages commitment-rands challenge)
                          (list rs st))))
     ;; (b)
     (implies (np2-transcript-p tuple x challenge commitments u)
              (and (np2-accepted-p pk a e generators header messages disclosed-indexes
                                   commitment-indexes api-id commitments commitment-rands
                                   challenge (car psi) (cadr psi))
                   (equal (np2-proof-tuple pk a e generators header messages
                                           disclosed-indexes commitment-indexes api-id
                                           commitments commitment-rands challenge
                                           (car psi) (cadr psi))
                          tuple))))))

;; =============================================================================================
;; Lemmas (local)
;; =============================================================================================

(local (include-book "std/lists/nth" :dir :system))

(local (include-book "std/lists/take" :dir :system))

(local (include-book "std/lists/nthcdr" :dir :system))

(local (in-theory (enable curve-dlog1-range curve-g1p-of-gen curve-g1-gen-nonidentity)))

;; ---------------------------------------------------------------------------------------------
;; dlog1 and the scalars of psi

;; (mod x r) is an integer for an integer x, a canonical scalar.
(local
 (encapsulate
   ()
   (local (include-book "kestrel/arithmetic-light/mod" :dir :system))
 
   (defthm np2-integerp-of-mod
     (implies (integerp x)
              (integerp (mod x *mm-r*)))
     :rule-classes (:rewrite :type-prescription))
 
   (defthm np2-canonical-of-mod
     (implies (integerp x)
              (mm-canonical-scalar (mod x *mm-r*))))))

;; dlog1 is the discrete logarithm mod r: dlog1(G k) = k mod r.
(local
 (defthm np2-dlog1-of-gen-mul
   (implies (integerp k)
            (equal (dlog1 (mm-g1-mul (mm-g1-gen) k))
                   (mod k *mm-r*)))
   :hints (("Goal" :use ((:instance curve-g1-cyclic (p (mm-g1-mul (mm-g1-gen) k)))
                         (:instance g1-smul-injective-scalar (p (mm-g1-gen))
                                    (a (dlog1 (mm-g1-mul (mm-g1-gen) k))) (b k)))
            :in-theory (disable g1-smul-injective-scalar)))))

(local
 (defthm np2-dlog1-unique
   (implies (and (integerp k)
                 (equal (mm-g1-mul (mm-g1-gen) k) q))
            (equal (dlog1 q) (mod k *mm-r*)))
   :rule-classes nil))

;; P k = G (dlog1(P) k).
(local
 (defthm np2-mul-as-gen-mul-generic
   (implies (and (equal (mm-g1-mul g dp) p)
                 (mm-g1p g) (integerp dp) (integerp k))
            (equal (mm-g1-mul g (* dp k)) (mm-g1-mul p k)))
   :rule-classes nil))

(local
 (defthm np2-dlog1-of-mul
   (implies (and (mm-g1p p) (integerp k))
            (equal (dlog1 (mm-g1-mul p k))
                   (mod (* (dlog1 p) k) *mm-r*)))
   :hints (("Goal" :use ((:instance np2-mul-as-gen-mul-generic (g (mm-g1-gen)) (dp (dlog1 p)))
                         (:instance curve-g1-cyclic)
                         (:instance np2-dlog1-unique (k (* (dlog1 p) k))
                                    (q (mm-g1-mul p k))))
            :in-theory (disable np2-dlog1-of-gen-mul)))))

(local
 (defthm np2-dlog1-equal-0
   (implies (mm-g1p p)
            (equal (equal (dlog1 p) 0)
                   (equal p (mm-g1-identity))))
   :hints (("Goal" :use ((:instance curve-g1-cyclic)
                         (:instance np2-dlog1-unique (q (mm-g1-identity)) (k 0)))))))

;; Scalars equal mod r when their multiples of the generator are.
(local
 (defthm np2-mod-by-gen
   (implies (and (integerp x) (mm-canonical-scalar y)
                 (equal (mm-g1-mul (mm-g1-gen) x) (mm-g1-mul (mm-g1-gen) y)))
            (equal (mod x *mm-r*) y))
   :rule-classes nil
   :hints (("Goal" :use (:instance g1-smul-injective-scalar (p (mm-g1-gen)) (a x) (b y))
            :in-theory (disable g1-smul-injective-scalar)))))

;; r2 = dlog1(B r2) / dlog1(B)
(local
 (defthm np2-recover-r2
   (implies (and (mm-g1p b) (not (equal b (mm-g1-identity))) (mm-canonical-scalar r2))
            (equal (mod (* (dlog1 (mm-g1-mul b r2)) (mm-inverse (dlog1 b))) *mm-r*)
                   r2))
   :hints (("Goal" :use (:instance np2-mod-by-gen
                                   (x (* (dlog1 (mm-g1-mul b r2)) (mm-inverse (dlog1 b))))
                                   (y r2))))))

;; r1 = dlog1(A (r1 r2)) / (dlog1(A) r2)
(local
 (defthm np2-recover-r1
   (implies (and (mm-g1p a) (not (equal a (mm-g1-identity)))
                 (mm-canonical-scalar r1) (mm-canonical-scalar r2) (not (equal r2 0)))
            (equal (mod (* (dlog1 (mm-g1-mul a (mod (* r1 r2) *mm-r*)))
                           (mm-inverse (dlog1 a))
                           (mm-inverse r2))
                        *mm-r*)
                   r1))
   :hints (("Goal" :use (:instance np2-mod-by-gen
                                   (x (* (dlog1 (mm-g1-mul a (mod (* r1 r2) *mm-r*)))
                                         (mm-inverse (dlog1 a))
                                         (mm-inverse r2)))
                                   (y r1))))))

;; ---------------------------------------------------------------------------------------------
;; The masks, the response loops, random_scalars' unpacking

;; Scalar operations mod r as functions, so that rules about them keep their shape.
(local
 (defun np2-madd (y z) (mod (+ y z) *mm-r*)))

(local
 (defun np2-msub (y z) (mod (- y z) *mm-r*)))

(local
 (defun np2-mmul (y z) (mod (* y z) *mm-r*)))

(local
 (encapsulate
   ()
   (local (include-book "arithmetic-5/top" :dir :system))
 
   (defthm np2-msub-of-madd
     (implies (and (mm-canonical-scalar y) (integerp z))
              (equal (np2-msub (np2-madd y z) z) y)))
 
   (defthm np2-madd-of-msub
     (implies (and (mm-canonical-scalar y) (integerp z))
              (equal (np2-madd (np2-msub y z) z) y)))
 
   ;; np2-unmask inverts m-responses (ProofFinalize's loops), and conversely.
   (defthm np2-unmask-of-responses
     (implies (and (true-listp tildes) (equal (len tildes) (len xs))
                   (mm-valid-scalars tildes) (mm-valid-scalars xs) (integerp c))
              (equal (np2-unmask (m-responses tildes xs c) xs c)
                     tildes)))
 
   (defthm np2-responses-of-unmask
     (implies (and (true-listp hats) (equal (len hats) (len xs))
                   (mm-valid-scalars hats) (mm-valid-scalars xs) (integerp c))
              (equal (m-responses (np2-unmask hats xs c) xs c)
                     hats)))
 
   (defthm mm-valid-scalars-of-np2-unmask
     (implies (and (mm-valid-scalars hats) (mm-valid-scalars xs) (integerp c))
              (mm-valid-scalars (np2-unmask hats xs c))))
 
   (defthm mm-valid-scalars-of-m-responses
     (implies (and (mm-valid-scalars tildes) (mm-valid-scalars xs) (integerp c))
              (mm-valid-scalars (m-responses tildes xs c))))))

(local
 (defthm np2-canonical-of-madd
   (implies (and (integerp y) (integerp z))
            (mm-canonical-scalar (np2-madd y z)))))

(local
 (defthm np2-canonical-of-msub
   (implies (and (integerp y) (integerp z))
            (mm-canonical-scalar (np2-msub y z)))))

(local
 (defthm np2-canonical-of-mmul
   (implies (and (integerp y) (integerp z))
            (mm-canonical-scalar (np2-mmul y z)))))

(local (in-theory (disable np2-madd np2-msub np2-mmul)))

(local
 (defthm np2-canonical-of-nth
   (implies (and (mm-valid-scalars x) (natp i) (< i (len x)))
            (mm-canonical-scalar (nth i x)))
   :hints (("Goal" :in-theory (enable nth)))))

(local
 (defthm len-of-np2-unmask
   (equal (len (np2-unmask hats xs c)) (len xs))))

(local
 (defthm true-listp-of-np2-unmask
   (true-listp (np2-unmask hats xs c))))

;; random_scalars = (r1, r2, e~, r1~, r3~) || m~ (A.5.7.2's unpacking).
(local
 (defthm np2-slice-of-list*
   (implies (and (true-listp rest) (equal (len rest) u))
            (equal (mm-slice (list* r1 r2 et r1t r3t rest) 5 (+ 4 u))
                   rest))
   :hints (("Goal" :in-theory (enable mm-slice)))))

(local
 (defthm np2-list*-of-slice
   (implies (and (true-listp rs) (equal (len rs) (+ 5 u)) (natp u))
            (equal (list* (nth 0 rs) (nth 1 rs) (nth 2 rs) (nth 3 rs) (nth 4 rs)
                          (mm-slice rs 5 (+ 4 u)))
                   rs))
   :hints (("Goal" :in-theory (enable mm-slice)
            :expand ((nth 1 rs) (nth 2 rs) (nth 3 rs) (nth 4 rs)
                     (nth 1 (cdr rs)) (nth 2 (cdr rs)) (nth 3 (cdr rs))
                     (nth 1 (cddr rs)) (nth 2 (cddr rs)) (nth 1 (cdddr rs)))))))

(local
 (defthm np2-valid-scalars-of-take
   (implies (and (mm-valid-scalars x) (<= (nfix n) (len x)))
            (mm-valid-scalars (take n x)))))

(local
 (defthm np2-valid-scalars-of-nthcdr
   (implies (mm-valid-scalars x)
            (mm-valid-scalars (nthcdr n x)))))

(local
 (defthm np2-valid-scalars-of-slice
   (implies (and (mm-valid-scalars rs) (natp u) (equal (len rs) (+ 5 u)))
            (mm-valid-scalars (mm-slice rs 5 (+ 4 u))))
   :hints (("Goal" :in-theory (enable mm-slice)))))

(local
 (defthm np2-true-listp-of-slice
   (true-listp (mm-slice rs a b))
   :hints (("Goal" :in-theory (enable mm-slice)))))

(local
 (defthm np2-len-of-slice
   (implies (and (natp u) (equal (len rs) (+ 5 u)))
            (equal (len (mm-slice rs 5 (+ 4 u))) u))
   :hints (("Goal" :in-theory (enable mm-slice)))))

;; ---------------------------------------------------------------------------------------------
;; Phi's formula and psi

;; psi's r2 and r1, and B_bar's formula, as functions.
(local
 (defun np2-r2-of (d b) (mod (* (dlog1 d) (mm-inverse (dlog1 b))) *mm-r*)))

(local
 (defun np2-r1-of (abar a w) (mod (* (dlog1 abar) (mm-inverse (dlog1 a)) (mm-inverse w)) *mm-r*)))

(local
 (defun np2-bbar (d abar r1 e) (mm-g1-add (mm-g1-mul d r1) (mm-g1-neg (mm-g1-mul abar e)))))

;; The proof tuple of ProofInit and ProofFinalize after their checks (A.5.7.2, A.5.7.3), as
;; cd7-proof-init-body and cd7-finalize-tuple compute it, with B = P1 + Q_1 domain +
;; dot(msg_generators, messages) as a value.
(local
 (defun np2-formula (a b e um commitments crands c rs st)
   (let* ((r1 (nth 0 rs))
          (r2 (nth 1 rs))
          (et (nth 2 rs))
          (r1t (nth 3 rs))
          (r3t (nth 4 rs))
          (mt (mm-slice rs 5 (+ (len um) 4)))
          (a-bar (mm-g1-mul a (np2-mmul r1 r2)))
          (d (mm-g1-mul b r2)))
     (list a-bar
           (np2-bbar d a-bar r1 e)
           d
           (np2-madd et (* e c))
           (np2-msub r1t (* r1 c))
           (np2-msub r3t (* (mm-inverse r2) c))
           (m-responses mt um c)
           (len commitments)
           commitments
           (m-responses st crands c)
           c))))

(local
 (defthm np2-psi-is
   (equal (np2-psi tuple a b e um crands c)
          (let* ((r2 (np2-r2-of (nth 2 tuple) b))
                 (r1 (np2-r1-of (nth 0 tuple) a r2)))
            (list (list* r1
                         r2
                         (np2-msub (nth 3 tuple) (* e c))
                         (np2-madd (nth 4 tuple) (* r1 c))
                         (np2-madd (nth 5 tuple) (* (mm-inverse r2) c))
                         (np2-unmask (nth 6 tuple) um c))
                  (np2-unmask (nth 9 tuple) crands c))))
   :hints (("Goal" :in-theory (enable np2-madd np2-msub)))))

;; ---------------------------------------------------------------------------------------------
;; The scalars of psi

(local
 (encapsulate
   ()
   (local (include-book "kestrel/arithmetic-light/mod" :dir :system))
 
   (defthm np2-r2-of-type
     (and (natp (np2-r2-of d b)) (< (np2-r2-of d b) *mm-r*))
     :rule-classes ((:type-prescription :corollary (natp (np2-r2-of d b)))
                    (:linear :corollary (< (np2-r2-of d b) *mm-r*))))
 
   (defthm np2-r1-of-type
     (and (natp (np2-r1-of abar a w)) (< (np2-r1-of abar a w) *mm-r*))
     :rule-classes ((:type-prescription :corollary (natp (np2-r1-of abar a w)))
                    (:linear :corollary (< (np2-r1-of abar a w) *mm-r*))))))

(local
 (defthm np2-r2-of-mul
   (implies (and (mm-g1p b) (not (equal b (mm-g1-identity))) (mm-canonical-scalar r2))
            (equal (np2-r2-of (mm-g1-mul b r2) b) r2))
   :hints (("Goal" :use np2-recover-r2 :in-theory (disable np2-recover-r2)))))

(local
 (defthm np2-r1-of-mul
   (implies (and (mm-g1p a) (not (equal a (mm-g1-identity)))
                 (mm-canonical-scalar r1) (mm-canonical-scalar r2) (not (equal r2 0)))
            (equal (np2-r1-of (mm-g1-mul a (np2-mmul r1 r2)) a r2) r1))
   :hints (("Goal" :use np2-recover-r1 :in-theory (e/d (np2-mmul) (np2-recover-r1))))))

;; ---------------------------------------------------------------------------------------------
;; The points of psi's randomness

;; B * (dlog1(D) / dlog1(B)) = D
(local
 (defthm np2-psi-d-generic
   (implies (and (equal (mm-g1-mul g db) b) (equal (mm-g1-mul g dd) d)
                 (mm-g1p g) (integerp db) (integerp dd)
                 (not (equal (mod db *mm-r*) 0)))
            (equal (mm-g1-mul b (mod (* dd (mm-inverse db)) *mm-r*)) d))
   :rule-classes nil))

(local
 (defthm np2-mul-r2-of
   (implies (and (mm-g1p b) (not (equal b (mm-g1-identity))) (mm-g1p d))
            (equal (mm-g1-mul b (np2-r2-of d b)) d))
   :hints (("Goal" :use ((:instance np2-psi-d-generic (g (mm-g1-gen)) (db (dlog1 b))
                                    (dd (dlog1 d)))
                         (:instance curve-g1-cyclic (p b))
                         (:instance curve-g1-cyclic (p d)))))))

(local
 (defthm np2-r2-of-nonzero
   (implies (and (mm-g1p b) (not (equal b (mm-g1-identity)))
                 (mm-g1p d) (not (equal d (mm-g1-identity))))
            (not (equal (np2-r2-of d b) 0)))
   :hints (("Goal" :use np2-mul-r2-of :in-theory (disable np2-mul-r2-of np2-r2-of)))))

;; A * ((dlog1(A_bar) / (dlog1(A) w)) w) = A_bar
(local
 (defthm np2-psi-a-bar-generic
   (implies (and (equal (mm-g1-mul g da) a) (equal (mm-g1-mul g dab) abar)
                 (mm-g1p g) (integerp da) (integerp dab) (integerp w)
                 (not (equal (mod da *mm-r*) 0)) (not (equal (mod w *mm-r*) 0)))
            (equal (mm-g1-mul a (mod (* (mod (* dab (mm-inverse da) (mm-inverse w)) *mm-r*) w)
                                     *mm-r*))
                   abar))
   :rule-classes nil))

(local
 (defthm np2-mul-r1-of
   (implies (and (mm-g1p a) (not (equal a (mm-g1-identity))) (mm-g1p abar)
                 (mm-canonical-scalar w) (not (equal w 0)))
            (equal (mm-g1-mul a (np2-mmul (np2-r1-of abar a w) w))
                   abar))
   :hints (("Goal" :use ((:instance np2-psi-a-bar-generic (g (mm-g1-gen)) (da (dlog1 a))
                                    (dab (dlog1 abar)))
                         (:instance curve-g1-cyclic (p a))
                         (:instance curve-g1-cyclic (p abar)))
            :in-theory (enable np2-mmul)))))

(local
 (defthm np2-r1-of-nonzero
   (implies (and (mm-g1p a) (not (equal a (mm-g1-identity)))
                 (mm-g1p abar) (not (equal abar (mm-g1-identity)))
                 (mm-canonical-scalar w) (not (equal w 0)))
            (not (equal (np2-r1-of abar a w) 0)))
   :hints (("Goal" :use np2-mul-r1-of
            :in-theory (e/d (np2-mmul) (np2-mul-r1-of np2-r1-of))))))

;; B_bar = D r1 - A_bar e = A_bar x when D = B w, A_bar = A (r1 w) and A (x + e) = B.
(local
 (defthm np2-b-bar-generic
   (implies (and (equal (mm-g1-mul b w) d)
                 (equal (mm-g1-mul a (np2-mmul r1 w)) abar)
                 (equal (mm-g1-mul a (+ x e)) b)
                 (mm-g1p a) (integerp x) (integerp e) (integerp r1) (integerp w))
            (equal (np2-bbar d abar r1 e)
                   (mm-g1-mul abar x)))
   :rule-classes nil
   :hints (("Goal" :in-theory (enable np2-mmul)))))

(local (in-theory (disable np2-r2-of np2-r1-of np2-bbar np2-dlog1-of-mul)))

;; B_bar of psi's randomness (x from S's equation B_bar = A_bar x).
(local
 (defthm np2-bbar-of-psi
   (implies (and (equal (nth 1 tuple) (mm-g1-mul (car tuple) x))
                 (equal (mm-g1-mul a (+ x e)) b)
                 (integerp x) (integerp e)
                 (mm-g1p a) (not (equal a (mm-g1-identity)))
                 (mm-g1p b) (not (equal b (mm-g1-identity)))
                 (mm-g1p (car tuple)) (not (equal (car tuple) (mm-g1-identity)))
                 (mm-g1p (nth 2 tuple)) (not (equal (nth 2 tuple) (mm-g1-identity))))
            (equal (np2-bbar (nth 2 tuple) (car tuple)
                             (np2-r1-of (car tuple) a (np2-r2-of (nth 2 tuple) b))
                             e)
                   (mm-g1-mul (car tuple) x)))
   :hints (("Goal" :use ((:instance np2-b-bar-generic
                                    (d (nth 2 tuple)) (abar (car tuple))
                                    (w (np2-r2-of (nth 2 tuple) b))
                                    (r1 (np2-r1-of (car tuple) a
                                                   (np2-r2-of (nth 2 tuple) b)))))))))

;; B_bar of Phi's formula: A_bar x.
(local
 (defthm np2-bbar-of-formula
   (implies (and (equal (mm-g1-mul a (+ x e)) b)
                 (mm-g1p a) (integerp x) (integerp e) (integerp r1) (integerp r2))
            (equal (np2-bbar (mm-g1-mul b r2) (mm-g1-mul a (np2-mmul r1 r2)) r1 e)
                   (mm-g1-mul (mm-g1-mul a (np2-mmul r1 r2)) x)))
   :rule-classes nil
   :hints (("Goal" :use ((:instance np2-b-bar-generic (w r2) (d (mm-g1-mul b r2))
                                    (abar (mm-g1-mul a (np2-mmul r1 r2)))))))))

;; ---------------------------------------------------------------------------------------------
;; psi after Phi's formula: the randomness back

(local
 (defthm np2-psi-of-formula
   (implies (and (mm-g1p a) (not (equal a (mm-g1-identity)))
                 (mm-g1p b) (not (equal b (mm-g1-identity)))
                 (integerp e) (integerp c)
                 (true-listp rs) (equal (len rs) (+ 5 (len um))) (mm-valid-scalars rs)
                 (not (equal (nth 0 rs) 0)) (not (equal (nth 1 rs) 0))
                 (true-listp st) (equal (len st) (len crands)) (mm-valid-scalars st)
                 (mm-valid-scalars um) (mm-valid-scalars crands))
            (equal (np2-psi (np2-formula a b e um commitments crands c rs st)
                            a b e um crands c)
                   (list rs st)))
   :hints (("Goal" :in-theory (disable g1-algebra-rules mm-slice m-responses np2-unmask)))))

;; Phi's formula after psi: the transcript back
(local
 (defthm np2-valid-scalars-is-mm
   (equal (valid-scalars x) (mm-valid-scalars x))))

(local
 (defthm np2-nth-of-cons
   (equal (nth n (cons a b))
          (if (zp n) a (nth (+ -1 n) b)))))

(local
 (defthm np2-equal-list-11
   (implies (and (true-listp x) (equal (len x) 11)
                 (equal a0 (car x)) (equal a1 (nth 1 x)) (equal a2 (nth 2 x))
                 (equal a3 (nth 3 x)) (equal a4 (nth 4 x)) (equal a5 (nth 5 x))
                 (equal a6 (nth 6 x)) (equal a7 (nth 7 x)) (equal a8 (nth 8 x))
                 (equal a9 (nth 9 x)) (equal a10 (nth 10 x)))
            (equal (equal (list a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) x)
                   t))
   :hints (("Goal" :expand ((:free (n y) (nth n y)) (len x) (len (cdr x)) (len (cddr x))
                            (len (cdddr x)) (len (cddddr x)) (len (cdr (cddddr x)))
                            (len (cddr (cddddr x))) (len (cdddr (cddddr x)))
                            (len (cddddr (cddddr x))) (len (cdr (cddddr (cddddr x))))
                            (len (cddr (cddddr (cddddr x)))))))))

;; In S, every scalar is canonical and nonzero (A.6.2.4.5), field by field.
(local
 (defthm np2-mm-valid-scalars-of-append
   (equal (mm-valid-scalars (append x y))
          (and (mm-valid-scalars x) (mm-valid-scalars y)))))

(local
 (defthm np2-intersectp-of-append
   (equal (intersectp-equal (append x y) z)
          (or (intersectp-equal x z) (intersectp-equal y z)))))

(local
 (defthm np2-in-g1-of-append
   (equal (in-g1 (append x y)) (and (in-g1 x) (in-g1 y)))))

(local
 (defthm np2-nonidentity-of-append
   (equal (nonidentity (append x y)) (and (nonidentity x) (nonidentity y)))))

;; What S says about a transcript, field by field.
(local
 (defthm np2-transcript-facts
   (implies (np2-transcript-p tuple x c commitments u)
            (and (valid-proof-tuple tuple)
                 (true-listp tuple)
                 (equal (len tuple) 11)
                 (mm-g1p (nth 0 tuple)) (not (equal (nth 0 tuple) (mm-g1-identity)))
                 (mm-g1p (nth 1 tuple)) (not (equal (nth 1 tuple) (mm-g1-identity)))
                 (mm-g1p (nth 2 tuple)) (not (equal (nth 2 tuple) (mm-g1-identity)))
                 (equal (nth 1 tuple) (mm-g1-mul (nth 0 tuple) x))
                 (mm-canonical-scalar (nth 3 tuple)) (not (equal (nth 3 tuple) 0))
                 (mm-canonical-scalar (nth 4 tuple)) (not (equal (nth 4 tuple) 0))
                 (mm-canonical-scalar (nth 5 tuple)) (not (equal (nth 5 tuple) 0))
                 (true-listp (nth 6 tuple)) (mm-valid-scalars (nth 6 tuple))
                 (equal (len (nth 6 tuple)) u)
                 (equal (nth 7 tuple) (len commitments))
                 (equal (nth 8 tuple) commitments)
                 (true-listp (nth 9 tuple)) (mm-valid-scalars (nth 9 tuple))
                 (equal (len (nth 9 tuple)) (len commitments))
                 (equal (nth 10 tuple) c)
                 (mm-canonical-scalar c) (not (equal c 0))))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (valid-proof-tuple) (nth))))))

(local
 (defthm np2-formula-of-psi
   (implies (and (mm-g1p a) (not (equal a (mm-g1-identity)))
                 (mm-g1p b) (not (equal b (mm-g1-identity)))
                 (integerp e) (integerp x)
                 (equal (mm-g1-mul a (+ x e)) b)
                 (np2-transcript-p tuple x c commitments (len um))
                 (mm-valid-scalars um) (mm-valid-scalars crands)
                 (equal (len crands) (len commitments)))
            (let ((psi (np2-psi tuple a b e um crands c)))
              (equal (np2-formula a b e um commitments crands c (car psi) (cadr psi))
                     tuple)))
   :hints (("Goal" :use ((:instance np2-transcript-facts (u (len um))))
            :in-theory (disable np2-transcript-p valid-proof-tuple nth g1-algebra-rules
                                mm-slice m-responses np2-unmask)))))

(local
 (defthm np2-true-listp-of-psi
   (and (true-listp (car (np2-psi tuple a b e um crands c)))
        (true-listp (cadr (np2-psi tuple a b e um crands c))))))

;; ---------------------------------------------------------------------------------------------
;; The procedure: Phi in normal form

;; The checks of ProofInit and ProofFinalize that read neither the randomness nor the
;; challenge, as CoreProofGen's wiring makes them (and B != Identity_G1, which ProofInit's
;; check D != Identity_G1 gives whatever r2).
(local
 (defun np2-static-ok (pk a e generators header messages disclosed-indexes commitment-indexes
                          api-id commitments commitment-rands)
   (let* ((l (len messages))
          (ui (mm-complement disclosed-indexes l))
          (um (mm-select messages ui))
          (q1 (nth 0 generators))
          (msg-generators (mm-slice generators 1 l))
          (domain (mm-calculate-domain pk q1 msg-generators header api-id))
          (b (mm-g1-add (mm-g1-add (mm-g1-p1) (mm-g1-mul q1 domain))
                        (cd7-recompute-dot msg-generators messages))))
     (and (not (equal a (mm-g1-identity)))
          (integerp e) (< 0 e) (< e *mm-r*)
          (mm-valid-message-vector messages)
          (mm-valid-generators generators l)
          (mm-valid-indexes ui l)
          (mm-valid-indexes commitment-indexes l)
          (subsetp-equal commitment-indexes ui)
          (not (mm-failp domain))
          (not (mm-failp (mm-commitment-generators api-id)))
          (not (equal b (mm-g1-identity)))
          (equal (len commitment-indexes) (len commitments))
          (<= (len commitments) (len um))
          (mm-valid-message-vector um)
          (equal (len commitment-rands) (len commitments))
          (mm-valid-scalars commitment-rands)))))

;; The checks that read the randomness or the challenge.
(local
 (defun np2-rand-ok (a b e um commitments crands c rs st)
   (let ((f (np2-formula a b e um commitments crands c rs st)))
     (and (equal (len rs) (+ 5 (len um)))
          (mm-valid-scalars rs)
          (not (equal (nth 0 rs) 0))
          (not (equal (nth 1 rs) 0))
          (equal (len st) (len commitments))
          (mm-valid-scalars st)
          (integerp c) (< 0 c) (< c *mm-r*)
          (not (equal (nth 0 f) (mm-g1-identity)))
          (not (equal (nth 1 f) (mm-g1-identity)))
          (not (equal (nth 2 f) (mm-g1-identity)))
          (valid-proof-tuple f)))))

(local
 (defthm len-of-mm-select
   (equal (len (mm-select x i)) (len i))))

(local
 (defthm len-of-cd7-proof-init-c-tildes
   (equal (len (cd7-proof-init-c-tildes ci st ui mt y0 y1)) (len ci))))

(local
 (defthm np2-proof-to-octets-invalid
   (iff (equal (proof-to-octets p) :invalid)
        (not (valid-proof-tuple p)))
   :hints (("Goal" :use ((:instance cd5-decode-encode))
            :in-theory (e/d (proof-to-octets) (cd5-decode-encode))))))

;; ProofInit's body fails when commitment_generators does.
(local
 (defthm np2-proof-init-body-when-gens-fail
   (implies (mm-failp commitment-gens)
            (mm-failp (cd7-proof-init-body p1 q1 msg-generators domain messages
                                           undisclosed-indexes commitment-indexes a e
                                           random-scalars s-tildes commitment-gens)))
   :hints (("Goal" :in-theory (disable cd7-recompute-dot mm-slice mm-select
                                       cd7-proof-init-c-tildes)))))

;; Phi in normal form: when the checks that read no randomness pass, Phi is INVALID or the
;; formula.
(local
 (defthm np2-proof-tuple-normal-form
   (let* ((l (len messages))
          (q1 (nth 0 generators))
          (msg-generators (mm-slice generators 1 l))
          (domain (mm-calculate-domain pk q1 msg-generators header api-id))
          (b (mm-g1-add (mm-g1-add (mm-g1-p1) (mm-g1-mul q1 domain))
                        (cd7-recompute-dot msg-generators messages)))
          (um (mm-select messages (mm-complement disclosed-indexes l))))
     (implies (np2-static-ok pk a e generators header messages disclosed-indexes
                             commitment-indexes api-id commitments commitment-rands)
              (equal (np2-proof-tuple pk a e generators header messages disclosed-indexes
                                      commitment-indexes api-id commitments commitment-rands
                                      c rs st)
                     (if (np2-rand-ok a b e um commitments commitment-rands c rs st)
                         (np2-formula a b e um commitments commitment-rands c rs st)
                       :invalid))))
   :hints (("Goal" :in-theory (e/d (cd7-proof-finalize-parses np2-madd np2-msub np2-mmul
                                                              np2-bbar)
                                   (nth proof-to-octets octets-to-proof valid-proof-tuple
                                    cd7-recompute-dot mm-calculate-domain mm-select
                                    mm-complement mm-slice mm-valid-generators
                                    mm-valid-message-vector mm-valid-indexes
                                    mm-valid-scalars mm-commitment-generators
                                    cd7-proof-init-c-tildes m-responses
                                    g1-algebra-rules g1-lc-meta-correct))))))

;; The checks that read no randomness pass when the pseudocode accepts some randomness for some
;; challenge.
(local
 (defthm np2-static-ok-when-accepted
   (implies (not (mm-failp (np2-proof-tuple pk a e generators header messages
                                            disclosed-indexes commitment-indexes api-id
                                            commitments commitment-rands c rs st)))
            (np2-static-ok pk a e generators header messages disclosed-indexes
                           commitment-indexes api-id commitments commitment-rands))
   :hints (("Goal" :use ((:instance np9-proof-init-b
                                    (signature-result (list a e))
                                    (random-scalars rs)
                                    (undisclosed-indexes
                                     (mm-complement disclosed-indexes (len messages)))
                                    (s-tildes st)))
            :in-theory (e/d ()
                            (proof-to-octets octets-to-proof valid-proof-tuple
                             cd7-recompute-dot mm-calculate-domain mm-select
                             mm-complement mm-slice mm-valid-generators
                             mm-valid-message-vector mm-valid-indexes
                             mm-valid-scalars mm-commitment-generators
                             cd7-proof-init-c-tildes m-responses cd7-proof-init-body
                             nth g1-algebra-rules g1-lc-meta-correct))))))

;; What the checks that read no randomness give, as facts.
(local
 (defthm np2-static-ok-facts
   (let* ((l (len messages))
          (q1 (nth 0 generators))
          (msg-generators (mm-slice generators 1 l))
          (domain (mm-calculate-domain pk q1 msg-generators header api-id))
          (b (mm-g1-add (mm-g1-add (mm-g1-p1) (mm-g1-mul q1 domain))
                        (cd7-recompute-dot msg-generators messages)))
          (ui (mm-complement disclosed-indexes l))
          (um (mm-select messages ui)))
     (implies (np2-static-ok pk a e generators header messages disclosed-indexes
                             commitment-indexes api-id commitments commitment-rands)
              (and (not (equal a (mm-g1-identity)))
                   (integerp e) (< 0 e) (< e *mm-r*)
                   (mm-g1p b) (not (equal b (mm-g1-identity)))
                   (mm-valid-scalars um)
                   (equal (len commitment-rands) (len commitments))
                   (mm-valid-scalars commitment-rands))))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable mm-calculate-domain cd7-recompute-dot mm-slice mm-select
                                       mm-complement mm-valid-generators mm-valid-indexes
                                       mm-commitment-generators)))))

(local
 (defthm np2-valid-scalars-of-message-vector
   (implies (mm-valid-message-vector x)
            (mm-valid-scalars x))))

;; ---------------------------------------------------------------------------------------------
;; The two directions

;; Phi's formula is in S when ProofFinalize accepts it.
(local
 (defthm np2-transcript-of-formula
   (implies (and (mm-g1p a) (integerp x) (integerp e)
                 (equal (mm-g1-mul a (+ x e)) b)
                 (np2-rand-ok a b e um commitments crands c rs st))
            (np2-transcript-p (np2-formula a b e um commitments crands c rs st)
                              x c commitments (len um)))
   :rule-classes nil
   :hints (("Goal" :use ((:instance np2-bbar-of-formula (r1 (nth 0 rs)) (r2 (nth 1 rs))))
            :in-theory (e/d (np2-transcript-p np2-rand-ok np2-formula)
                            (valid-proof-tuple mm-slice m-responses g1-algebra-rules))))))

(local (in-theory (disable np2-proof-tuple np2-static-ok np2-rand-ok np2-formula np2-psi
                    np2-transcript-p)))

;; (a): Phi maps U into S, and psi(Phi(u)) = u.
(local
 (defthm np2-direction-a
   (let* ((l (len messages))
          (q1 (nth 0 generators))
          (msg-generators (mm-slice generators 1 l))
          (domain (mm-calculate-domain pk q1 msg-generators header api-id))
          (b (mm-g1-add (mm-g1-add (mm-g1-p1) (mm-g1-mul q1 domain))
                        (cd7-recompute-dot msg-generators messages)))
          (ui (mm-complement disclosed-indexes l))
          (um (mm-select messages ui))
          (phi (np2-proof-tuple pk a e generators header messages disclosed-indexes
                                commitment-indexes api-id commitments commitment-rands c
                                rs st)))
     (implies (and (mm-g1p a)
                   (integerp x)
                   (equal (mm-g1-mul a (+ x e)) b)
                   (np2-static-ok pk a e generators header messages disclosed-indexes
                                  commitment-indexes api-id commitments commitment-rands)
                   (np2-accepted-p pk a e generators header messages disclosed-indexes
                                   commitment-indexes api-id commitments commitment-rands c
                                   rs st))
              (and (np2-transcript-p phi x c commitments (len ui))
                   (equal (np2-psi phi a b e um commitment-rands c)
                          (list rs st)))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance np2-transcript-of-formula
                             (b (mm-g1-add (mm-g1-add (mm-g1-p1)
                                                      (mm-g1-mul (nth 0 generators)
                                                                 (mm-calculate-domain
                                                                  pk (nth 0 generators)
                                                                  (mm-slice generators 1
                                                                            (len messages))
                                                                  header api-id)))
                                           (cd7-recompute-dot
                                            (mm-slice generators 1 (len messages))
                                            messages)))
                             (um (mm-select messages
                                            (mm-complement disclosed-indexes (len messages))))
                             (crands commitment-rands))
                  (:instance np2-static-ok-facts)
                  (:instance np2-psi-of-formula
                             (b (mm-g1-add (mm-g1-add (mm-g1-p1)
                                                      (mm-g1-mul (nth 0 generators)
                                                                 (mm-calculate-domain
                                                                  pk (nth 0 generators)
                                                                  (mm-slice generators 1
                                                                            (len messages))
                                                                  header api-id)))
                                           (cd7-recompute-dot
                                            (mm-slice generators 1 (len messages))
                                            messages)))
                             (um (mm-select messages
                                            (mm-complement disclosed-indexes (len messages))))
                             (crands commitment-rands)))
            :in-theory (e/d (np2-rand-ok)
                            (np2-psi-is np2-psi-of-formula
                             nth valid-proof-tuple mm-calculate-domain cd7-recompute-dot
                             mm-slice mm-select mm-complement mm-valid-generators
                             mm-valid-indexes mm-commitment-generators m-responses
                             g1-algebra-rules))))))

;; psi's randomness passes the checks that read it.
(local
 (defthm np2-rand-ok-of-psi
   (implies (and (mm-g1p a) (not (equal a (mm-g1-identity)))
                 (mm-g1p b) (not (equal b (mm-g1-identity)))
                 (integerp e) (integerp x)
                 (equal (mm-g1-mul a (+ x e)) b)
                 (np2-transcript-p tuple x c commitments (len um))
                 (mm-valid-scalars um) (mm-valid-scalars crands)
                 (equal (len crands) (len commitments)))
            (let ((psi (np2-psi tuple a b e um crands c)))
              (np2-rand-ok a b e um commitments crands c (car psi) (cadr psi))))
   :rule-classes nil
   :hints (("Goal" :use ((:instance np2-formula-of-psi)
                         (:instance np2-transcript-facts (u (len um))))
            :in-theory (e/d (np2-rand-ok)
                            (np2-formula-of-psi np2-transcript-p valid-proof-tuple nth
                             g1-algebra-rules mm-slice m-responses np2-unmask))))))

;; (b): psi maps S into U, and Phi(psi(t)) = t.
(local
 (defthm np2-direction-b
   (let* ((l (len messages))
          (q1 (nth 0 generators))
          (msg-generators (mm-slice generators 1 l))
          (domain (mm-calculate-domain pk q1 msg-generators header api-id))
          (b (mm-g1-add (mm-g1-add (mm-g1-p1) (mm-g1-mul q1 domain))
                        (cd7-recompute-dot msg-generators messages)))
          (ui (mm-complement disclosed-indexes l))
          (um (mm-select messages ui))
          (psi (np2-psi tuple a b e um commitment-rands c)))
     (implies (and (mm-g1p a)
                   (integerp x)
                   (equal (mm-g1-mul a (+ x e)) b)
                   (np2-static-ok pk a e generators header messages disclosed-indexes
                                  commitment-indexes api-id commitments commitment-rands)
                   (np2-transcript-p tuple x c commitments (len ui)))
              (and (np2-accepted-p pk a e generators header messages disclosed-indexes
                                   commitment-indexes api-id commitments commitment-rands c
                                   (car psi) (cadr psi))
                   (equal (np2-proof-tuple pk a e generators header messages
                                           disclosed-indexes commitment-indexes api-id
                                           commitments commitment-rands c
                                           (car psi) (cadr psi))
                          tuple))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance np2-static-ok-facts)
                  (:instance np2-rand-ok-of-psi
                             (b (mm-g1-add (mm-g1-add (mm-g1-p1)
                                                      (mm-g1-mul (nth 0 generators)
                                                                 (mm-calculate-domain
                                                                  pk (nth 0 generators)
                                                                  (mm-slice generators 1
                                                                            (len messages))
                                                                  header api-id)))
                                           (cd7-recompute-dot
                                            (mm-slice generators 1 (len messages))
                                            messages)))
                             (um (mm-select messages
                                            (mm-complement disclosed-indexes (len messages))))
                             (crands commitment-rands))
                  (:instance np2-formula-of-psi
                             (b (mm-g1-add (mm-g1-add (mm-g1-p1)
                                                      (mm-g1-mul (nth 0 generators)
                                                                 (mm-calculate-domain
                                                                  pk (nth 0 generators)
                                                                  (mm-slice generators 1
                                                                            (len messages))
                                                                  header api-id)))
                                           (cd7-recompute-dot
                                            (mm-slice generators 1 (len messages))
                                            messages)))
                             (um (mm-select messages
                                            (mm-complement disclosed-indexes (len messages))))
                             (crands commitment-rands)))
            :in-theory (e/d ()
                            (np2-formula-of-psi np2-psi-is
                             nth valid-proof-tuple mm-calculate-domain cd7-recompute-dot
                             mm-slice mm-select mm-complement mm-valid-generators
                             mm-valid-indexes mm-commitment-generators m-responses
                             g1-algebra-rules))))))

;; =============================================================================================
;; NP-2, the presentation proof
;; =============================================================================================

(local
 (defthm np2-static-ok-when-accepted-p
   (implies (np2-accepted-p pk a e generators header messages disclosed-indexes
                            commitment-indexes api-id commitments commitment-rands c rs st)
            (np2-static-ok pk a e generators header messages disclosed-indexes
                           commitment-indexes api-id commitments commitment-rands))
   :rule-classes nil
   :hints (("Goal" :use np2-static-ok-when-accepted
            :in-theory (disable np2-static-ok-when-accepted)))))

;; For a witness (A a point of G1, e, the messages, the openings) and an integer x with
;; A (x + e) = B, if the pseudocode accepts some randomness for some challenge (U is not
;; empty; then A != Identity_G1, e in [1, r-1], B != Identity_G1 and every check of ProofInit
;; and ProofFinalize that does not read the randomness or the challenge passes), then for every
;; challenge Phi is a bijection from U onto S, with inverse psi.
(defthm np2-privacy
  (let* ((l (len messages))
         (q1 (nth 0 generators))
         (msg-generators (mm-slice generators 1 l))
         (domain (mm-calculate-domain pk q1 msg-generators header api-id))
         (b (mm-g1-add (mm-g1-add (mm-g1-p1) (mm-g1-mul q1 domain))
                       (mm-dot msg-generators messages))))
    (implies (and (mm-g1p a)
                  (integerp x)
                  (equal (mm-g1-mul a (+ x e)) b)
                  (np2-accepted-p pk a e generators header messages disclosed-indexes
                                  commitment-indexes api-id commitments commitment-rands
                                  challenge0 rs0 st0))
             (np2-bijection-at pk a e generators header messages disclosed-indexes
                               commitment-indexes api-id commitments commitment-rands x
                               challenge rs st tuple)))
  :rule-classes nil
  :hints (("Goal" :use ((:instance np2-static-ok-when-accepted-p (c challenge0) (rs rs0) (st st0))
                        (:instance np2-direction-a (c challenge))
                        (:instance np2-direction-b (c challenge)))
           :in-theory (e/d (np2-bijection-at)
                           (np2-accepted-p mm-calculate-domain
                            cd7-recompute-dot mm-slice mm-select mm-complement)))))

;; CoreProofGen's ProofInit call takes octets_to_signature's (A, e); ProofInit reads only its
;; two entries.
(local
 (defthm np2-proof-init-of-pair
   (equal (cd7-proof-init pk (list (nth 0 sig) (nth 1 sig)) generators random-scalars header
                          messages undisclosed-indexes commitment-indexes s-tildes api-id)
          (cd7-proof-init pk sig generators random-scalars header messages undisclosed-indexes
                          commitment-indexes s-tildes api-id))
   :hints (("Goal" :in-theory (disable cd7-proof-init-body mm-calculate-domain
                                       mm-valid-generators mm-valid-message-vector
                                       mm-valid-indexes mm-valid-scalars)))))

(local
 (defthm np2-core-proof-gen-link
   (let* ((res (cd7-core-proof-gen pk signature generators header ph messages disclosed-indexes
                                   commitment-indexes precomputed-rands api-id rng))
          (sig (mm-octets-to-signature signature))
          (a (nth 0 sig))
          (e (nth 1 sig))
          (l (len messages))
          (undisclosed-indexes (mm-complement disclosed-indexes l))
          (u (len undisclosed-indexes))
          (n (len commitment-indexes))
          (commitment-rands (if (eq precomputed-rands :none)
                                (mm-calculate-random-scalars n (nth 0 rng))
                              precomputed-rands))
          (commitments (mm-compute-commitments (mm-select messages commitment-indexes)
                                               commitment-rands api-id))
          (random-scalars (mm-calculate-random-scalars (+ 5 u) (nth 1 rng)))
          (s-tildes (mm-calculate-random-scalars n (nth 2 rng)))
          (init-res (cd7-proof-init pk sig generators random-scalars header messages
                                    undisclosed-indexes commitment-indexes s-tildes api-id))
          (c (cd7-proof-challenge-calculate init-res (mm-select messages disclosed-indexes)
                                            disclosed-indexes commitments commitment-indexes
                                            ph api-id)))
     (implies (not (mm-failp res))
              (and (np2-accepted-p pk a e generators header messages disclosed-indexes
                                   commitment-indexes api-id commitments commitment-rands c
                                   random-scalars s-tildes)
                   (equal (octets-to-proof (car res))
                          (np2-proof-tuple pk a e generators header messages disclosed-indexes
                                           commitment-indexes api-id commitments
                                           commitment-rands c random-scalars s-tildes)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (np2-proof-tuple cd7-proof-finalize-parses)
                                   (mm-core-verify mm-compute-commitments mm-octets-to-signature
                                    cd7-proof-init cd7-proof-challenge-calculate
                                    cd7-proof-finalize mm-calculate-random-scalars
                                    mm-complement mm-select octets-to-proof
                                    mm-valid-generators mm-valid-indexes
                                    mm-valid-message-vector))))))

;; NP-2 for CoreProofGen (A.5.6.4): whenever CoreProofGen returns a proof on (PK, signature,
;; generators, header, ph, messages, disclosed_indexes, commitment_indexes, precomputed_rands,
;; api_id) and randomness rng, its proof parses to Phi at its random_scalars, s_tildes and
;; challenge (which are in U at that challenge), and for every challenge Phi is a bijection
;; from U onto S, with (A, e) = octets_to_signature(signature), x = dlog2(octets_to_pubkey(PK))
;; (NP-9), and the commitments and openings CoreProofGen used. So two signatures under one
;; public key, with the same disclosure pattern and the same commitments, give the same S,
;; whatever the messages.
(defthm np2-core-proof-gen
  (let* ((res (cd7-core-proof-gen pk signature generators header ph messages disclosed-indexes
                                  commitment-indexes precomputed-rands api-id rng))
         (sig (mm-octets-to-signature signature))
         (a (nth 0 sig))
         (e (nth 1 sig))
         (x (dlog2 (mm-octets-to-pubkey pk)))
         (l (len messages))
         (undisclosed-indexes (mm-complement disclosed-indexes l))
         (u (len undisclosed-indexes))
         (n (len commitment-indexes))
         (commitment-rands (if (eq precomputed-rands :none)
                               (mm-calculate-random-scalars n (nth 0 rng))
                             precomputed-rands))
         (commitments (mm-compute-commitments (mm-select messages commitment-indexes)
                                              commitment-rands api-id))
         (random-scalars (mm-calculate-random-scalars (+ 5 u) (nth 1 rng)))
         (s-tildes (mm-calculate-random-scalars n (nth 2 rng)))
         (init-res (cd7-proof-init pk sig generators random-scalars header messages
                                   undisclosed-indexes commitment-indexes s-tildes api-id))
         (c (cd7-proof-challenge-calculate init-res (mm-select messages disclosed-indexes)
                                           disclosed-indexes commitments commitment-indexes
                                           ph api-id)))
    (implies (not (mm-failp res))
             (and (np2-accepted-p pk a e generators header messages disclosed-indexes
                                  commitment-indexes api-id commitments commitment-rands c
                                  random-scalars s-tildes)
                  (equal (octets-to-proof (car res))
                         (np2-proof-tuple pk a e generators header messages disclosed-indexes
                                          commitment-indexes api-id commitments
                                          commitment-rands c random-scalars s-tildes))
                  (np2-bijection-at pk a e generators header messages disclosed-indexes
                                    commitment-indexes api-id commitments commitment-rands x
                                    challenge rs st tuple))))
  :rule-classes nil
  :hints (("Goal"
           :use (np2-core-proof-gen-link
                 np9-provenance
                 (:instance np2-privacy
                            (a (nth 0 (mm-octets-to-signature signature)))
                            (e (nth 1 (mm-octets-to-signature signature)))
                            (x (dlog2 (mm-octets-to-pubkey pk)))
                            (commitment-rands
                             (if (eq precomputed-rands :none)
                                 (mm-calculate-random-scalars (len commitment-indexes)
                                                              (nth 0 rng))
                               precomputed-rands))
                            (commitments
                             (mm-compute-commitments
                              (mm-select messages commitment-indexes)
                              (if (eq precomputed-rands :none)
                                  (mm-calculate-random-scalars (len commitment-indexes)
                                                               (nth 0 rng))
                                precomputed-rands)
                              api-id))
                            (challenge0
                             (cd7-proof-challenge-calculate
                              (cd7-proof-init pk (mm-octets-to-signature signature) generators
                                              (mm-calculate-random-scalars
                                               (+ 5 (len (mm-complement disclosed-indexes
                                                                        (len messages))))
                                               (nth 1 rng))
                                              header messages
                                              (mm-complement disclosed-indexes (len messages))
                                              commitment-indexes
                                              (mm-calculate-random-scalars
                                               (len commitment-indexes) (nth 2 rng))
                                              api-id)
                              (mm-select messages disclosed-indexes)
                              disclosed-indexes
                              (mm-compute-commitments
                               (mm-select messages commitment-indexes)
                               (if (eq precomputed-rands :none)
                                   (mm-calculate-random-scalars (len commitment-indexes)
                                                                (nth 0 rng))
                                 precomputed-rands)
                               api-id)
                              commitment-indexes ph api-id))
                            (rs0 (mm-calculate-random-scalars
                                  (+ 5 (len (mm-complement disclosed-indexes (len messages))))
                                  (nth 1 rng)))
                            (st0 (mm-calculate-random-scalars (len commitment-indexes)
                                                              (nth 2 rng)))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(curve-dlog2-range)))))

;; =============================================================================================
;; NP-2, the commitments (uniform openings give uniform commitment vectors)
;; =============================================================================================

;; S_C: N points of G1 other than Identity_G1.
(defun np2-commitment-vector-p (cs n)
  (and (true-listp cs)
       (equal (len cs) n)
       (mm-in-g1 cs)
       (mm-nonidentity cs)))

;; psi_C: the openings s_b = dlog1(C_b - Y_0 m_b) / dlog1(Y_1) mod r, b < Length(M).
(defun np2-openings (cs m y0 y1)
  (if (endp m)
      nil
    (cons (mod (* (dlog1 (mm-g1-add (car cs) (mm-g1-neg (mm-g1-mul y0 (car m)))))
                  (mm-inverse (dlog1 y1)))
               *mm-r*)
          (np2-openings (cdr cs) (cdr m) y0 y1))))

;; Lemmas (local)

;; (P + Y1 s) - P = Y1 s
(local
 (defthm np2-commitment-difference
   (implies (and (mm-g1p p) (mm-g1p y1) (integerp s))
            (equal (mm-g1-add (mm-g1-add p (mm-g1-mul y1 s)) (mm-g1-neg p))
                   (mm-g1-mul y1 s)))))

;; s = dlog1(Y1 s) / dlog1(Y1)
(local
 (defthm np2-recover-opening
   (implies (and (mm-g1p y1) (not (equal y1 (mm-g1-identity))) (mm-canonical-scalar s))
            (equal (mod (* (dlog1 (mm-g1-mul y1 s)) (mm-inverse (dlog1 y1))) *mm-r*)
                   s))
   :hints (("Goal" :use (:instance np2-recover-r2 (b y1) (r2 s))
            :in-theory (disable np2-recover-r2)))))

;; Y1 (dlog1(Q) / dlog1(Y1)) = Q
(local
 (defthm np2-y1-of-opening
   (implies (and (mm-g1p y1) (not (equal y1 (mm-g1-identity))) (mm-g1p q))
            (equal (mm-g1-mul y1 (mod (* (dlog1 q) (mm-inverse (dlog1 y1))) *mm-r*))
                   q))
   :hints (("Goal" :use (:instance np2-mul-r2-of (b y1) (d q))
            :in-theory (enable np2-r2-of)))))

;; P + (C - P) = C
(local
 (defthm np2-commitment-sum
   (implies (and (mm-g1p p) (mm-g1p c))
            (equal (mm-g1-add p (mm-g1-add c (mm-g1-neg p)))
                   c))))

;; np2-openings, one step, with psi's quotient np2-r2-of.
(local
 (defthm np2-openings-step
   (equal (np2-openings cs m y0 y1)
          (if (endp m)
              nil
            (cons (np2-r2-of (mm-g1-add (car cs) (mm-g1-neg (mm-g1-mul y0 (car m)))) y1)
                  (np2-openings (cdr cs) (cdr m) y0 y1))))
   :rule-classes ((:definition :install-body nil))
   :hints (("Goal" :in-theory (enable np2-r2-of)))))

(local (in-theory (disable np2-openings)))

(local
 (defun np2-openings-induct (m s cs)
   (if (endp m)
       (list s cs)
     (np2-openings-induct (cdr m) (cdr s) (cdr cs)))))

(local
 (defthm np2-openings-of-loop
   (implies (and (mm-g1p y1) (not (equal y1 (mm-g1-identity)))
                 (true-listp s) (equal (len s) (len m)) (mm-valid-scalars s)
                 (not (mm-failp (mm-compute-commitments-loop m s y0 y1))))
            (equal (np2-openings (mm-compute-commitments-loop m s y0 y1) m y0 y1)
                   s))
   :hints (("Goal" :induct (np2-openings-induct m s cs)
            :in-theory (disable g1-algebra-rules)))))

(local
 (defthm np2-loop-vector
   (implies (not (mm-failp (mm-compute-commitments-loop m s y0 y1)))
            (np2-commitment-vector-p (mm-compute-commitments-loop m s y0 y1) (len m)))))

(local
 (defthm np2-loop-of-openings
   (implies (and (mm-g1p y1) (not (equal y1 (mm-g1-identity)))
                 (np2-commitment-vector-p cs (len m)))
            (equal (mm-compute-commitments-loop m (np2-openings cs m y0 y1) y0 y1)
                   cs))
   :hints (("Goal" :induct (np2-openings-induct m s cs)
            :in-theory (disable g1-algebra-rules)))))

(local
 (defthm np2-openings-valid
   (and (true-listp (np2-openings cs m y0 y1))
        (equal (len (np2-openings cs m y0 y1)) (len m))
        (mm-valid-scalars (np2-openings cs m y0 y1)))
   :hints (("Goal" :induct (np2-openings-induct m s cs)))))

(local
 (defthm np2-commitment-vector-p-not-invalid
   (not (np2-commitment-vector-p :invalid n))))

(local
 (defthm np2-commitment-vector-p-not-abort
   (not (np2-commitment-vector-p :abort n))))

;; For committed scalars M and commitment_generators(api_id) = (Y_0, Y_1) (which succeeds), s |->
;; compute_commitments(M, s, api_id) (A.6.1.1) is a bijection from the openings it accepts
;; (vectors of Length(M) scalars in [0, r-1] none of whose commitments is the identity) onto
;; the vectors of Length(M) points of G1 other than Identity_G1, with inverse np2-openings.
(defthm np2-commitments
  (let* ((gens (mm-commitment-generators api-id))
         (y0 (nth 0 gens))
         (y1 (nth 1 gens))
         (cs (mm-compute-commitments m s api-id))
         (s2 (np2-openings cs2 m y0 y1)))
    (implies (not (mm-failp gens))
             (and (implies (and (true-listp s)
                                (not (mm-failp cs)))
                           (and (np2-commitment-vector-p cs (len m))
                                (equal (np2-openings cs m y0 y1) s)))
                  (implies (np2-commitment-vector-p cs2 (len m))
                           (and (true-listp s2)
                                (not (mm-failp (mm-compute-commitments m s2 api-id)))
                                (equal (mm-compute-commitments m s2 api-id) cs2))))))
  :rule-classes nil
  :hints (("Goal" :use np9-commitment-generators-y1
           :in-theory (e/d (mm-compute-commitments)
                           (mm-commitment-generators mm-compute-commitments-loop
                            np2-commitment-vector-p)))))
