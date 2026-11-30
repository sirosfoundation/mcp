; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; CD-7, Recompute of the ETSI profile "BBS with Committed Disclosures" (TS 119 476-2
; Annex A): ProofVerifyInit's recomputation of T1, T2 and C_tildes (A.5.7.4).
;
; The body is written once, in the macro cd7-def-recompute, over the group operations of G1
; (point addition, scalar multiplication, negation, the identity; A.2.7, A.2.2 dot), and
; instantiated below (cd7-recompute) with the curve model's operations, for the CD-7 theorems
; (indexes.lisp, verify.lisp, proof-gen.lisp).
;
; Carrier. Every book uses the one G1 of the curve model (../curve/model.lisp, G-1): the
; generators, P1, signatures and compute_commitments (mm/), the points of a parsed proof and of
; the challenge input (etsi/, CD-5, CD-6) and the values recomputed here are points of the same
; G1 (mm-g1p, which etsi/encoding.lisp calls g1-pointp).
;
; "P - Q" (A.2.7) is written P + (-Q), with -Q = cd7-g1-neg(Q): the only subtraction of
; ProofVerifyInit is "- commitments[b] * c".

(in-package "ETSI-CD")

(include-book "../etsi/encoding")
(include-book "../mm/messages")

;; ---------------------------------------------------------------------------------------------
;; A.2.2 position(I, x): "for a vector I containing x exactly once, returns the index k such
;; that I[k] == x". The model returns the index of the first occurrence, and Length(I) when x
;; does not occur; ProofInit and ProofVerifyInit apply it only where x occurs exactly once
;; (indexes.lisp: cd7-position-of-committed-index).

(defun cd7-position (i x)
  (cond ((endp i) 0)
        ((equal (car i) x) 0)
        (t (+ 1 (cd7-position (cdr i) x)))))

;; ---------------------------------------------------------------------------------------------
;; The macro

(defun cd7-sym (name suffix)
  (declare (xargs :guard (and (symbolp name) (stringp suffix))))
  (intern-in-package-of-symbol (concatenate 'string (symbol-name name) suffix) name))

;; (cd7-def-recompute NAME :add ADD :smul SMUL :neg NEG :identity IDENTITY) defines
;;   NAME-DOT-ACC, NAME-DOT  A.2.2 dot(P, x) = P[0] * x[0] + ... + P[n-1] * x[n-1], summed
;;                           left to right; dot((), ()) = Identity_G1;
;;   NAME-C-TILDES           the commitment loop of A.5.7.4;
;;   NAME                    the initialization of A.5.7.4: (list T1 T2 C_tildes).
;; ADD, SMUL, NEG are function symbols: (ADD P Q) = P + Q, (SMUL P s) = P * s (point first, as
;; the text writes it), (NEG P) = -P; IDENTITY is a term for Identity_G1.
(defmacro cd7-def-recompute (name &key add smul neg identity)
  (let ((dot-acc (cd7-sym name "-DOT-ACC"))
        (dot (cd7-sym name "-DOT"))
        (c-tildes (cd7-sym name "-C-TILDES")))
    `(progn
       ;; A.2.2 dot, the accumulation of P[1] * x[1], ... onto ACC.
       (defun ,dot-acc (acc ps xs)
         (if (endp ps)
             acc
           (,dot-acc (,add acc (,smul (car ps) (car xs))) (cdr ps) (cdr xs))))

       ;; A.2.2 dot(P, x).
       (defun ,dot (ps xs)
         (if (endp ps)
             ,identity
           (,dot-acc (,smul (car ps) (car xs)) (cdr ps) (cdr xs))))

       ;; A.5.7.4, "// Commitment Initialization", the loop over b = 0, ..., N - 1:
       ;;   k = position(undisclosed_indexes, commitment_indexes[b])
       ;;   C_tildes.append(Y_0 * m_hats[k] + Y_1 * s_hats[b] - commitments[b] * c)
       ;; The loop runs over commitment_indexes, commitments and s_hats in step; ProofVerifyInit
       ;; has checked that each has N entries (Length(commitment_indexes) != N, and
       ;; valid_proof_tuple for the other two).
       (defun ,c-tildes (commitment-indexes commitments s-hats undisclosed-indexes m-hats c
                                            y0 y1)
         (if (endp commitment-indexes)
             nil
           (let ((k (cd7-position undisclosed-indexes (car commitment-indexes))))
             (cons (,add (,add (,smul y0 (nth k m-hats))
                               (,smul y1 (car s-hats)))
                         (,neg (,smul (car commitments) c)))
                   (,c-tildes (cdr commitment-indexes) (cdr commitments) (cdr s-hats)
                              undisclosed-indexes m-hats c y0 y1)))))

       ;; A.5.7.4 ProofVerifyInit, "// Initialization" and "// Commitment Initialization",
       ;; after the input validation and with the values it obtains from elsewhere as inputs:
       ;; P1 (the ciphersuite's), Q_1 = generators[0], msg_generators = generators[1..L],
       ;; (Y_0, Y_1) = commitment_generators(api_id), domain = calculate_domain(...), and
       ;; PROOF, the parsed proof tuple (A_bar, B_bar, D, e_hat, r1_hat, r3_hat, m_hats, N,
       ;; commitments, s_hats, c) of A.6.2.4.5. Returns (list T1 T2 C_tildes).
       (defun ,name (p1 q1 msg-generators y0 y1 domain disclosed-messages disclosed-indexes
                        commitment-indexes proof)
         (let* ((a-bar (nth 0 proof))
                (b-bar (nth 1 proof))
                (d (nth 2 proof))
                (e-hat (nth 3 proof))
                (r1-hat (nth 4 proof))
                (r3-hat (nth 5 proof))
                (m-hats (nth 6 proof))
                (commitments (nth 8 proof))
                (s-hats (nth 9 proof))
                (c (nth 10 proof))
                ;; U = Length(m_hats), R = Length(disclosed_indexes), L = R + U
                (l (+ (len disclosed-indexes) (len m-hats)))
                ;; undisclosed_indexes = complement(disclosed_indexes, L)
                (undisclosed-indexes (mm-complement disclosed-indexes l))
                ;; T1 = B_bar * c + A_bar * e_hat + D * r1_hat
                (t1 (,add (,add (,smul b-bar c) (,smul a-bar e-hat)) (,smul d r1-hat)))
                ;; Bv = P1 + Q_1 * domain
                ;;      + dot(select(msg_generators, disclosed_indexes), disclosed_messages)
                (bv (,add (,add p1 (,smul q1 domain))
                          (,dot (mm-select msg-generators disclosed-indexes)
                                disclosed-messages)))
                ;; T2 = Bv * c + D * r3_hat
                ;;      + dot(select(msg_generators, undisclosed_indexes), m_hats)
                (t2 (,add (,add (,smul bv c) (,smul d r3-hat))
                          (,dot (mm-select msg-generators undisclosed-indexes) m-hats)))
                (c-tildes (,c-tildes commitment-indexes commitments s-hats
                                     undisclosed-indexes m-hats c y0 y1)))
           (list t1 t2 c-tildes))))))

;; ---------------------------------------------------------------------------------------------
;; The operations of G1 (A.2.5, A.2.7): the curve model's (../curve/model.lisp, G-1), on
;; the one carrier of every book (mm-g1p; g1-pointp is its etsi/encoding.lisp name).
;;
;; (cd7-g1-add p q) = (mm-g1-add p q): P + Q;  (cd7-g1-smul p s) = (mm-g1-mul p s): P * s;
;; (cd7-g1-neg p) = (mm-g1-neg p): -P. The cd7- names are aliases (macros, and macro aliases
;; for theories).
;;
;; The CD-7 theorems use only closure (each returns a point of G1), proved below under this
;; book's names: they are about the procedure, not the algebra (the algebra of Recompute is in
;; curve/algebra.lisp, for CD-9 and CD-10), so they hold for every interpretation, in
;; particular BLS12-381's G1. The model's laws (theory CURVE-LAWS) are disabled.

(defmacro cd7-g1-add (p q) (list 'mm-g1-add p q))
(add-macro-alias cd7-g1-add mm-g1-add)

(defmacro cd7-g1-smul (p s) (list 'mm-g1-mul p s))
(add-macro-alias cd7-g1-smul mm-g1-mul)

(defmacro cd7-g1-neg (p) (list 'mm-g1-neg p))
(add-macro-alias cd7-g1-neg mm-g1-neg)

(defthm g1-pointp-of-cd7-g1-add
  (g1-pointp (cd7-g1-add p q))
  :hints (("Goal" :in-theory (enable curve-g1p-of-add))))

(defthm g1-pointp-of-cd7-g1-smul
  (g1-pointp (cd7-g1-smul p s))
  :hints (("Goal" :in-theory (enable curve-g1p-of-mul))))

(defthm g1-pointp-of-cd7-g1-neg
  (g1-pointp (cd7-g1-neg p))
  :hints (("Goal" :in-theory (enable curve-g1p-of-neg))))

;; Recompute for the theorems.
(cd7-def-recompute cd7-recompute
                   :add cd7-g1-add :smul cd7-g1-smul :neg cd7-g1-neg
                   :identity (identity-g1))

;; ---------------------------------------------------------------------------------------------
;; Shape of the result

(defthm g1-pointp-of-cd7-recompute-dot-acc
  (implies (g1-pointp acc)
           (g1-pointp (cd7-recompute-dot-acc acc ps xs))))

(defthm g1-pointp-of-cd7-recompute-dot
  (g1-pointp (cd7-recompute-dot ps xs)))

(defthm in-g1-of-cd7-recompute-c-tildes
  (in-g1 (cd7-recompute-c-tildes commitment-indexes commitments s-hats undisclosed-indexes
                                 m-hats c y0 y1)))

(defthm len-of-cd7-recompute-c-tildes
  (equal (len (cd7-recompute-c-tildes commitment-indexes commitments s-hats
                                      undisclosed-indexes m-hats c y0 y1))
         (len commitment-indexes)))

(defthm true-listp-of-cd7-recompute-c-tildes
  (true-listp (cd7-recompute-c-tildes commitment-indexes commitments s-hats
                                      undisclosed-indexes m-hats c y0 y1)))

;; T1, T2 and every C_tilde are points of G1 (the in_g1 check of A.5.7.5 on them passes).
(defthm cd7-recompute-shape
  (let ((res (cd7-recompute p1 q1 msg-generators y0 y1 domain disclosed-messages
                            disclosed-indexes commitment-indexes proof)))
    (and (true-listp res)
         (equal (len res) 3)
         (g1-pointp (car res))
         (g1-pointp (nth 1 res))
         (in-g1 (nth 2 res))
         (true-listp (nth 2 res))
         (equal (len (nth 2 res)) (len commitment-indexes)))))
