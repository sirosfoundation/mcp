; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; CD-7: the prover's computation of the ETSI profile "BBS with Committed Disclosures"
; (TS 119 476-2 Annex A), ProofInit (A.5.7.2) from "// Initialization" on, and ProofFinalize's
; responses and proof tuple (A.5.7.3), the counterpart of recompute.lisp for the Prover.
;
; The body is written once, in the macro cd7-def-prover, over the group operations of G1 (as
; cd7-def-recompute: point addition, scalar multiplication, negation, the identity, A.2.2 dot)
; and over the scalar field (the modulus r and inverse(s), A.2.4, A.2.7), and instantiated
; below (cd7) with the abstract operations of recompute.lisp and scalars mod *mm-r* with
; mm-inverse, giving cd7-proof-init-body, cd7-proof-init-c-tildes, cd7-responses and
; cd7-finalize-tuple, which cd7-proof-init and cd7-proof-finalize (proof-gen.lisp) call and
; the CD-7 theorems are about.
;
; Input validation stays outside the macro, in cd7-proof-init and cd7-proof-finalize, as for
; Recompute (recompute.lisp): the checks on the signature, the vectors, the generators and the
; indexes, calculate_domain and commitment_generators. Their results are inputs of the body.

(in-package "ETSI-CD")

(include-book "recompute")
(include-book "../mm/group")

;; (cd7-def-prover NAME :add ADD :smul SMUL :neg NEG :identity IDENTITY :dot DOT :r R
;;                 :inv INV) defines
;;   NAME-PROOF-INIT-C-TILDES  the commitment loop of A.5.7.2;
;;   NAME-PROOF-INIT-BODY      ProofInit (A.5.7.2) after its input validation;
;;   NAME-RESPONSES            the response loops of A.5.7.3;
;;   NAME-FINALIZE-TUPLE       ProofFinalize's responses and the proof tuple it serializes
;;                             (A.5.7.3).
;; ADD, SMUL, NEG are function symbols and IDENTITY a term, as for cd7-def-recompute; DOT is a
;; function symbol for A.2.2 dot(P, x) (the NAME-DOT of a cd7-def-recompute instance over the
;; same operations); R is a term for the scalar modulus r and INV a function symbol for
;; inverse(s) (A.2.7). Scalar arithmetic is mod R (A.2.4: "Operations on scalars of Z_r
;; (including inverse(s)) are performed in the finite field modulo r").
(defmacro cd7-def-prover (name &key add smul neg identity dot r inv)
  (let ((c-tildes (cd7-sym name "-PROOF-INIT-C-TILDES"))
        (body (cd7-sym name "-PROOF-INIT-BODY"))
        (responses (cd7-sym name "-RESPONSES"))
        (finalize-tuple (cd7-sym name "-FINALIZE-TUPLE")))
    `(progn
       ;; A.5.7.2, "// Commitment Initialization", the loop over b = 0, ..., N - 1:
       ;;   k = position(undisclosed_indexes, commitment_indexes[b])
       ;;   C_tildes.append(Y_0 * m_tildes[k] + Y_1 * s_tildes[b])
       (defun ,c-tildes (commitment-indexes s-tildes undisclosed-indexes m-tildes y0 y1)
         (if (endp commitment-indexes)
             nil
           (let ((k (cd7-position undisclosed-indexes (car commitment-indexes))))
             (cons (,add (,smul y0 (nth k m-tildes))
                         (,smul y1 (car s-tildes)))
                   (,c-tildes (cdr commitment-indexes) (cdr s-tildes)
                              undisclosed-indexes m-tildes y0 y1)))))

       ;; A.5.7.2 ProofInit, after "// Input Validation": the unpacking of random_scalars,
       ;; "// Initialization" and "// Commitment Initialization", with the values ProofInit
       ;; obtains from elsewhere as inputs: P1 (the ciphersuite's), Q_1 = generators[0],
       ;; msg_generators = generators[1..L], domain = calculate_domain(...) (after the check that
       ;; it did not fail), COMMITMENT-GENS = commitment_generators(api_id) (checked here, where
       ;; the text checks it), (A, e) = signature. Returns (list A_bar B_bar D T1 T2 domain
       ;; C_tildes), INVALID when A_bar, B_bar or D is the identity, or the failure of
       ;; commitment_generators.
       (defun ,body (p1 q1 msg-generators domain messages undisclosed-indexes
                        commitment-indexes a e random-scalars s-tildes commitment-gens)
         (let* ((u (len undisclosed-indexes))
                ;; (r1, r2, e_tilde, r1_tilde, r3_tilde) = random_scalars[0..4]
                (r1 (nth 0 random-scalars))
                (r2 (nth 1 random-scalars))
                (e-tilde (nth 2 random-scalars))
                (r1-tilde (nth 3 random-scalars))
                (r3-tilde (nth 4 random-scalars))
                ;; m_tildes = random_scalars[5..U+4]
                (m-tildes (mm-slice random-scalars 5 (+ u 4)))
                ;; B = P1 + Q_1 * domain + dot(msg_generators, messages)
                (b (,add (,add p1 (,smul q1 domain))
                         (,dot msg-generators messages)))
                ;; D = B * r2
                (d (,smul b r2))
                ;; A_bar = A * (r1 * r2), r1 * r2 a product of scalars, mod r
                (a-bar (,smul a (mod (* r1 r2) ,r)))
                ;; B_bar = D * r1 - A_bar * e
                (b-bar (,add (,smul d r1) (,neg (,smul a-bar e)))))
           ;; IF A_bar == Identity_G1 OR B_bar == Identity_G1 OR D == Identity_G1
           ;;   RETURN INVALID
           (if (or (equal a-bar ,identity)
                   (equal b-bar ,identity)
                   (equal d ,identity))
               :invalid
             ;; T1 = A_bar * e_tilde + D * r1_tilde
             ;; T2 = D * r3_tilde + dot(select(msg_generators, undisclosed_indexes), m_tildes)
             (let ((t1 (,add (,smul a-bar e-tilde) (,smul d r1-tilde)))
                   (t2 (,add (,smul d r3-tilde)
                             (,dot (mm-select msg-generators undisclosed-indexes) m-tildes))))
               ;; IF commitment_gens is INVALID RETURN INVALID
               (if (mm-failp commitment-gens)
                   commitment-gens
                 ;; (Y_0, Y_1) = commitment_gens; RETURN (A_bar, B_bar, D, T1, T2, domain,
                 ;; C_tildes)
                 (list a-bar b-bar d t1 t2 domain
                       (,c-tildes commitment-indexes s-tildes undisclosed-indexes m-tildes
                                  (nth 0 commitment-gens) (nth 1 commitment-gens))))))))

       ;; A.5.7.3, the loops "m_tildes[k] + undisclosed_messages[k] * challenge" (k < U) and
       ;; "s_tildes[b] + commitment_rands[b] * challenge" (b < N), mod r.
       (defun ,responses (tildes xs c)
         (if (endp xs)
             nil
           (cons (mod (+ (car tildes) (* (car xs) c)) ,r)
                 (,responses (cdr tildes) (cdr xs) c))))

       ;; A.5.7.3 ProofFinalize, after "// Input Validation": the unpacking of init_res and
       ;; random_scalars, "// Responses", and the proof tuple of "// Serialization" (A.6.2.4.5
       ;; order) that proof_to_octets serializes.
       (defun ,finalize-tuple (init-res challenge e-value random-scalars undisclosed-messages
                                        commitments commitment-rands s-tildes)
         (let* ((u (len undisclosed-messages))
                (r1 (nth 0 random-scalars))
                (r2 (nth 1 random-scalars))
                (e-tilde (nth 2 random-scalars))
                (r1-tilde (nth 3 random-scalars))
                (r3-tilde (nth 4 random-scalars))
                (m-tildes (mm-slice random-scalars 5 (+ u 4)))
                ;; r3 = inverse(r2)
                (r3 (,inv r2)))
           ;; (A_bar, B_bar, D, e_hat, r1_hat, r3_hat, m_hats, N, commitments, s_hats,
           ;;  challenge)
           (list (nth 0 init-res) (nth 1 init-res) (nth 2 init-res)
                 ;; e_hat = e_tilde + e_value * challenge
                 (mod (+ e-tilde (* e-value challenge)) ,r)
                 ;; r1_hat = r1_tilde - r1 * challenge
                 (mod (- r1-tilde (* r1 challenge)) ,r)
                 ;; r3_hat = r3_tilde - r3 * challenge
                 (mod (- r3-tilde (* r3 challenge)) ,r)
                 (,responses m-tildes undisclosed-messages challenge)
                 (len commitments)
                 commitments
                 (,responses s-tildes commitment-rands challenge)
                 challenge))))))

;; The prover's computation for the theorems (proof-gen.lisp): the abstract operations of G1
;; of recompute.lisp (whose results are points of the challenge input's carrier), A.2.2 dot
;; as Recompute computes it, scalars mod r and mm-inverse (mm/group.lisp).
(cd7-def-prover cd7
                :add cd7-g1-add :smul cd7-g1-smul :neg cd7-g1-neg
                :identity (identity-g1) :dot cd7-recompute-dot
                :r *mm-r* :inv mm-inverse)
