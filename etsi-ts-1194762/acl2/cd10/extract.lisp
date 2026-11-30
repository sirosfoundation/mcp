; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; CD-10, the extractor: the values that the extraction theorem
; (extraction.lisp) computes from two proofs of the ETSI profile "BBS with Committed
; Disclosures" (TS 119 476-2 Annex A: A.5.6.5, A.5.7.3, A.5.7.4), and the verifier's values
; the theorem is stated with.
;
; The plain-language statement (CD-10):
;   "Extraction from the pseudocode. Two proofs π, π′ that ProofVerify accepts for the same
;    inputs (PK, header, ph, disclosed messages, commitments, types, disclosure pattern), with
;    the same A_bar, B_bar, D, the same values ProofVerifyInit recomputes (T1, T2, C̃) and
;    different challenges c ≠ c′: with W = octets_to_pubkey(PK) = x·BP2 and the explicit values
;    e = (ê − ê′)/(c − c′), r1 = (r̂1′ − r̂1)/(c − c′), r3 = (r̂3′ − r̂3)/(c − c′),
;    m_k = (m̂_k − m̂′_k)/(c − c′), s_b = (ŝ_b − ŝ′_b)/(c − c′), and mf the full scalar vector
;    (disclosed scalars at disclosed indexes, m_k at the k-th undisclosed index): every
;    commitment is Y_0·mf[commitment_indexes[b]] + Y_1·s_b, and one of (i) A* = A_bar·(r3/r1)
;    is not the identity and satisfies CoreVerify's pairing equation with e on mf;
;    (ii) e ≡ −x; (iii) P1 + Q_1·domain + Σ H_i·mf_i is the identity. Special soundness,
;    about the procedures."
;
; Functions (each value mod r; inverse(s) is mm-inverse, A.2.7; a parsed proof PR is the
; tuple (A_bar, B_bar, D, e_hat, r1_hat, r3_hat, m_hats, N, commitments, s_hats, c) of
; A.6.2.4.5 that octets_to_proof returns, field i being (nth i PR)):
;   cd10-extract-scalar (x, x', c, c')    (x − x′) · inverse(c − c′) mod r;
;   cd10-extract-scalars                  the same entrywise on two vectors;
;   cd10-extract-e (PR, PR′)              e   = (ê − ê′)/(c − c′);
;   cd10-extract-r1 (PR, PR′)             r1  = (r̂1′ − r̂1)/(c − c′);
;   cd10-extract-r3 (PR, PR′)             r3  = (r̂3′ − r̂3)/(c − c′);
;   cd10-extract-m (PR, PR′)              m_k = (m̂_k − m̂′_k)/(c − c′), k = 0, ..., U − 1;
;   cd10-extract-s (PR, PR′)              s_b = (ŝ_b − ŝ′_b)/(c − c′), b = 0, ..., N − 1;
;   cd10-extract-a (PR, PR′)              A*  = A_bar · (r3 · inverse(r1) mod r);
;   cd10-full-scalars (ds, D_idx, m, L)   mf, the vector of length L with mf[D_idx[a]] = ds[a]
;                                         (the disclosed scalars) and mf[J[k]] = m[k] for
;                                         J = complement(D_idx, L) (the undisclosed indexes,
;                                         A.5.3.1.1);
;   cd10-init-res                         init_res = ProofVerifyInit(PK, octets_to_proof(proof),
;                                         generators, header, disclosed_scalars,
;                                         disclosed_indexes, commitment_indexes, api_id), the
;                                         call CoreProofVerify makes from ProofVerify
;                                         (A.5.5.5, A.5.6.5, A.5.7.4): (A_bar, B_bar, D, T1, T2,
;                                         domain, C_tildes);
;   cd10-checks-and-pairing               ProofVerify's acceptance without its challenge
;                                         equation: the checks of cd7-verify-checks and the
;                                         pairing check of A.5.6.5 (cd7-pairing-ok on A_bar,
;                                         B_bar of the parse and W = octets_to_pubkey(PK)).
;                                         By cd7-proof-verify-accepts (CD-7), ProofVerify
;                                         returns VALID exactly when this holds and the
;                                         parse's challenge is the hash of c_octs.
; Theorems (the conventions of mf, cd7-expand-at-index's form):
;   cd10-len-of-full-scalars, cd10-nth-of-full-scalars, cd10-full-scalars-at-disclosed-index
;   (mf[D_idx[a]] = ds[a]), cd10-full-scalars-at-undisclosed-index (mf[J[k]] = m[k]),
;   cd10-len-of-extract-scalars, cd10-nth-of-extract-scalars.

(in-package "ETSI-CD")

(include-book "../curve/pairing")
(local (include-book "std/lists/nth" :dir :system))

;; ---------------------------------------------------------------------------------------------
;; The extracted scalars (the signs of A.5.7.3: e_hat = e~ + e c,
;; r1_hat = r1~ - r1 c, r3_hat = r3~ - r3 c, m_hat = m~ + m c, s_hat = s~ + s c)

;; (x - x') / (c - c') mod r.
(defun cd10-extract-scalar (x x2 c c2)
  (mod (* (- x x2) (mm-inverse (- c c2))) *mm-r*))

;; The same entrywise: ((xs[i] - xs2[i]) / (c - c') mod r)_i, of the length of XS.
(defun cd10-extract-scalars (xs xs2 c c2)
  (if (endp xs)
      nil
    (cons (cd10-extract-scalar (car xs) (car xs2) c c2)
          (cd10-extract-scalars (cdr xs) (cdr xs2) c c2))))

;; e = (e_hat - e_hat') / (c - c')
(defun cd10-extract-e (pr pr2)
  (cd10-extract-scalar (nth 3 pr) (nth 3 pr2) (nth 10 pr) (nth 10 pr2)))

;; r1 = (r1_hat' - r1_hat) / (c - c')
(defun cd10-extract-r1 (pr pr2)
  (cd10-extract-scalar (nth 4 pr2) (nth 4 pr) (nth 10 pr) (nth 10 pr2)))

;; r3 = (r3_hat' - r3_hat) / (c - c')
(defun cd10-extract-r3 (pr pr2)
  (cd10-extract-scalar (nth 5 pr2) (nth 5 pr) (nth 10 pr) (nth 10 pr2)))

;; m_k = (m_hats[k] - m_hats'[k]) / (c - c'), k = 0, ..., U - 1 (U = Length(m_hats))
(defun cd10-extract-m (pr pr2)
  (cd10-extract-scalars (nth 6 pr) (nth 6 pr2) (nth 10 pr) (nth 10 pr2)))

;; s_b = (s_hats[b] - s_hats'[b]) / (c - c'), b = 0, ..., N - 1
(defun cd10-extract-s (pr pr2)
  (cd10-extract-scalars (nth 9 pr) (nth 9 pr2) (nth 10 pr) (nth 10 pr2)))

;; A* = A_bar * (r3 / r1) = A_bar * (r3 * r1^-1 mod r)
(defun cd10-extract-a (pr pr2)
  (mm-g1-mul (nth 0 pr)
             (mod (* (cd10-extract-r3 pr pr2) (mm-inverse (cd10-extract-r1 pr pr2))) *mm-r*)))

;; ---------------------------------------------------------------------------------------------
;; The full scalar vector mf

;; mf[x], ..., mf[L - 1] for undisclosed indexes J: the disclosed scalar ds[position(D_idx, t)]
;; at a disclosed index t, else m[position(J, t)] (A.2.2 position; t = J[k] for
;; k = position(J, t) when t is undisclosed).
(defun cd10-full-scalars-loop (ds d-idx m j x l)
  (declare (xargs :measure (nfix (- (nfix l) (nfix x)))))
  (if (or (not (natp x)) (not (natp l)) (>= x l))
      nil
    (cons (if (member-equal x d-idx)
              (nth (cd7-position d-idx x) ds)
            (nth (cd7-position j x) m))
          (cd10-full-scalars-loop ds d-idx m j (+ 1 x) l))))

;; mf = (mf[0], ..., mf[L - 1]): the disclosed scalars DS at the disclosed indexes D-IDX, M[k]
;; at the k-th undisclosed index J[k], J = complement(D_idx, L) (A.5.3.1.1).
(defun cd10-full-scalars (ds d-idx m l)
  (cd10-full-scalars-loop ds d-idx m (mm-complement d-idx l) 0 l))

;; ---------------------------------------------------------------------------------------------
;; The verifier's values

;; init_res of ProofVerifyInit (A.5.7.4) as CoreProofVerify (A.5.6.5) calls it from ProofVerify
;; (A.5.5.5): on proof_result = octets_to_proof(proof), generators = create_generators(L + 1,
;; api_id), disclosed_scalars = messages_to_scalars(disclosed_messages, select(message_types,
;; disclosed_indexes), api_id) and (disclosed_indexes, commitment_indexes) =
;; disclosure_indexes(message_disclosures, L), L = Length(message_disclosures). When ProofVerify's
;; checks pass it is (A_bar, B_bar, D, T1, T2, domain, C_tildes) (cd7-proof-verify-init-value).
(defun cd10-init-res (pk proof header disclosed-messages message-types message-disclosures)
  (let* ((l (len message-disclosures))
         (indexes (mm-disclosure-indexes message-disclosures l))
         (disclosed-indexes (car indexes))
         (commitment-indexes (cadr indexes))
         (disclosed-scalars (mm-messages-to-scalars disclosed-messages
                                                    (mm-select message-types disclosed-indexes)
                                                    *mm-api-id*)))
    (cd7-proof-verify-init pk (octets-to-proof proof)
                           (mm-create-generators (+ l 1) *mm-api-id*)
                           header disclosed-scalars disclosed-indexes commitment-indexes
                           *mm-api-id*)))

;; ProofVerify (A.5.5.5) without its challenge equation: every check of cd7-verify-checks
;; (ProofVerify's, CoreProofVerify's, ProofVerifyInit's that are not implied by others) and the
;; pairing check of CoreProofVerify (A.5.6.5), h(A_bar, W) * h(B_bar, -BP2) = Identity_GT with
;; W = octets_to_pubkey(PK). cd7-proof-verify-accepts (CD-7): ProofVerify returns VALID iff
;; this holds and proof_result.challenge = hash_to_scalar(c_octs, proof_challenge_dst), where
;; proof_challenge_dst = api_id || "COM_DIS_ETSI_PROOF_V1_H2S_" (A.5.2.1).
(defun cd10-checks-and-pairing (pk proof header ph disclosed-messages commitments message-types
                                   message-disclosures)
  (and (cd7-verify-checks pk proof header ph disclosed-messages commitments message-types
                          message-disclosures)
       (let ((proof-result (octets-to-proof proof)))
         (cd7-pairing-ok (nth 0 proof-result) (nth 1 proof-result) (mm-octets-to-pubkey pk)))))

;; ---------------------------------------------------------------------------------------------
;; The alternatives of CD-10 (a statement helper of DR-TOP (A))

;; The disjunction of cd10-extraction (extraction.lisp), with its values: (i) A* is not
;; Identity_G1 and (A*, e) satisfies CoreVerify's pairing equation on mf with W =
;; octets_to_pubkey(PK); (ii) e = -x mod r; (iii) P1 + Q_1 * domain + dot(msg_generators, mf) =
;; Identity_G1. X is the integer of cd10-extraction's hypothesis W = BP2 * x.
;; cd10-extraction-alternatives (extraction.lisp) restates cd10-extraction with it.
(defun cd10-alternatives (pk proof proof2 header disclosed-messages message-types
                             message-disclosures x)
  (let* ((l (len message-disclosures))
         (indexes (mm-disclosure-indexes message-disclosures l))
         (disclosed-indexes (car indexes))
         (disclosed-scalars (mm-messages-to-scalars disclosed-messages
                                                    (mm-select message-types disclosed-indexes)
                                                    *mm-api-id*))
         (pr (octets-to-proof proof))
         (pr2 (octets-to-proof proof2))
         (w (mm-octets-to-pubkey pk))
         (generators (mm-create-generators (+ l 1) *mm-api-id*))
         (q1 (nth 0 generators))
         (msg-generators (mm-slice generators 1 l))
         (domain (mm-calculate-domain pk q1 msg-generators header *mm-api-id*))
         ;; the extracted values
         (e (cd10-extract-e pr pr2))
         (mf (cd10-full-scalars disclosed-scalars disclosed-indexes (cd10-extract-m pr pr2) l))
         (a* (cd10-extract-a pr pr2))
         ;; CoreVerify's B on mf (A.5.6.3)
         (b-mf (mm-g1-add (mm-g1-add (mm-g1-p1) (mm-g1-mul q1 domain))
                          (mm-dot msg-generators mf))))
    (or
     ;; (i) (A*, e) satisfies CoreVerify's equation on mf, A* != Identity_G1
     (and (not (equal a* (mm-g1-identity)))
          (equal (mm-gt-mul (mm-pairing a* w)
                            (mm-pairing (mm-g1-sub (mm-g1-mul a* e) b-mf)
                                        (mm-g2-bp2)))
                 (mm-gt-identity)))
     ;; (ii) e = -x mod r
     (equal e (mod (- x) *mm-r*))
     ;; (iii) P1 + Q_1 * domain + dot(msg_generators, mf) = Identity_G1
     (equal b-mf (mm-g1-identity)))))

;; ---------------------------------------------------------------------------------------------
;; Conventions

(defthm cd10-len-of-extract-scalars
  (equal (len (cd10-extract-scalars xs xs2 c c2))
         (len xs)))

(local
 (defun cd10-nth-ind (k xs xs2)
   (if (or (zp k) (endp xs))
       (list k xs xs2)
     (cd10-nth-ind (- k 1) (cdr xs) (cdr xs2)))))

(defthm cd10-nth-of-extract-scalars
  (implies (and (natp k) (< k (len xs)))
           (equal (nth k (cd10-extract-scalars xs xs2 c c2))
                  (cd10-extract-scalar (nth k xs) (nth k xs2) c c2)))
  :hints (("Goal" :induct (cd10-nth-ind k xs xs2)
           :in-theory (disable cd10-extract-scalar))))

(local
 (defun cd10-nat-ind (x y)
   (declare (xargs :measure (nfix y)))
   (if (zp y) x (cd10-nat-ind (+ 1 x) (- y 1)))))

(local
 (defthm nth-of-full-scalars-loop
   (implies (and (natp x) (natp l) (natp y) (< (+ x y) l))
            (equal (nth y (cd10-full-scalars-loop ds d-idx m j x l))
                   (if (member-equal (+ x y) d-idx)
                       (nth (cd7-position d-idx (+ x y)) ds)
                     (nth (cd7-position j (+ x y)) m))))
   :hints (("Goal" :induct (cd10-nat-ind x y)
            :expand ((cd10-full-scalars-loop ds d-idx m j x l))))))

(local
 (defthm len-of-full-scalars-loop
   (implies (and (natp x) (natp l))
            (equal (len (cd10-full-scalars-loop ds d-idx m j x l))
                   (nfix (- l x))))))

(defthm cd10-len-of-full-scalars
  (implies (natp l)
           (equal (len (cd10-full-scalars ds d-idx m l)) l)))

(defthm true-listp-of-cd10-full-scalars
  (true-listp (cd10-full-scalars ds d-idx m l)))

(defthm cd10-nth-of-full-scalars
  (implies (and (natp l) (natp y) (< y l))
           (equal (nth y (cd10-full-scalars ds d-idx m l))
                  (if (member-equal y d-idx)
                      (nth (cd7-position d-idx y) ds)
                    (nth (cd7-position (mm-complement d-idx l) y) m))))
  :hints (("Goal" :use (:instance nth-of-full-scalars-loop
                                  (x 0) (j (mm-complement d-idx l)))
           :in-theory (disable nth-of-full-scalars-loop mm-complement))))

(in-theory (disable cd10-full-scalars))

(local
 (defthm member-of-nth
   (implies (and (natp k) (< k (len i)))
            (member-equal (nth k i) i))))

;; mf[D_idx[a]] = ds[a]: the disclosed scalars at the disclosed indexes.
(defthm cd10-full-scalars-at-disclosed-index
  (implies (and (mm-valid-indexes-loop d-idx l)
                (natp l)
                (natp a)
                (< a (len d-idx)))
           (equal (nth (nth a d-idx) (cd10-full-scalars ds d-idx m l))
                  (nth a ds)))
  :hints (("Goal" :use (:instance mm-valid-indexes-loop-nth (idx d-idx) (b a)))))

;; mf[J[k]] = m[k] for J = complement(D_idx, L): m_k at the k-th undisclosed index.
(defthm cd10-full-scalars-at-undisclosed-index
  (implies (and (natp l)
                (natp k)
                (< k (len (mm-complement d-idx l))))
           (equal (nth (nth k (mm-complement d-idx l)) (cd10-full-scalars ds d-idx m l))
                  (nth k m)))
  :hints (("Goal" :use ((:instance mm-valid-indexes-loop-nth
                                   (idx (mm-complement d-idx l)) (b k))
                        (:instance mm-complement-member
                                   (y (nth k (mm-complement d-idx l))) (i d-idx)))
           :in-theory (disable mm-complement mm-complement-member))))
