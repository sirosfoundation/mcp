; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Annex A of ETSI TS 119 476-2, clauses A.7.3.2 to A.7.3.6: the generic range proof (bases
; and digits, digit commitments, bit proofs, range_proof_gen, range_proof_verify,
; range_challenge, the proof encoding and its parse). Definitions only; the statements RP-1 to
; RP-7 are about these functions.
;
; Model conventions (see ../envelope/encoding.lisp for the representation):
;  - Points are the one curve model's (G-1, ../../curve/model.lisp through
;    ../../mm/group.lisp): P + Q is mm-g1-add, P * s is mm-g1-mul, P - Q is mm-g1-sub.
;  - Scalars are integers; A.2.4: "Operations on scalars of Z_r (including inverse(s)) are
;    performed in the finite field modulo r", so every scalar the text computes with + - *
;    is reduced mod r here (mm-g1-mul reads its scalar mod r anyway). The bases and digits are
;    integers (A.7.3.2 computes them with integer arithmetic); used as scalars they are
;    canonical, since every base is below 2^32 < r (A.7.3.1).
;  - api_id is the profile's (A.7.1.1: every procedure of clause A.7 with api_id as a
;    parameter uses that value), *mm-api-id*; P = 48 and S = 32 (A.7.3.6).
;  - The instance parameters PLUGIN_ID, DST_CHALLENGE and DST_CHALLENGE_H2S (A.7.3.1 c),
;    A.7.3.5) are the explicit argument INST = (PLUGIN_ID DST_CHALLENGE DST_CHALLENGE_H2S);
;    the date instance's is *dr-instance* (../date/plugin.lisp).
;  - Randomness: RNG is the sequence of get_random(expand_len) outputs that
;    calculate_random_scalars (A.6.2.1, mm-calculate-random-scalars) reads. range_proof_gen
;    (A.7.3.3) calls "digit_rands = calculate_random_scalars(k - 1)" and then, in its FOR loop
;    over the digits, "(rho, sigma, tau) = calculate_random_scalars(3)" once per digit, in
;    this order: the first k - 1 entries of RNG give the openings s_0 ... s_(k-2), and entries
;    k - 1 + 3i ... k + 1 + 3i give (rho_i, sigma_i, tau_i). For k = 1 the first call has
;    count 0 and draws nothing (the pseudocode's call with k - 1 = 0).
;  - The text's single FOR loop of range_proof_gen that appends to digit_commitments,
;    A_points, B_points and masks is modelled by one function per vector (the iterations do
;    not depend on each other); the response loop likewise. range_proof_verify's parse is the
;    function rp-parse-proof. These are the text's steps, in its order; nothing is added.

(in-package "ETSI-CD")

(include-book "../envelope/plugin")
(include-book "../../mm/interface")

;; ---------------------------------------------------------------------------------------------
;; A.7.3.6: RANGE_PROOF_MAGIC = "RGP" || u8(1), a parameter of range_proof_gen and
;; range_proof_verify (A.7.3.3, A.7.3.4).

(defconst *rp-magic* (append (mm-ascii "RGP") (list 1)))

;; A.7.3.6: length(proof) = 4 + S + k (P + 3 S) = 36 + 144 k.
(defun rp-proof-length (k)
  (+ 4 *mm-s-len* (* k (+ *mm-p-len* (* 3 *mm-s-len*)))))

;; The instance parameters (A.7.3.1 c), A.7.3.5).
(defun rp-inst-plugin-id (inst) (nth 0 inst))
(defun rp-inst-dst-challenge (inst) (nth 1 inst))
(defun rp-inst-dst-challenge-h2s (inst) (nth 2 inst))

;; binding = (env_context, name, params, lo, hi, D) (A.7.3.5).
(defun rp-binding-env-context (binding) (nth 0 binding))
(defun rp-binding-name (binding) (nth 1 binding))
(defun rp-binding-params (binding) (nth 2 binding))
(defun rp-binding-lo (binding) (nth 3 binding))
(defun rp-binding-hi (binding) (nth 4 binding))
(defun rp-binding-d (binding) (nth 5 binding))

;; ---------------------------------------------------------------------------------------------
;; A.7.3.2 range_bases(n)
;;
;;   IF n < 1: ABORT
;;   k = the integer such that 2^(k-1) <= n < 2^k
;;   bases = ()
;;   FOR i IN 0 UP TO k - 2: bases.append(2^i)
;;   bases.append(n - 2^(k-1) + 1)
;;   RETURN bases
;;
;; n is an integer (input "n, a positive integer"); the model ABORTs on any other value, as on
;; n < 1. For n >= 1, k is (integer-length n).

(defun rp-pow2-bases (i k)
  (declare (xargs :measure (nfix (- (- (ifix k) 1) (nfix i)))))
  (if (or (not (natp i)) (not (integerp k)) (> i (- k 2)))
      nil
    (cons (expt 2 i) (rp-pow2-bases (+ 1 i) k))))

(defun rp-range-bases (n)
  (if (or (not (integerp n)) (< n 1))
      :abort
    (let ((k (integer-length n)))
      (append (rp-pow2-bases 0 k)
              (list (+ (- n (expt 2 (- k 1))) 1))))))

;; ---------------------------------------------------------------------------------------------
;; A.7.3.2 range_digits(v, n)
;;
;;   IF v < 0 OR v > n: RETURN INVALID
;;   bases = range_bases(n); k = Length(bases)
;;   IF v < 2^(k-1): last = 0; rest = v
;;   ELSE:           last = 1; rest = v - bases[k-1]
;;   digits = ()
;;   FOR i IN 0 UP TO k - 2: digits.append(Floor(rest / 2^i) mod 2)
;;   digits.append(last)
;;   RETURN digits
;;
;; v is a non-negative integer (input) and n a positive integer; the text also checks v < 0.

(defun rp-binary-digits (i k rest)
  (declare (xargs :measure (nfix (- (- (ifix k) 1) (nfix i)))))
  (if (or (not (natp i)) (not (integerp k)) (> i (- k 2)))
      nil
    (cons (mod (floor rest (expt 2 i)) 2)
          (rp-binary-digits (+ 1 i) k rest))))

(defun rp-range-digits (v n)
  (if (or (< v 0) (> v n))
      :invalid
    (let ((bases (rp-range-bases n)))
      (if (eq bases :abort)
          :abort
        (let* ((k (len bases))
               (lastp (not (< v (expt 2 (- k 1)))))
               (last (if lastp 1 0))
               (rest (if lastp (- v (nth (- k 1) bases)) v)))
          (append (rp-binary-digits 0 k rest) (list last)))))))

;; ---------------------------------------------------------------------------------------------
;; A.7.3.5 range_challenge(binding, digit_commitments, A_points, B_points)
;;
;;   (env_context, name, params, lo, hi, D) = binding
;;   tr = Tr(DST_CHALLENGE; "plugin" = PLUGIN_ID,
;;           "plugin_index" = u16(env_context.plugin_index), "attribute" = name,
;;           "params" = params, "env" = env_digest(env_context), "nonce" = env_context.nonce,
;;           "lo" = u32(lo), "hi" = u32(hi), "D" = point_to_octets_E1(D),
;;           "Di" = serialize(digit_commitments), "A" = serialize(A_points),
;;           "B" = serialize(B_points))
;;   RETURN hash_to_scalar(tr, DST_CHALLENGE_H2S)
;;
;; serialize (A.6.2.4.2, mm-serialize) of a vector of points of G1 (each field typed G1); it
;; returns INVALID only for an element that is not a point of G1, which no caller passes. A
;; failure of Tr (ABORT, or the INVALID of serialize) is returned as such.
;; rp-challenge-input is the transcript tr (the local of the text), so that statements can
;; name it.

(defun rp-challenge-input (inst binding digit-commitments a-points b-points)
  (let ((ec (rp-binding-env-context binding)))
    (a7-tr* (rp-inst-dst-challenge inst)
            ("plugin" (rp-inst-plugin-id inst))
            ("plugin_index" (a7-u16 (a7-ec-plugin-index ec)))
            ("attribute" (rp-binding-name binding))
            ("params" (rp-binding-params binding))
            ("env" (a7-env-digest ec))
            ("nonce" (a7-ec-nonce ec))
            ("lo" (a7-u32 (rp-binding-lo binding)))
            ("hi" (a7-u32 (rp-binding-hi binding)))
            ("D" (mm-point-to-octets-e1 (rp-binding-d binding)))
            ("Di" (mm-serialize (mm-g1-fields digit-commitments)))
            ("A" (mm-serialize (mm-g1-fields a-points)))
            ("B" (mm-serialize (mm-g1-fields b-points))))))

(defun rp-range-challenge (inst binding digit-commitments a-points b-points)
  (let ((tr (rp-challenge-input inst binding digit-commitments a-points b-points)))
    (if (mm-failp tr)
        tr
      (mm-hash-to-scalar tr (rp-inst-dst-challenge-h2s inst)))))

;; ---------------------------------------------------------------------------------------------
;; A.7.3.6 proof encoding
;;
;;   proof = RANGE_PROOF_MAGIC || I2OSP(c, S) || digit_0 || ... || digit_(k-1)
;;   digit_i = point_to_octets_E1(D_i) || I2OSP(z_b_i, S) || I2OSP(z_s_i, S) || I2OSP(z_t_i, S)
;;
;; ZS is the vector of response triples (z_b_i z_s_i z_t_i). range_proof_gen builds the same
;; octets in its last loop ("proof = proof || point_to_octets_E1(digit_commitments[i]) ||
;; I2OSP(z_b, S) || I2OSP(z_s, S) || I2OSP(z_t, S)"). I2OSP of a scalar the text computes mod r
;; (canonical, below 256^S); its failure for larger integers is not modelled (as
;; ../../mm/hash.lisp).

(defun rp-digits-to-octets (ds zs)
  (if (endp ds)
      nil
    (append (mm-point-to-octets-e1 (car ds))
            (mm-i2osp (nth 0 (car zs)) *mm-s-len*)
            (mm-i2osp (nth 1 (car zs)) *mm-s-len*)
            (mm-i2osp (nth 2 (car zs)) *mm-s-len*)
            (rp-digits-to-octets (cdr ds) (cdr zs)))))

(defun rp-proof-to-octets (c ds zs)
  (append *rp-magic*
          (mm-i2osp c *mm-s-len*)
          (rp-digits-to-octets ds zs)))

;; ---------------------------------------------------------------------------------------------
;; A.7.3.3 range_proof_gen(n, v, s, binding): its steps

;; "partial = 0; FOR i IN 0 UP TO k - 2: partial = partial + bases[i] * digit_rands[i]"
;; (mod r), over the k - 1 random openings DIGIT-RANDS, paired with the first k - 1 bases.
(defun rp-partial (partial bases digit-rands)
  (if (endp digit-rands)
      partial
    (rp-partial (mod (+ partial (* (car bases) (car digit-rands))) *mm-r*)
                (cdr bases) (cdr digit-rands))))

;; "// Openings of the digit commitments":
;;   digit_rands = calculate_random_scalars(k - 1)
;;   partial = ...
;;   digit_rands.append((s - partial) * inverse(bases[k-1]))
(defun rp-digit-rands (bases s rng)
  (let* ((k (len bases))
         (digit-rands (mm-calculate-random-scalars (- k 1) rng))
         (partial (rp-partial 0 bases digit-rands)))
    (append digit-rands
            (list (mod (* (- s partial) (mm-inverse (nth (- k 1) bases))) *mm-r*)))))

;; "D_i = Y_0 * digits[i] + Y_1 * digit_rands[i]"; digit_commitments.append(D_i).
(defun rp-digit-commitments (digits digit-rands y0 y1)
  (if (endp digits)
      nil
    (cons (mm-g1-add (mm-g1-mul y0 (car digits)) (mm-g1-mul y1 (car digit-rands)))
          (rp-digit-commitments (cdr digits) (cdr digit-rands) y0 y1))))

;; "(rho, sigma, tau) = calculate_random_scalars(3)" once per digit, i = 0 ... k - 1, reading
;; the stream RNG in order; masks.append((rho, sigma, tau)).
(defun rp-masks (k rng)
  (if (zp k)
      nil
    (cons (mm-calculate-random-scalars 3 rng)
          (rp-masks (- k 1) (nthcdr 3 rng)))))

;; "A_points.append(Y_0 * rho + Y_1 * sigma)".
(defun rp-a-points (masks y0 y1)
  (if (endp masks)
      nil
    (cons (mm-g1-add (mm-g1-mul y0 (nth 0 (car masks))) (mm-g1-mul y1 (nth 1 (car masks))))
          (rp-a-points (cdr masks) y0 y1))))

;; "B_points.append(D_i * rho + Y_1 * tau)".
(defun rp-b-points (ds masks y1)
  (if (endp ds)
      nil
    (cons (mm-g1-add (mm-g1-mul (car ds) (nth 0 (car masks))) (mm-g1-mul y1 (nth 2 (car masks))))
          (rp-b-points (cdr ds) (cdr masks) y1))))

;; "// Challenge and responses", per digit i:
;;   (rho, sigma, tau) = masks[i]
;;   t = (1 - digits[i]) * digit_rands[i]
;;   z_b = rho + c * digits[i];  z_s = sigma + c * digit_rands[i];  z_t = tau + c * t
;; (all mod r). Result: the vector of triples (z_b z_s z_t).
(defun rp-responses (c digits digit-rands masks)
  (if (endp digits)
      nil
    (let* ((b (car digits))
           (s (car digit-rands))
           (rho (nth 0 (car masks)))
           (sigma (nth 1 (car masks)))
           (tau (nth 2 (car masks)))
           (tt (mod (* (- 1 b) s) *mm-r*)))
      (cons (list (mod (+ rho (* c b)) *mm-r*)
                  (mod (+ sigma (* c s)) *mm-r*)
                  (mod (+ tau (* c tt)) *mm-r*))
            (rp-responses c (cdr digits) (cdr digit-rands) (cdr masks))))))

;; A.7.3.3 range_proof_gen(n, v, s, binding)
;;
;;   digits = range_digits(v, n); IF digits is INVALID: RETURN INVALID
;;   bases = range_bases(n); k = Length(bases)
;;   commitment_gens = commitment_generators(api_id); IF INVALID: RETURN INVALID
;;   (Y_0, Y_1) = commitment_gens
;;   [openings, digit commitments and bit proof initialization, as above]
;;   c = range_challenge(binding, digit_commitments, A_points, B_points)
;;   proof = RANGE_PROOF_MAGIC || I2OSP(c, S) || [per digit, as above]
;;   RETURN proof
;;
;; An ABORT of a subroutine is returned as such (A.2.1).

(defun rp-range-proof-gen (inst n v s binding rng)
  (let ((digits (rp-range-digits v n)))
    (if (mm-failp digits)
        digits
      (let* ((bases (rp-range-bases n))
             (k (len bases))
             (commitment-gens (mm-commitment-generators *mm-api-id*)))
        (if (mm-failp commitment-gens)
            commitment-gens
          (let* ((y0 (nth 0 commitment-gens))
                 (y1 (nth 1 commitment-gens))
                 (digit-rands (rp-digit-rands bases s rng))
                 (ds (rp-digit-commitments digits digit-rands y0 y1))
                 (masks (rp-masks k (nthcdr (- k 1) rng)))
                 (a-points (rp-a-points masks y0 y1))
                 (b-points (rp-b-points ds masks y1))
                 (c (rp-range-challenge inst binding ds a-points b-points)))
            (if (mm-failp c)
                c
              (rp-proof-to-octets c ds (rp-responses c digits digit-rands masks)))))))))

;; ---------------------------------------------------------------------------------------------
;; A.7.3.4 range_proof_verify(C_prime, n, proof, binding): parsing
;;
;;   IF Length(proof) != 4 + S + k * (P + 3 * S): RETURN INVALID
;;   IF read(4) != RANGE_PROOF_MAGIC: RETURN INVALID
;;   c = OS2IP(read(S)); IF NOT canonical_scalar(c): RETURN INVALID
;;   FOR i IN 0 UP TO k - 1
;;     D_i = decode_G1(read(P), TRUE); IF D_i is INVALID: RETURN INVALID
;;     FOR j IN 0 UP TO 2: x = OS2IP(read(S)); IF NOT canonical_scalar(x): RETURN INVALID
;;   IF NOT at_end(): RETURN INVALID
;;
;; "range_proof_verify reads proof with the readers of clause A.7.1.2, starting at position
;; 0" (../envelope/encoding.lisp). Result: (c ds zs) or :INVALID; ZS the response triples.

;; "FOR j IN 0 UP TO 2": J canonical scalars. Result (xs rest) or :INVALID.
(defun rp-read-scalars (j rest)
  (if (zp j)
      (list nil rest)
    (mv-let (x rest1)
      (a7-read *mm-s-len* rest)
      (if (eq x :invalid)
          :invalid
        (let ((xi (mm-os2ip x)))
          (if (not (mm-canonical-scalar xi))
              :invalid
            (let ((more (rp-read-scalars (- j 1) rest1)))
              (if (eq more :invalid)
                  :invalid
                (list (cons xi (car more)) (cadr more))))))))))

;; "FOR i IN 0 UP TO k - 1": K digits. Result (ds zs rest) or :INVALID.
(defun rp-read-digits (k rest)
  (if (zp k)
      (list nil nil rest)
    (mv-let (x rest1)
      (a7-read *mm-p-len* rest)
      (if (eq x :invalid)
          :invalid
        (let ((d (mm-decode-g1 x t)))
          (if (eq d :invalid)
              :invalid
            (let ((z (rp-read-scalars 3 rest1)))
              (if (eq z :invalid)
                  :invalid
                (let ((more (rp-read-digits (- k 1) (cadr z))))
                  (if (eq more :invalid)
                      :invalid
                    (list (cons d (car more))
                          (cons (car z) (cadr more))
                          (caddr more))))))))))))

(defun rp-parse-proof (proof k)
  (if (not (equal (len proof) (rp-proof-length k)))
      :invalid
    (mv-let (magic rest)
      (a7-read 4 proof)
      (if (not (equal magic *rp-magic*))                ; covers read(4) = INVALID
          :invalid
        (mv-let (co rest)
          (a7-read *mm-s-len* rest)
          (if (eq co :invalid)
              :invalid
            (let ((c (mm-os2ip co)))
              (if (not (mm-canonical-scalar c))
                  :invalid
                (let ((dz (rp-read-digits k rest)))
                  (cond ((eq dz :invalid) :invalid)
                        ((not (a7-at-end (caddr dz))) :invalid)
                        (t (list c (car dz) (cadr dz)))))))))))))

;; ---------------------------------------------------------------------------------------------
;; A.7.3.4 range_proof_verify: the recomputed first messages
;;
;;   A_points.append(Y_0 * z_b + Y_1 * z_s - D_i * c)
;;   B_points.append(D_i * (z_b - c) + Y_1 * z_t)

(defun rp-recompute-a (ds zs c y0 y1)
  (if (endp ds)
      nil
    (cons (mm-g1-sub (mm-g1-add (mm-g1-mul y0 (nth 0 (car zs))) (mm-g1-mul y1 (nth 1 (car zs))))
                     (mm-g1-mul (car ds) c))
          (rp-recompute-a (cdr ds) (cdr zs) c y0 y1))))

(defun rp-recompute-b (ds zs c y1)
  (if (endp ds)
      nil
    (cons (mm-g1-add (mm-g1-mul (car ds) (- (nth 0 (car zs)) c))
                     (mm-g1-mul y1 (nth 2 (car zs))))
          (rp-recompute-b (cdr ds) (cdr zs) c y1))))

;; A.7.3.4 range_proof_verify(C_prime, n, proof, binding)
;;
;;   bases = range_bases(n); k = Length(bases)
;;   [parsing]
;;   IF dot(digit_commitments, bases) != C_prime: RETURN INVALID        // Sum check
;;   commitment_gens = commitment_generators(api_id); IF INVALID: RETURN INVALID
;;   (Y_0, Y_1) = commitment_gens
;;   [A_points, B_points]
;;   IF range_challenge(binding, digit_commitments, A_points, B_points) != c: RETURN INVALID
;;   RETURN VALID
;;
;; dot is A.2.2's (mm-dot). An ABORT of a subroutine (range_bases for n < 1,
;; commitment_generators, range_challenge) is returned as such (A.2.1).

(defun rp-range-proof-verify (inst c-prime n proof binding)
  (let ((bases (rp-range-bases n)))
    (if (eq bases :abort)
        :abort
      (let* ((k (len bases))
             (parsed (rp-parse-proof proof k)))
        (if (eq parsed :invalid)
            :invalid
          (let ((c (nth 0 parsed))
                (ds (nth 1 parsed))
                (zs (nth 2 parsed)))
            (if (not (equal (mm-dot ds bases) c-prime))
                :invalid
              (let ((commitment-gens (mm-commitment-generators *mm-api-id*)))
                (if (mm-failp commitment-gens)
                    commitment-gens
                  (let* ((y0 (nth 0 commitment-gens))
                         (y1 (nth 1 commitment-gens))
                         (a-points (rp-recompute-a ds zs c y0 y1))
                         (b-points (rp-recompute-b ds zs c y1))
                         (c2 (rp-range-challenge inst binding ds a-points b-points)))
                    (cond ((eq c2 :abort) :abort)
                          ((not (equal c2 c)) :invalid)
                          (t :valid))))))))))))

;; ---------------------------------------------------------------------------------------------
;; Statement helpers. They are not procedures of
;; the text: each is a conjunction of checks or input conditions of the text, named so that the
;; statements RP-2, RP-4 and RP-7 (and DR-TOP's hypothesis a3b-transcript-pairs-p,
;; ../envelope/verifier.lisp) can cite it.

;; RP-2 (1)-(4), RP-4: every check of range_proof_verify(C_prime, n, proof, binding) (A.7.3.4)
;; except the comparison of the challenge: (1) n is an integer >= 1 (range_bases does not
;; abort); (2) the parse of proof with k = Length(range_bases(n)) digits succeeds; (3) the sum
;; check dot(digit_commitments, bases) = C_prime; (4) commitment_generators(api_id) succeeds.
;; It does not depend on binding: no check other than the challenge comparison reads it.
(defun rp-checks-but-challenge (c-prime n proof)
  (and (integerp n)
       (<= 1 n)
       (let* ((bases (rp-range-bases n))
              (parsed (rp-parse-proof proof (len bases))))
         (and (not (equal parsed :invalid))
              (equal (mm-dot (nth 1 parsed) bases) c-prime)
              (not (mm-failp (mm-commitment-generators *mm-api-id*)))))))

;; RP-2 (1)-(5): the checks (1)-(4) above and (5): with (c, D, z) the parse,
;; (Y_0, Y_1) = commitment_generators(api_id), and A_i, B_i recomputed as range_proof_verify
;; recomputes them, the transcript tr of range_challenge (rp-challenge-input) is not ABORT or
;; INVALID, and c = hash_to_scalar(tr, DST_CHALLENGE_H2S).
;; ("tr is an octet string" is written "not ABORT or INVALID": the model's Tr does
;; not check the types of its field values, which the text's types make octet strings; RP-2's
;; second sentence proves that tr is an octet string under rp-binding-ok.)
(defun rp-verify-conditions (inst c-prime n proof binding)
  (and (rp-checks-but-challenge c-prime n proof)
       (let* ((bases (rp-range-bases n))
              (parsed (rp-parse-proof proof (len bases)))
              (c (nth 0 parsed))
              (ds (nth 1 parsed))
              (zs (nth 2 parsed))
              (gens (mm-commitment-generators *mm-api-id*))
              (y0 (nth 0 gens))
              (y1 (nth 1 gens))
              (tr (rp-challenge-input inst binding ds
                                      (rp-recompute-a ds zs c y0 y1)
                                      (rp-recompute-b ds zs c y1))))
         (and (not (mm-failp tr))
              (equal c (mm-hash-to-scalar tr (rp-inst-dst-challenge-h2s inst)))))))

;; A value field of Tr (A.7.1.2): an octet string of at most 2^32 - 1 octets.
(defun rp-field-octets-p (x)
  (and (mm-octetsp x)
       (< (len x) (expt 2 32))))

;; A vector of points of G1 that serialize writes into one field of Tr: a true list of points of
;; G1 whose serialization (P = 48 octets per point) has at most 2^32 - 1 octets (k <= 32 digits,
;; A.7.3.1, meets this).
(defun rp-points-field-p (ps)
  (and (true-listp ps)
       (mm-in-g1 ps)
       (< (* *mm-p-len* (len ps)) (expt 2 32))))

;; RP-2 (second sentence), RP-7: the input conditions of range_challenge(binding,
;; digit_commitments, A_points, B_points) (A.7.3.5) for the instance INST:
;;  - the instance: PLUGIN_ID an octet string (a field value of Tr), DST_CHALLENGE and
;;    DST_CHALLENGE_H2S octet strings of 1 to 255 octets;
;;  - binding = (env_context, name, params, lo, hi, D): env_context.plugin_index a natural below
;;    2^16 (u16); name, params, env_context.nonce and env_context.env octet strings below 2^32
;;    octets; lo and hi naturals below 2^32 (u32); D a point of G1;
;;  - digit_commitments, A_points, B_points: vectors of points of G1 (rp-points-field-p).
(defun rp-binding-ok (inst binding ds as bs)
  (let ((ec (rp-binding-env-context binding)))
    (and (rp-field-octets-p (rp-inst-plugin-id inst))
         (mm-octetsp (rp-inst-dst-challenge inst))
         (<= 1 (len (rp-inst-dst-challenge inst)))
         (<= (len (rp-inst-dst-challenge inst)) 255)
         (mm-octetsp (rp-inst-dst-challenge-h2s inst))
         (<= 1 (len (rp-inst-dst-challenge-h2s inst)))
         (<= (len (rp-inst-dst-challenge-h2s inst)) 255)
         (natp (a7-ec-plugin-index ec))
         (< (a7-ec-plugin-index ec) (expt 2 16))
         (rp-field-octets-p (rp-binding-name binding))
         (rp-field-octets-p (rp-binding-params binding))
         (rp-field-octets-p (a7-ec-nonce ec))
         (rp-field-octets-p (a7-ec-env ec))
         (natp (rp-binding-lo binding))
         (< (rp-binding-lo binding) (expt 2 32))
         (natp (rp-binding-hi binding))
         (< (rp-binding-hi binding) (expt 2 32))
         (mm-g1p (rp-binding-d binding))
         (rp-points-field-p ds)
         (rp-points-field-p as)
         (rp-points-field-p bs))))
