; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Annex A of ETSI TS 119 476-2, clause A.7.4 (the pseudonym plugin "pseudonym/1"): Table
; A.7.4.1-1, NymSeedEncode (A.7.4.2), encode_pseudonym_params, decode_pseudonym_params,
; pseudonym_scope, pseudonym_setup, pseudonym_for (A.7.4.3), pseudonym_challenge (A.7.4.4),
; proof encoding (A.7.4.5), PseudonymProve (A.7.4.6), PseudonymCheckRequest and
; PseudonymVerify (A.7.4.7). Definitions only.
;
; Modelling choices (exact match with ../range/model.lisp and ../envelope/encoding.lisp):
;  - Octet strings are true lists of integers in [0, 255].
;  - INVALID is :INVALID, VALID is :VALID, ABORT is :ABORT, NONE is :NONE.
;  - api_id is *mm-api-id*; P = *mm-p-len* (48) and S = *mm-s-len* (32).
;  - Scalar arithmetic is modulo *mm-r*.
;  - Randomness RNG is the stream of get_random(expand_len) outputs read by
;    calculate_random_scalars (A.6.2.1): PseudonymProve calls
;      a = calculate_random_scalars(k)
;      b = calculate_random_scalars(k)
;    in order, so a reads RNG[0..k-1] and b reads RNG[k..2k-1].

(in-package "ETSI-CD")

(include-book "../envelope/plugin")
(include-book "../../mm/interface")

;; ---------------------------------------------------------------------------------------------
;; Table A.7.4.1-1: identifiers and limits of the pseudonym plugin

(defconst *pm-plugin-id* (mm-ascii "pseudonym/1"))
(defconst *pm-type-nym-seed* (mm-ascii "nym-seed.issuer-known"))
(defconst *pm-config-known-offender* (mm-ascii "known-offender-matching-ssc"))
(defconst *pm-nym-api-id*
  (append *mm-ciphersuite-id* (mm-ascii "H2G_HM2S_PSEUDONYM_")))
(defconst *pm-dst-z*
  (append *pm-nym-api-id* (mm-ascii "VECT_NYM_SECRETS")))
(defconst *pm-dst-challenge* (mm-ascii "ETSI-TS-119-476-2/BBS-CD/1/pseudonym/challenge"))
(defconst *pm-dst-challenge-h2s* (mm-ascii "ETSI-TS-119-476-2/BBS-CD/1/pseudonym/challenge-h2s"))
(defconst *pm-magic* (append (mm-ascii "PSN") (list 1)))
(defconst *pm-max-seed-count* 64)
(defconst *pm-max-verifier-input* 255)

;; A.7.4.5: length(proof) = 4 + P + (1 + 2k) S = 84 + 64k.
(defun pm-proof-length (k)
  (+ 4 *mm-p-len* (* (+ 1 (* 2 k)) *mm-s-len*)))

;; ---------------------------------------------------------------------------------------------
;; A.7.4.2 NymSeedEncode(spec, input)
;;
;;   k = spec.count
;;   IF k < 1 OR k > MAX_SEED_COUNT OR spec.bits != 255: RETURN INVALID
;;   IF Length(input) != 32 * k: RETURN INVALID
;;   scalars = ()
;;   FOR i IN 0 UP TO k - 1
;;     m = OS2IP(input[32 * i..32 * i + 31])
;;     IF NOT canonical_scalar(m) OR m == 0: RETURN INVALID
;;     scalars.append(m)
;;   RETURN scalars

(defun pm-decode-seeds (k rest)
  (if (zp k)
      nil
    (mv-let (chunk rest1)
      (a7-read *mm-s-len* rest)
      (if (eq chunk :invalid)
          :invalid
        (let ((m (mm-os2ip chunk)))
          (if (or (not (mm-canonical-scalar m)) (equal m 0))
              :invalid
            (let ((more (pm-decode-seeds (- k 1) rest1)))
              (if (eq more :invalid)
                  :invalid
                (cons m more)))))))))

(defun pm-nym-seed-encode (spec input)
  (let ((k (a7-spec-count spec)))
    (if (or (not (natp k))
            (< k 1)
            (> k *pm-max-seed-count*)
            (not (equal (a7-spec-bits spec) 255))
            (not (equal (len input) (* *mm-s-len* k))))
        :invalid
      (pm-decode-seeds k input))))

;; ---------------------------------------------------------------------------------------------
;; A.7.4.3 encode_pseudonym_params(config_id, verifier_input)
;;
;;   IF config_id != CONFIG_KNOWN_OFFENDER_MATCHING_SSC
;;      OR Length(verifier_input) < 1
;;      OR Length(verifier_input) > MAX_VERIFIER_INPUT
;;     RETURN INVALID
;;   RETURN var8(config_id) || var8(verifier_input)

(defun pm-encode-params (config-id verifier-input)
  (if (or (not (equal config-id *pm-config-known-offender*))
          (< (len verifier-input) 1)
          (> (len verifier-input) *pm-max-verifier-input*))
      :invalid
    (a7-cat (a7-var8 config-id) (a7-var8 verifier-input))))

;; A.7.4.3 decode_pseudonym_params(params)
;;
;;   config_id = read_var8(255)
;;   verifier_input = read_var8(MAX_VERIFIER_INPUT)
;;   IF NOT at_end(): RETURN INVALID
;;   IF config_id != CONFIG_KNOWN_OFFENDER_MATCHING_SSC OR Length(verifier_input) < 1
;;     RETURN INVALID
;;   RETURN (config_id, verifier_input)

(defun pm-decode-params (params)
  (mv-let (config-id rest1)
    (a7-read-var8 255 params)
    (if (eq config-id :invalid)
        :invalid
      (mv-let (verifier-input rest2)
        (a7-read-var8 *pm-max-verifier-input* rest1)
        (cond ((eq verifier-input :invalid) :invalid)
              ((not (a7-at-end rest2)) :invalid)
              ((not (equal config-id *pm-config-known-offender*)) :invalid)
              ((< (len verifier-input) 1) :invalid)
              (t (list config-id verifier-input)))))))

;; ---------------------------------------------------------------------------------------------
;; A.7.4.3 pseudonym_scope(params). The context_id of CFRG per-verifier
;; linkability draft -05 §§7 and 8.3 is the validated, encoded params.
;; The coefficient count does not enter either hash input.

(defun pm-pseudonym-scope (params)
  (let ((op (mm-hash-to-curve-g1 params *pm-nym-api-id*))
        (z (mm-hash-to-scalar params *pm-dst-z*)))
    (if (equal op (mm-g1-identity))
        :invalid
      (list op z))))

;; Coefficients are in ascending degree order. Horner evaluation reduces
;; every step modulo r. The constant term has weight 1 even when z is zero.
(defun pm-poly-eval (xs z)
  (if (endp xs)
      0
    (mod (+ (ifix (car xs)) (* (ifix z) (pm-poly-eval (cdr xs) z))) *mm-r*)))

(defun pm-polynomial-point (op z xs)
  (mm-g1-mul op (pm-poly-eval xs z)))

;; The curve model's fixed G1 generator interprets CFRG BP1. The profile's
;; signature generator P1 (mm-g1-p1) is a separate curve-model constant.
(defun pm-nym-point-p (nym)
  (and (mm-g1p nym)
       (not (equal nym (mm-g1-identity)))
       (not (equal nym (mm-g1-gen)))))

;; ---------------------------------------------------------------------------------------------
;; A.7.4.3 pseudonym_setup(attribute, params)
;;
;;   IF attribute.kind != Scalars: RETURN INVALID
;;   spec = scalars_spec(attribute)
;;   IF spec.type_id != TYPE_NYM_SEED OR spec.bits != 255
;;      OR spec.count < 1 OR spec.count > MAX_SEED_COUNT
;;     RETURN INVALID
;;   decoded = decode_pseudonym_params(params)
;;   IF decoded is INVALID: RETURN INVALID
;;   (config_id, verifier_input) = decoded
;;   k = spec.count
;;   (OP, z) = pseudonym_scope(params), or RETURN INVALID
;;   RETURN (config_id, verifier_input, k, OP, z)

(defun pm-pseudonym-setup (attribute params)
  (if (not (eq (a7-attr-kind attribute) :scalars))
      :invalid
    (let ((spec (a7-scalars-spec attribute)))
      (if (or (not (equal (a7-spec-type-id spec) *pm-type-nym-seed*))
              (not (equal (a7-spec-bits spec) 255))
              (not (natp (a7-spec-count spec)))
              (< (a7-spec-count spec) 1)
              (> (a7-spec-count spec) *pm-max-seed-count*))
          :invalid
        (let ((decoded (pm-decode-params params)))
          (if (eq decoded :invalid)
              :invalid
            (let* ((config-id (nth 0 decoded))
                   (verifier-input (nth 1 decoded))
                   (k (a7-spec-count spec))
                   (scope (pm-pseudonym-scope params)))
              (if (eq scope :invalid)
                  :invalid
                (list config-id verifier-input k (car scope) (cadr scope))))))))))

;; ---------------------------------------------------------------------------------------------
;; A.7.4.3 pseudonym_for(seeds, params)
;;
;;   k = Length(seeds)
;;   IF k < 1 OR k > MAX_SEED_COUNT: RETURN INVALID
;;   IF decode_pseudonym_params(params) is INVALID: RETURN INVALID
;;   FOR i IN 0 UP TO k - 1
;;     IF NOT canonical_scalar(seeds[i]) OR seeds[i] == 0: RETURN INVALID
;;   (OP, z) = pseudonym_scope(params), or RETURN INVALID
;;   nym = OP * poly_eval(seeds, z)
;;   IF nym == Identity_G1 OR nym == BP1: RETURN INVALID
;;   RETURN point_to_octets_E1(nym)

(defun pm-nonzero-scalars-p (xs)
  (if (endp xs)
      t
    (and (mm-canonical-scalar (car xs))
         (not (equal (car xs) 0))
         (pm-nonzero-scalars-p (cdr xs)))))

(defun pm-pseudonym-for (seeds params)
  (let ((k (len seeds)))
    (if (or (< k 1)
            (> k *pm-max-seed-count*)
            (eq (pm-decode-params params) :invalid)
            (not (pm-nonzero-scalars-p seeds)))
        :invalid
      (let ((scope (pm-pseudonym-scope params)))
        (if (eq scope :invalid)
            :invalid
          (let ((nym (pm-polynomial-point (car scope) (cadr scope) seeds)))
            (if (pm-nym-point-p nym)
                (mm-point-to-octets-e1 nym)
              :invalid)))))))

;; ---------------------------------------------------------------------------------------------
;; A.7.4.4 pseudonym_challenge(env_context, name, params, D, nym, T1, T2)
;;
;;   tr = Tr(DST_CHALLENGE;
;;           "plugin" = PLUGIN_ID,
;;           "plugin_index" = u16(env_context.plugin_index),
;;           "attribute" = name,
;;           "params" = params,
;;           "env" = env_digest(env_context),
;;           "nonce" = env_context.nonce,
;;           "D" = serialize(D),
;;           "nym" = point_to_octets_E1(nym),
;;           "T1" = serialize(T1),
;;           "T2" = point_to_octets_E1(T2))
;;   RETURN hash_to_scalar(tr, DST_CHALLENGE_H2S)

(defun pm-challenge-input (ec name params ds nym t1 t2)
  (a7-tr* *pm-dst-challenge*
          ("plugin" *pm-plugin-id*)
          ("plugin_index" (a7-u16 (a7-ec-plugin-index ec)))
          ("attribute" name)
          ("params" params)
          ("env" (a7-env-digest ec))
          ("nonce" (a7-ec-nonce ec))
          ("D" (mm-serialize (mm-g1-fields ds)))
          ("nym" (mm-point-to-octets-e1 nym))
          ("T1" (mm-serialize (mm-g1-fields t1)))
          ("T2" (mm-point-to-octets-e1 t2))))

(defun pm-challenge (ec name params ds nym t1 t2)
  (let ((tr (pm-challenge-input ec name params ds nym t1 t2)))
    (if (mm-failp tr)
        tr
      (mm-hash-to-scalar tr *pm-dst-challenge-h2s*))))

;; ---------------------------------------------------------------------------------------------
;; A.7.4.5 proof encoding & strict parsing
;;
;;   proof = PSEUDONYM_PROOF_MAGIC || point_to_octets_E1(nym) || I2OSP(c, S)
;;           || I2OSP(z_m_0, S) || ... || I2OSP(z_m_(k-1), S)
;;           || I2OSP(z_s_0, S) || ... || I2OSP(z_s_(k-1), S)

(defun pm-scalars-to-octets (xs)
  (if (endp xs)
      nil
    (append (mm-i2osp (car xs) *mm-s-len*)
            (pm-scalars-to-octets (cdr xs)))))

(defun pm-proof-to-octets (nym c zm zs)
  (append *pm-magic*
          (mm-point-to-octets-e1 nym)
          (mm-i2osp c *mm-s-len*)
          (pm-scalars-to-octets zm)
          (pm-scalars-to-octets zs)))

(defun pm-read-scalars (k rest)
  (if (zp k)
      (list nil rest)
    (mv-let (x rest1)
      (a7-read *mm-s-len* rest)
      (if (eq x :invalid)
          :invalid
        (let ((xi (mm-os2ip x)))
          (if (not (mm-canonical-scalar xi))
              :invalid
            (let ((more (pm-read-scalars (- k 1) rest1)))
              (if (eq more :invalid)
                  :invalid
                (list (cons xi (car more)) (cadr more))))))))))

;; Returns (nym-oct nym c zm zs) or :INVALID.
(defun pm-parse-proof (proof k)
  (if (not (equal (len proof) (pm-proof-length k)))
      :invalid
    (mv-let (magic rest1)
      (a7-read 4 proof)
      (if (not (equal magic *pm-magic*))
          :invalid
        (mv-let (nym-oct rest2)
          (a7-read *mm-p-len* rest1)
          (if (eq nym-oct :invalid)
              :invalid
            (let ((nym (mm-decode-g1 nym-oct nil)))
              (if (or (eq nym :invalid) (equal nym (mm-g1-gen)))
                  :invalid
                (mv-let (c-oct rest3)
                  (a7-read *mm-s-len* rest2)
                  (if (eq c-oct :invalid)
                      :invalid
                    (let ((c (mm-os2ip c-oct)))
                      (if (not (mm-canonical-scalar c))
                          :invalid
                        (let ((zm-r (pm-read-scalars k rest3)))
                          (if (eq zm-r :invalid)
                              :invalid
                            (let ((zs-r (pm-read-scalars k (cadr zm-r))))
                              (cond ((eq zs-r :invalid) :invalid)
                                    ((not (a7-at-end (cadr zs-r))) :invalid)
                                    (t (list nym-oct nym c
                                             (car zm-r) (car zs-r)))))))))))))))))))

;; ---------------------------------------------------------------------------------------------
;; A.7.4.6 PseudonymProve(env_context, input, params) [with verifier_id and RNG]

(defun pm-extract-cms (cms)
  (if (endp cms)
      (list nil nil nil)
    (let ((m-i (a7-cm-value (car cms)))
          (s-i (a7-cm-opening (car cms)))
          (d-i (a7-cm-commitment (car cms))))
      (if (or (not (mm-canonical-scalar m-i))
              (equal m-i 0)
              (not (mm-canonical-scalar s-i)))
          :invalid
        (let ((more (pm-extract-cms (cdr cms))))
          (if (eq more :invalid)
              :invalid
            (list (cons m-i (nth 0 more))
                  (cons s-i (nth 1 more))
                  (cons d-i (nth 2 more)))))))))

(defun pm-commit-masks (as bs y0 y1)
  (if (endp as)
      nil
    (cons (mm-g1-add (mm-g1-mul y0 (car as)) (mm-g1-mul y1 (car bs)))
          (pm-commit-masks (cdr as) (cdr bs) y0 y1))))

(defun pm-responses (as c xs)
  (if (endp as)
      nil
    (cons (mod (+ (car as) (* c (car xs))) *mm-r*)
          (pm-responses (cdr as) c (cdr xs)))))

(defun pm-prove (ec input params verifier-id rng)
  (let ((setup (pm-pseudonym-setup (a7-ci-attribute input) params)))
    (if (eq setup :invalid)
        :invalid
      (let ((verifier-input (nth 1 setup))
            (k (nth 2 setup))
            (op (nth 3 setup))
            (z (nth 4 setup)))
        (if (or (not (equal verifier-input verifier-id))
                (not (equal (len (a7-ci-messages input)) k)))
            :invalid
          (let ((cms (pm-extract-cms (a7-ci-messages input))))
            (if (eq cms :invalid)
                :invalid
              (let* ((ms (nth 0 cms))
                     (ss (nth 1 cms))
                     (ds (nth 2 cms))
                     (nym (pm-polynomial-point op z ms)))
                (if (not (pm-nym-point-p nym))
                    :invalid
                  (let ((commitment-gens (mm-commitment-generators *mm-api-id*)))
                    (if (mm-failp commitment-gens)
                        commitment-gens
                      (let* ((y0 (nth 0 commitment-gens))
                             (y1 (nth 1 commitment-gens))
                             (as (mm-calculate-random-scalars k rng))
                             (bs (mm-calculate-random-scalars k (nthcdr k rng)))
                             (t1 (pm-commit-masks as bs y0 y1))
                             (t2 (pm-polynomial-point op z as)))
                        (if (equal t2 (mm-g1-identity))
                            :invalid
                          (let ((c (pm-challenge ec (a7-attr-name (a7-ci-attribute input))
                                                 params ds nym t1 t2)))
                            (if (mm-failp c)
                                c
                              (let ((zm (pm-responses as c ms))
                                    (zs (pm-responses bs c ss)))
                                (pm-proof-to-octets nym c zm zs)))))))))))))))))

;; ---------------------------------------------------------------------------------------------
;; A.7.4.7 PseudonymCheckRequest(attribute, params) [with own_id]

(defun pm-check-request (attribute params own-id)
  (let ((setup (pm-pseudonym-setup attribute params)))
    (if (eq setup :invalid)
        :invalid
      (let ((verifier-input (nth 1 setup)))
        (if (and (not (eq own-id :none))
                 (not (equal verifier-input own-id)))
            :invalid
          :valid)))))

;; ---------------------------------------------------------------------------------------------
;; A.7.4.7 PseudonymVerify(env_context, view, params, proof) [with own_id]

(defun pm-recompute-t1 (ds zm zs c y0 y1)
  (if (endp ds)
      nil
    (cons (mm-g1-sub (mm-g1-add (mm-g1-mul y0 (car zm)) (mm-g1-mul y1 (car zs)))
                     (mm-g1-mul (car ds) c))
          (pm-recompute-t1 (cdr ds) (cdr zm) (cdr zs) c y0 y1))))

(defun pm-recompute-t2 (op z zm nym c)
  (mm-g1-sub (pm-polynomial-point op z zm) (mm-g1-mul nym c)))

(defun pm-verify (ec view params proof own-id)
  (if (not (eq (pm-check-request (a7-cv-attribute view) params own-id) :valid))
      :invalid
    (let ((setup (pm-pseudonym-setup (a7-cv-attribute view) params)))
      (if (eq setup :invalid)
          :invalid
        (let ((k (nth 2 setup))
              (op (nth 3 setup))
              (z (nth 4 setup))
              (ds (a7-cv-commitments view)))
          (if (not (equal (len ds) k))
              :invalid
            (let ((parsed (pm-parse-proof proof k)))
              (if (eq parsed :invalid)
                  :invalid
                (let ((nym-oct (nth 0 parsed))
                      (nym (nth 1 parsed))
                      (c (nth 2 parsed))
                      (zm (nth 3 parsed))
                      (zs (nth 4 parsed))
                      (commitment-gens (mm-commitment-generators *mm-api-id*)))
                  (if (mm-failp commitment-gens)
                      commitment-gens
                    (let* ((y0 (nth 0 commitment-gens))
                           (y1 (nth 1 commitment-gens))
                           (t1 (pm-recompute-t1 ds zm zs c y0 y1))
                           (t2 (pm-recompute-t2 op z zm nym c)))
                      (if (equal t2 (mm-g1-identity))
                          :invalid
                        (let ((c2 (pm-challenge ec (a7-attr-name (a7-cv-attribute view))
                                                params ds nym t1 t2)))
                          (cond ((mm-failp c2) c2)
                                ((not (equal c2 c)) :invalid)
                                (t nym-oct)))))))))))))))
