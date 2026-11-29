; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Annex A of ETSI TS 119 476-2, clauses A.7.3.7.3 to A.7.3.7.5 (the date instance of the range
; proof: request parameters, prover, verifier): encode_date_params, decode_date_params,
; date_attribute_bits, date_range_setup, DateRangeProve, DateRangeCheckRequest and
; DateRangeVerify, with the instance values of Table A.7.3.7.1-1. Definitions only.
; A.7.3.7.6 (validity period checks) defines no procedure; it is an
; application of these (statement DR-TOP (b)).

(in-package "ETSI-CD")

(include-book "encode")
(include-book "../range/model")

;; The instance parameters of range_challenge for dates (A.7.3.5, Table A.7.3.7.1-1), in the
;; order of ../range/model.lisp: (PLUGIN_ID DST_CHALLENGE DST_CHALLENGE_H2S).
(defconst *dr-instance* (list *dr-plugin-id* *dr-dst-challenge* *dr-dst-challenge-h2s*))

;; A.7.3.7.4: "min_window, a positive integer, the prover policy. Defaults to 372."
(defconst *dr-default-min-window* 372)

;; ---------------------------------------------------------------------------------------------
;; A.7.3.7.3 encode_date_params(ge, le)
;;
;;   flags = 0; dates = ""
;;   IF ge != NONE: (year, month, day) = ge; flags = flags + 1
;;                  dates = dates || u32(year * 10000 + month * 100 + day)
;;   IF le != NONE: (year, month, day) = le; flags = flags + 2
;;                  dates = dates || u32(year * 10000 + month * 100 + day)
;;   RETURN u8(flags) || dates

(defun dr-yyyymmdd-of (date)
  (+ (* (dr-year date) 10000) (* (dr-month date) 100) (dr-day date)))

(defun dr-encode-date-params (ge le)
  (let* ((flags (+ (if (eq ge :none) 0 1) (if (eq le :none) 0 2)))
         (dates (a7-cat (if (eq ge :none) nil (a7-u32 (dr-yyyymmdd-of ge)))
                        (if (eq le :none) nil (a7-u32 (dr-yyyymmdd-of le))))))
    (a7-cat (a7-u8 flags) dates)))

;; ---------------------------------------------------------------------------------------------
;; A.7.3.7.3 decode_date_params(params), with the readers of A.7.1.2 from position 0
;;
;;   IF Length(params) > 9: RETURN INVALID
;;   flags = read_u8(); IF flags < 1 OR flags > 3: RETURN INVALID
;;   ge = NONE; le = NONE
;;   IF flags == 1 OR flags == 3
;;     ge = date_from_yyyymmdd(read_u32()); IF ge is INVALID: RETURN INVALID
;;   IF flags == 2 OR flags == 3
;;     le = date_from_yyyymmdd(read_u32()); IF le is INVALID: RETURN INVALID
;;   IF NOT at_end(): RETURN INVALID
;;   RETURN (ge, le)

;; One optional bound: NONE when absent, else date_from_yyyymmdd(read_u32()). (mv bound rest).
(defun dr-decode-bound (present rest)
  (if (not present)
      (mv :none rest)
    (mv-let (n rest2)
      (a7-read-u32 rest)
      (if (eq n :invalid)
          (mv :invalid rest)
        (mv (dr-date-from-yyyymmdd n) rest2)))))

(defun dr-decode-date-params (params)
  (if (> (len params) 9)
      :invalid
    (mv-let (flags rest)
      (a7-read-u8 params)
      (if (or (eq flags :invalid) (< flags 1) (> flags 3))
          :invalid
        (mv-let (ge rest)
          (dr-decode-bound (or (equal flags 1) (equal flags 3)) rest)
          (if (eq ge :invalid)
              :invalid
            (mv-let (le rest)
              (dr-decode-bound (or (equal flags 2) (equal flags 3)) rest)
              (cond ((eq le :invalid) :invalid)
                    ((not (a7-at-end rest)) :invalid)
                    (t (list ge le))))))))))

;; ---------------------------------------------------------------------------------------------
;; A.7.3.7.3 date_attribute_bits(attribute)
;;
;;   IF attribute.kind != Scalars: RETURN INVALID
;;   spec = scalars_spec(attribute)
;;   IF spec.type_id != TYPE_DATE OR spec.count != 1 OR spec.bits < 16 OR spec.bits > 32:
;;     RETURN INVALID
;;   RETURN spec.bits

(defun dr-date-attribute-bits (attribute)
  (if (not (eq (a7-attr-kind attribute) :scalars))
      :invalid
    (let ((spec (a7-scalars-spec attribute)))
      (if (or (not (equal (a7-spec-type-id spec) *dr-type-date*))
              (not (equal (a7-spec-count spec) 1))
              (< (a7-spec-bits spec) 16)
              (> (a7-spec-bits spec) 32))
          :invalid
        (a7-spec-bits spec)))))

;; ---------------------------------------------------------------------------------------------
;; A.7.3.7.3 date_range_setup(attribute, params)
;;
;;   bits = date_attribute_bits(attribute); IF INVALID: RETURN INVALID
;;   bounds = decode_date_params(params); IF INVALID: RETURN INVALID
;;   (ge, le) = bounds
;;   max = 2^bits - 1; lo = 0; hi = max
;;   IF ge != NONE: lo = pack_date(ge)
;;   IF le != NONE AND pack_date(le) < max: hi = pack_date(le)
;;   IF lo >= hi: RETURN INVALID
;;   RETURN (lo, hi)
;;
;; date_range_setup does not compare encode_date_params(ge, le) with params: DR-2's
;; dr-2-decode-canonical shows that the two are equal for an octet string params that
;; decode_date_params accepts.

(defun dr-date-range-setup (attribute params)
  (let ((bits (dr-date-attribute-bits attribute)))
    (if (eq bits :invalid)
        :invalid
      (let ((bounds (dr-decode-date-params params)))
        (if (eq bounds :invalid)
            :invalid
          (let* ((ge (nth 0 bounds))
                 (le (nth 1 bounds))
                 (max (- (expt 2 bits) 1))
                 (lo (if (eq ge :none) 0 (dr-pack-date-of ge)))
                 (hi (if (and (not (eq le :none)) (< (dr-pack-date-of le) max))
                         (dr-pack-date-of le)
                       max)))
            (if (>= lo hi)
                :invalid
              (list lo hi))))))))

;; ---------------------------------------------------------------------------------------------
;; A.7.3.7.4 DateRangeProve(env_context, input, params): prove(env_context, input, params) of
;; the plugin prover for PLUGIN_ID. Parameters: api_id (the profile's), min_window (the
;; argument MIN-WINDOW; default *dr-default-min-window*), the instance values
;; (*dr-instance*); RNG is the prover randomness (../range/model.lisp).
;;
;;   setup = date_range_setup(input.attribute, params); IF INVALID: RETURN INVALID
;;   (lo, hi) = setup
;;   IF hi - lo + 1 < min_window: RETURN INVALID
;;   IF Length(input.messages) != 1: RETURN INVALID
;;   m = input.messages[0].value; s = input.messages[0].opening
;;   D = input.messages[0].commitment
;;   IF NOT canonical_scalar(s): RETURN INVALID
;;   IF m < lo OR m > hi: RETURN INVALID
;;   binding = (env_context, input.attribute.name, params, lo, hi, D)
;;   RETURN range_proof_gen(hi - lo, m - lo, s, binding)

(defun dr-date-range-prove (min-window env-context input params rng)
  (let ((setup (dr-date-range-setup (a7-ci-attribute input) params)))
    (if (eq setup :invalid)
        :invalid
      (let ((lo (nth 0 setup))
            (hi (nth 1 setup)))
        (cond ((< (+ (- hi lo) 1) min-window) :invalid)
              ((not (equal (len (a7-ci-messages input)) 1)) :invalid)
              (t
               (let* ((msg (nth 0 (a7-ci-messages input)))
                      (m (a7-cm-value msg))
                      (s (a7-cm-opening msg))
                      (d (a7-cm-commitment msg)))
                 (cond ((not (mm-canonical-scalar s)) :invalid)
                       ((or (< m lo) (> m hi)) :invalid)
                       (t
                        (let ((binding (list env-context (a7-attr-name (a7-ci-attribute input))
                                             params lo hi d)))
                          (rp-range-proof-gen *dr-instance* (- hi lo) (- m lo) s binding
                                              rng)))))))))))

;; ---------------------------------------------------------------------------------------------
;; A.7.3.7.5 DateRangeCheckRequest(attribute, params): check_request(attribute, params) of the
;; plugin verifier for PLUGIN_ID.
;;
;;   IF date_range_setup(attribute, params) is INVALID: RETURN INVALID
;;   RETURN VALID

(defun dr-date-range-check-request (attribute params)
  (if (eq (dr-date-range-setup attribute params) :invalid)
      :invalid
    :valid))

;; ---------------------------------------------------------------------------------------------
;; A.7.3.7.5 DateRangeVerify(env_context, view, params, proof): verify(env_context, view, params,
;; proof) of the plugin verifier for PLUGIN_ID.
;;
;;   setup = date_range_setup(view.attribute, params); IF INVALID: RETURN INVALID
;;   (lo, hi) = setup
;;   IF Length(view.commitments) != 1: RETURN INVALID
;;   D = view.commitments[0]
;;   commitment_gens = commitment_generators(api_id); IF INVALID: RETURN INVALID
;;   (Y_0, Y_1) = commitment_gens
;;   C_prime = D - Y_0 * lo
;;   binding = (env_context, view.attribute.name, params, lo, hi, D)
;;   IF range_proof_verify(C_prime, hi - lo, proof, binding) != VALID: RETURN INVALID
;;   RETURN params
;;
;; An ABORT of a subroutine is returned as such (A.2.1).

(defun dr-date-range-verify (env-context view params proof)
  (let ((setup (dr-date-range-setup (a7-cv-attribute view) params)))
    (if (eq setup :invalid)
        :invalid
      (let ((lo (nth 0 setup))
            (hi (nth 1 setup)))
        (if (not (equal (len (a7-cv-commitments view)) 1))
            :invalid
          (let ((d (nth 0 (a7-cv-commitments view)))
                (commitment-gens (mm-commitment-generators *mm-api-id*)))
            (if (mm-failp commitment-gens)
                commitment-gens
              (let* ((y0 (nth 0 commitment-gens))
                     (c-prime (mm-g1-sub d (mm-g1-mul y0 lo)))
                     (binding (list env-context (a7-attr-name (a7-cv-attribute view))
                                    params lo hi d))
                     (res (rp-range-proof-verify *dr-instance* c-prime (- hi lo) proof
                                                 binding)))
                (cond ((eq res :abort) :abort)
                      ((not (eq res :valid)) :invalid)
                      (t params))))))))))
