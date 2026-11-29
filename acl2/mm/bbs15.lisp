; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; BBS-15 (draft-irtf-cfrg-bbs-signatures-15), the BBS draft Annex A is based on: CoreSign
; (BBS-15 §3.6.1) and CoreVerify (BBS-15 §3.6.2) with the utilities they use,
; messages_to_scalars (BBS-15 §4.1.2), calculate_domain (BBS-15 §4.2.3),
; multi_exponentiation_g1 (BBS-15 §4.2.4), serialize (BBS-15 §4.2.5.1), signature_to_octets
; (BBS-15 §4.2.5.2), octets_to_signature (BBS-15 §4.2.5.3) and octets_to_pubkey
; (BBS-15 §4.2.5.6); hash_to_scalar (BBS-15 §4.2.2) is mm-hash-to-scalar (hash.lisp), whose
; text is the same in BBS-12 and BBS-15. Each function is compared with its BBS-12 model
; (core.lisp, messages.lisp), and MM-1 and MM-1b are restated against BBS-15.
;
; BBS-12 versus BBS-15 (every function, on every input):
;  - serialize, signature_to_octets, octets_to_signature, octets_to_pubkey,
;    messages_to_scalars: equal (mm-bbs15-serialize-is-bbs12, ...). (BBS-15 §4.2.5.1 drops
;    "an ASCII string" from serialize's inputs and calls its output "an octet string" where
;    BBS-12 said "a scalar value"; the procedure is unchanged.)
;  - calculate_domain: BBS-15's takes the whole generator vector, BBS-12's takes Q_1 and
;    H_Points; on a non-empty vector they are equal (mm-bbs15-calculate-domain-is-bbs12). BBS-15
;    lists the empty vector as excluded ("non empty array"); there L = -1 is not serializable
;    and the model returns INVALID, or ABORT for an over-long header
;    (mm-bbs15-calculate-domain-empty).
;  - CoreSign, CoreVerify: BBS-15 has no deserialization step "if length(generators) != L + 1,
;    return INVALID"; a mismatch makes multi_exponentiation_g1 ABORT ("ABORT if:
;    length(points) != length(scalars)", BBS-15 §4.2.4), which ends the operation (BBS-15 §3.6: "the calling
;    operation MUST also immediately abort"). So on length(generators) = length(messages) + 1
;    both are equal; otherwise BBS-12 returns INVALID and BBS-15 returns what calculate_domain
;    or the hash of e returned if that failed, else ABORT (mm-bbs15-core-sign-vs-bbs12,
;    mm-bbs15-core-verify-vs-bbs12). Both fail on the same inputs, and when either succeeds
;    they return the same value (mm-bbs15-core-sign-fails-iff-bbs12,
;    mm-bbs15-core-sign-agrees-with-bbs12, mm-bbs15-core-verify-valid-iff-bbs12).
;
; MM-1 against BBS-15 (the profile's CoreSign and CoreVerify equal BBS-15's on every input
; they accept, and reject only additional inputs):
;  - mm-1-core-sign-extra-rejections-bbs15, mm-1-core-sign-refines-bbs15,
;    mm-1-core-sign-is-bbs15-a-e;
;  - mm-1-core-verify-extra-rejections-bbs15, mm-1-core-verify-refines-bbs15;
;  - mm-1-octets-to-signature-extra-rejections-bbs15,
;    mm-1-octets-to-pubkey-extra-rejections-bbs15.
; MM-1b against BBS-15: mm-1b-all-octets-is-bbs15-map, mm-1b-sign-is-bbs15-core-sign,
; mm-1b-verify-valid-is-bbs15-valid.
;
; Representation as in core.lisp: serialize's fields are typed (:G1, :G2, :SCALAR, :UINT);
; INVALID and ABORT are :INVALID and :ABORT. An ABORT of a utility is checked by its ABORT
; condition (mm-bbs15-multi-exp-abortp), not by comparing a point with :ABORT, since the curve
; model does not say that :ABORT is not a point.

(in-package "ETSI-CD")

(include-book "interface")

;; ---------------------------------------------------------------------------------------------
;; serialize (BBS-15 §4.2.5.1)

;; BBS-15 §4.2.5.1 serialize, steps 3-8 for one element el of input_array, with the field
;; typing of core.lisp ("el is a scalar" is BBS-15 §1.1's "an integer between 0 and r-1").
;; The text decides scalar versus integer by value, so read literally every integer below
;; 2^64 is "a scalar" and step 6 is never reached (L would take 32 octets); the model types
;; each field, as the test vectors require (the same text in BBS-12).
(defun mm-bbs15-serialize-element (field)
  (let ((ty (car field))
        (el (cdr field)))
    (cond ((and (eq ty :g1) (mm-g1p el)) (mm-point-to-octets-e1 el))     ; 3.
          ((and (eq ty :g2) (mm-g2p el)) (mm-point-to-octets-e2 el))     ; 4.
          ((and (eq ty :scalar) (mm-canonical-scalar el))                 ; 5.
           (mm-i2osp el *mm-s-len*))
          ((and (eq ty :uint) (natp el) (<= el (- (expt 2 64) 1)))        ; 6.
           (mm-i2osp el 8))                                               ; 7.
          (t :invalid))))                                                 ; 8.

;; BBS-15 §4.2.5.1 serialize(input_array): steps 1-2 and 9-10.
(defun mm-bbs15-serialize (fields)
  (if (endp fields)
      nil
    (let ((el-octs (mm-bbs15-serialize-element (car fields))))
      (if (eq el-octs :invalid)
          :invalid
        (let ((rest (mm-bbs15-serialize (cdr fields))))
          (if (eq rest :invalid) :invalid (append el-octs rest)))))))

;; ---------------------------------------------------------------------------------------------
;; calculate_domain (BBS-15 §4.2.3)

;; BBS-15 §4.2.3 calculate_domain(PK, generators, header, api_id).
;;   Definitions 1: hash_to_scalar_dst = api_id || "H2S_" (mm-h2s-dst, core.lisp).
;;   Deserialization 1: L = length(generators) - 1.
;;   ABORT if: 1. length(header) > 2^64 - 1; 2. L > 2^64 - 1.
;;   Procedure 1: dom_array = (L, ...generators); 2: dom_octs = serialize(dom_array) || api_id;
;;   3: dom_input = PK || dom_octs || I2OSP(length(header), 8) || header;
;;   4: return hash_to_scalar(dom_input, hash_to_scalar_dst).
;; The text does not check serialize's INVALID (a generator that is not a point of G1, or
;; L = -1 for the empty vector, which the input description excludes: "non empty array of
;; points of G1"); as in the BBS-12 model, the model returns INVALID. L is typed
;; :UINT (8 octets).
(defun mm-bbs15-calculate-domain (pk generators header api-id)
  (let ((l (- (len generators) 1)))
    (if (or (> (len header) (- (expt 2 64) 1))
            (> l (- (expt 2 64) 1)))
        :abort
      (let ((ser (mm-bbs15-serialize (cons (cons :uint l) (mm-g1-fields generators)))))
        (if (eq ser :invalid)
            :invalid
          (let* ((dom-octs (append ser api-id))
                 (dom-input (append pk dom-octs (mm-i2osp (len header) 8) header)))
            (mm-hash-to-scalar dom-input (mm-h2s-dst api-id))))))))

;; ---------------------------------------------------------------------------------------------
;; multi_exponentiation_g1 (BBS-15 §4.2.4)

;; BBS-15 §4.2.4 "ABORT if: 1. length(points) != length(scalars)".
(defun mm-bbs15-multi-exp-abortp (points scalars)
  (not (equal (len points) (len scalars))))

;; BBS-15 §4.2.4 procedure steps 2-3: for i in (0, ..., length(scalars) - 1):
;; P = P + points[i] * scalars(i), from the accumulator P.
(defun mm-bbs15-multi-exp-loop (p points scalars)
  (if (endp scalars)
      p
    (mm-bbs15-multi-exp-loop (mm-g1-add p (mm-g1-mul (car points) (car scalars)))
                             (cdr points) (cdr scalars))))

;; BBS-15 §4.2.4 P = multi_exponentiation_g1(points, scalars): step 1 P = Identity_G1, steps
;; 2-3 the loop, step 4 return P.
(defun mm-bbs15-multi-exponentiation-g1 (points scalars)
  (if (mm-bbs15-multi-exp-abortp points scalars)
      :abort
    (mm-bbs15-multi-exp-loop (mm-g1-identity) points scalars)))

;; ---------------------------------------------------------------------------------------------
;; The signature codec (BBS-15 §4.2.5.2, §4.2.5.3) and octets_to_pubkey (BBS-15 §4.2.5.6)

;; BBS-15 §4.2.5.2 signature_to_octets((A, e)) = serialize((A, e)).
(defun mm-bbs15-signature-to-octets (a e)
  (mm-bbs15-serialize (list (cons :g1 a) (cons :scalar e))))

;; BBS-15 §4.2.5.3 octets_to_signature(signature_octets): (list A e) or INVALID.
(defun mm-bbs15-octets-to-signature (signature-octets)
  (if (not (equal (len signature-octets) (+ *mm-p-len* *mm-s-len*)))          ; 1.-2.
      :invalid
    (let ((a (mm-octets-to-point-e1 (mm-slice signature-octets 0 (- *mm-p-len* 1))))) ; 3.-4.
      (cond ((eq a :invalid) :invalid)                                             ; 5.
            ((equal a (mm-g1-identity)) :invalid)                                  ; 6.
            ((equal (mm-subgroup-check-g1 a) :invalid) :invalid)                   ; 7.
            (t (let ((e (mm-os2ip (mm-slice signature-octets *mm-p-len*             ; 8.-10.
                                            (+ *mm-p-len* *mm-s-len* -1)))))
                 (if (or (equal e 0) (>= e *mm-r*))                                ; 11.
                     :invalid
                   (list a e))))))))                                               ; 12.

;; BBS-15 §4.2.5.6 W = octets_to_pubkey(PK).
(defun mm-bbs15-octets-to-pubkey (pk)
  (let ((w (mm-octets-to-point-e2 pk)))                                            ; 1.
    (cond ((eq w :invalid) :invalid)                                               ; 2.
          ((equal (mm-subgroup-check-g2 w) :invalid) :invalid)                     ; 3.
          ((equal w (mm-g2-identity)) :invalid)                                    ; 4.
          (t w))))                                                                 ; 5.

;; ---------------------------------------------------------------------------------------------
;; messages_to_scalars (BBS-15 §4.1.2)

;; BBS-15 §4.1.2 messages_to_scalars(messages, api_id). ABORT if length(messages) > 2^64 - 1;
;; map_dst = api_id || "MAP_MSG_TO_SCALAR_AS_HASH_" (mm-map-dst, messages.lisp); "for i in
;; (1, ..., L): msg_scalar_i = hash_to_scalar(messages[i], map_dst)", read, as in the BBS-12
;; model, as the i-th message in order (with BBS-15 §1.2's zero-based X[i] the text's
;; messages[i] would be off by one: messages[L] does not exist; the same text in BBS-12).
;; hash_to_scalar's ABORT propagates.
(defun mm-bbs15-messages-to-scalars-loop (messages map-dst)
  (if (endp messages)
      nil
    (let ((s (mm-hash-to-scalar (car messages) map-dst)))
      (if (eq s :abort)
          :abort
        (let ((rest (mm-bbs15-messages-to-scalars-loop (cdr messages) map-dst)))
          (if (eq rest :abort) :abort (cons s rest)))))))

(defun mm-bbs15-messages-to-scalars (messages api-id)
  (if (> (len messages) (- (expt 2 64) 1))
      :abort
    (mm-bbs15-messages-to-scalars-loop messages (mm-map-dst api-id))))

;; ---------------------------------------------------------------------------------------------
;; CoreSign and CoreVerify (BBS-15 §3.6.1, §3.6.2)

;; BBS-15 §3.6.1 procedure step 2 (no deserialization step precedes it):
;; e = hash_to_scalar(serialize((SK, ...messages, domain)), hash_to_scalar_dst).
(defun mm-bbs15-sign-e (sk messages domain api-id)
  (let ((ser (mm-bbs15-serialize (mm-scalar-fields (cons sk (append messages (list domain)))))))
    (if (eq ser :invalid)
        :invalid
      (mm-hash-to-scalar ser (mm-h2s-dst api-id)))))

;; BBS-15 §3.6.1 step 3 (and §3.6.2 step 2): the points and scalars of
;; B = multi_exponentiation_g1((P1, ...generators), (1, domain, ...messages)).
(defun mm-bbs15-b-points (generators)
  (cons (mm-g1-p1) generators))

(defun mm-bbs15-b-scalars (messages domain)
  (cons 1 (cons domain messages)))

(defun mm-bbs15-b (generators messages domain)
  (mm-bbs15-multi-exponentiation-g1 (mm-bbs15-b-points generators)
                                    (mm-bbs15-b-scalars messages domain)))

;; BBS-15 §3.6.1 step 4: A = B * (1 / (SK + e)).
(defun mm-bbs15-a (b sk e)
  (mm-g1-mul b (mm-inverse (+ sk e))))

;; BBS-15 §3.6.1 CoreSign(SK, PK, generators, header, messages, api_id). Every utility that
;; fails ends the operation with its result (BBS-15 §3.6 note for ABORT; INVALID of serialize as in
;; the BBS-12 model).
(defun mm-bbs15-core-sign (sk pk generators header messages api-id)
  (let ((domain (mm-bbs15-calculate-domain pk generators header api-id)))     ; 1.
    (if (mm-failp domain)
        domain
      (let ((e (mm-bbs15-sign-e sk messages domain api-id)))                  ; 2.
        (if (mm-failp e)
            e
          (if (mm-bbs15-multi-exp-abortp (mm-bbs15-b-points generators)       ; 3. ABORT
                                         (mm-bbs15-b-scalars messages domain))
              :abort
            (mm-bbs15-signature-to-octets                                     ; 5.
             (mm-bbs15-a (mm-bbs15-b generators messages domain) sk e)        ; 3.-4.
             e)))))))

;; BBS-15 §3.6.2 CoreVerify(PK, signature, generators, header, messages, api_id).
(defun mm-bbs15-core-verify (pk signature generators header messages api-id)
  (let ((signature-result (mm-bbs15-octets-to-signature signature)))         ; deser. 1.
    (if (eq signature-result :invalid)                                        ; deser. 2.
        :invalid
      (let ((a (car signature-result))                                        ; deser. 3.
            (e (cadr signature-result))
            (w (mm-bbs15-octets-to-pubkey pk)))                               ; deser. 4.
        (if (eq w :invalid)                                                   ; deser. 5.
            :invalid
          (let ((domain (mm-bbs15-calculate-domain pk generators header api-id))) ; 1.
            (cond ((mm-failp domain) domain)
                  ((mm-bbs15-multi-exp-abortp (mm-bbs15-b-points generators)  ; 2. ABORT
                                              (mm-bbs15-b-scalars messages domain))
                   :abort)
                  ((not (equal (mm-gt-mul (mm-pairing a w)                    ; 3.
                                          (mm-pairing (mm-g1-sub (mm-g1-mul a e)
                                                                 (mm-bbs15-b generators
                                                                             messages domain))
                                                      (mm-g2-bp2)))
                               (mm-gt-identity)))
                   :invalid)
                  (t :valid))))))))                                           ; 4.

;; ---------------------------------------------------------------------------------------------
;; BBS-12 versus BBS-15: the utilities

;; core.lisp's rules that rewrite BBS-12's values into the profile's (and back) are kept off
;; here, so that BBS-15's functions are compared with BBS-12's as written; so is std's
;; take-of-too-many, which would rewrite the take of BBS-12's (H_1, ..., H_L).
(local (in-theory (disable mm-bbs12-serialize-is-serialize
                           mm-bbs12-calculate-domain-is-calculate-domain
                           mm-core-sign-domain mm-core-sign-e mm-core-sign-b mm-core-sign-a
                           mm-core-sign-signature-to-octets
                           mm-dot-acc-is-bbs12-sum mm-add-dot-is-bbs12-sum
                           acl2::take-of-too-many)))

(defthm mm-bbs15-serialize-is-bbs12
  (equal (mm-bbs15-serialize fields)
         (mm-bbs12-serialize fields))
  :hints (("Goal" :in-theory (enable mm-bbs12-serialize))))

(defthm mm-bbs15-signature-to-octets-is-bbs12
  (equal (mm-bbs15-signature-to-octets a e)
         (mm-bbs12-signature-to-octets a e))
  :hints (("Goal" :in-theory (enable mm-bbs12-signature-to-octets))))

(defthm mm-bbs15-octets-to-signature-is-bbs12
  (equal (mm-bbs15-octets-to-signature signature-octets)
         (mm-bbs12-octets-to-signature signature-octets)))

(defthm mm-bbs15-octets-to-pubkey-is-bbs12
  (equal (mm-bbs15-octets-to-pubkey pk)
         (mm-bbs12-octets-to-pubkey pk)))

(local
 (defthm mm-bbs15-messages-to-scalars-loop-is-bbs12
   (equal (mm-bbs15-messages-to-scalars-loop messages map-dst)
          (mm-bbs12-messages-to-scalars-loop messages map-dst))))

(defthm mm-bbs15-messages-to-scalars-is-bbs12
  (equal (mm-bbs15-messages-to-scalars messages api-id)
         (mm-bbs12-messages-to-scalars messages api-id)))

(defthm mm-bbs15-sign-e-is-bbs12
  (equal (mm-bbs15-sign-e sk messages domain api-id)
         (mm-bbs12-sign-e sk messages domain api-id))
  :hints (("Goal" :in-theory (enable mm-bbs12-sign-e))))

(defthm mm-bbs15-a-is-bbs12
  (equal (mm-bbs15-a b sk e)
         (mm-bbs12-a b sk e))
  :hints (("Goal" :in-theory (enable mm-bbs12-a))))

;; calculate_domain: BBS-15's on a non-empty generator vector is BBS-12's on its first point
;; (Q_1) and the rest (H_Points).
(defthm mm-bbs15-calculate-domain-is-bbs12
  (implies (consp generators)
           (equal (mm-bbs15-calculate-domain pk generators header api-id)
                  (mm-bbs12-calculate-domain pk (car generators) (cdr generators) header
                                             api-id)))
  :hints (("Goal" :in-theory (enable mm-bbs12-calculate-domain))))

;; On the empty vector (excluded by BBS-15's input description), L = -1 is not serializable.
(defthm mm-bbs15-calculate-domain-empty
  (implies (not (consp generators))
           (equal (mm-bbs15-calculate-domain pk generators header api-id)
                  (if (> (len header) (- (expt 2 64) 1)) :abort :invalid))))

;; calculate_domain returns a canonical scalar unless it fails (as BBS-12's).
(defthm mm-bbs15-calculate-domain-range
  (implies (not (mm-failp (mm-bbs15-calculate-domain pk generators header api-id)))
           (mm-canonical-scalar (mm-bbs15-calculate-domain pk generators header api-id)))
  :hints (("Goal" :in-theory (enable mm-hash-to-scalar-range))))

;; BBS-12's calculate_domain and its sum read their point vectors only up to their length.
(local
 (defthm mm-len-of-take
   (implies (natp n)
            (equal (len (take n x)) n))))

(local
 (defthm mm-g1-fields-of-take
   (implies (equal (len x) n)
            (equal (mm-g1-fields (take n x))
                   (mm-g1-fields x)))))

(local
 (defthm mm-bbs12-calculate-domain-of-take
   (implies (equal (len hs) n)
            (equal (mm-bbs12-calculate-domain pk q1 (take n hs) header api-id)
                   (mm-bbs12-calculate-domain pk q1 hs header api-id)))
   :hints (("Goal" :in-theory (enable mm-bbs12-calculate-domain)))))

(local
 (defthm mm-bbs12-sum-of-take-len
   (equal (mm-bbs12-sum acc (take (len ps) ps) xs)
          (mm-bbs12-sum acc ps xs))
   :hints (("Goal" :in-theory (enable mm-bbs12-sum)
            :induct (mm-bbs12-sum acc ps xs)
            :expand ((:free (n) (take n ps)))))))

(local
 (defthm mm-bbs12-sum-of-take
   (implies (equal (len ps) n)
            (equal (mm-bbs12-sum acc (take n ps) xs)
                   (mm-bbs12-sum acc ps xs)))))

;; domain: BBS-12's domain (calculate_domain(PK, Q_1, (H_1, ..., H_L), header, api_id)) is
;; BBS-15's calculate_domain(PK, generators, header, api_id) when length(generators) = L + 1.
(defthm mm-bbs12-domain-is-bbs15
  (implies (equal (len generators) (+ 1 (len messages)))
           (equal (mm-bbs12-domain pk generators header messages api-id)
                  (mm-bbs15-calculate-domain pk generators header api-id)))
  :hints (("Goal" :in-theory (enable mm-bbs12-domain)
           :expand ((len generators)))))

;; The loop of multi_exponentiation_g1 is BBS-12's left-to-right sum when there are as many
;; points as scalars.
(defthm mm-bbs15-multi-exp-loop-is-bbs12-sum
  (implies (equal (len ps) (len xs))
           (equal (mm-bbs15-multi-exp-loop acc ps xs)
                  (mm-bbs12-sum acc ps xs)))
  :hints (("Goal" :in-theory (enable mm-bbs12-sum)
           :induct (mm-bbs15-multi-exp-loop acc ps xs))))

;; G1 is a group with identity Identity_G1, and P1 * 1 = P1 (A.2.5, A.2.7; the curve model).
(defthm mm-bbs15-identity-plus-p1
  (equal (mm-g1-add (mm-g1-identity) (mm-g1-mul (mm-g1-p1) 1))
         (mm-g1-p1))
  :hints (("Goal" :use ((:instance curve-g1-mul-1 (p (mm-g1-p1)))
                        (:instance curve-g1-add-comm (p (mm-g1-identity)) (q (mm-g1-p1)))
                        (:instance curve-g1-add-identity (p (mm-g1-p1)))))))

;; multi_exponentiation_g1 aborts in CoreSign and CoreVerify exactly on BBS-12's
;; deserialization failure length(generators) != L + 1.
(defthm mm-bbs15-b-abortp
  (equal (mm-bbs15-multi-exp-abortp (mm-bbs15-b-points generators)
                                    (mm-bbs15-b-scalars messages domain))
         (not (equal (len generators) (+ 1 (len messages))))))

;; B as a sum: multi_exponentiation_g1((P1, ...generators), (1, domain, ...messages)) and
;; BBS-12's P1 + Q_1 * domain + H_1 * msg_1 + ... + H_L * msg_L are both
;; ((P1 + Q_1 * domain) + H_1 * msg_1) + ... when length(generators) = L + 1.
(local
 (defthm mm-bbs15-multi-exp-of-b
   (implies (equal (len generators) (+ 1 (len messages)))
            (equal (mm-bbs15-multi-exponentiation-g1 (cons (mm-g1-p1) generators)
                                                     (cons 1 (cons domain messages)))
                   (mm-bbs12-sum (mm-g1-add (mm-g1-p1) (mm-g1-mul (car generators) domain))
                                 (cdr generators) messages)))
   :hints (("Goal" :in-theory (enable mm-bbs12-sum)
            :expand ((len generators)
                     (mm-bbs12-sum (mm-g1-identity) (cons (mm-g1-p1) generators)
                                   (cons 1 (cons domain messages)))
                     (mm-bbs12-sum (mm-g1-add (mm-g1-identity) (mm-g1-mul (mm-g1-p1) 1))
                                   generators (cons domain messages)))))))

(local
 (defthm mm-bbs12-b-as-sum
   (implies (equal (len generators) (+ 1 (len messages)))
            (equal (mm-bbs12-b generators messages domain)
                   (mm-bbs12-sum (mm-g1-add (mm-g1-p1) (mm-g1-mul (car generators) domain))
                                 (cdr generators) messages)))
   :hints (("Goal" :in-theory (enable mm-bbs12-b)
            :expand ((len generators))))))

;; B: BBS-15's B is BBS-12's when length(generators) = L + 1.
(defthm mm-bbs15-b-is-bbs12
  (implies (equal (len generators) (+ 1 (len messages)))
           (equal (mm-bbs15-b generators messages domain)
                  (mm-bbs12-b generators messages domain)))
  :hints (("Goal" :in-theory (e/d (mm-bbs15-b-points mm-bbs15-b-scalars)
                                  (mm-bbs15-multi-exponentiation-g1)))))

(in-theory (disable mm-bbs15-calculate-domain mm-bbs15-sign-e mm-bbs15-b mm-bbs15-a
                    mm-bbs15-b-points mm-bbs15-b-scalars mm-bbs15-multi-exp-abortp
                    mm-bbs15-multi-exponentiation-g1
                    mm-bbs15-signature-to-octets mm-bbs15-octets-to-signature
                    mm-bbs15-octets-to-pubkey mm-bbs15-serialize
                    mm-bbs15-messages-to-scalars))

;; ---------------------------------------------------------------------------------------------
;; BBS-12 versus BBS-15: CoreSign and CoreVerify

;; The exact difference of CoreSign. With length(generators) = length(messages) + 1, BBS-15's
;; CoreSign is BBS-12's. Otherwise BBS-12 returns INVALID (its deserialization step 2), and
;; BBS-15 returns calculate_domain's failure, else the failure of e's serialize or
;; hash_to_scalar, else ABORT (multi_exponentiation_g1).
(defthm mm-bbs15-core-sign-vs-bbs12
  (equal (mm-bbs15-core-sign sk pk generators header messages api-id)
         (if (equal (len generators) (+ 1 (len messages)))
             (mm-bbs12-core-sign sk pk generators header messages api-id)
           (let* ((domain (mm-bbs15-calculate-domain pk generators header api-id))
                  (e (mm-bbs15-sign-e sk messages domain api-id)))
             (cond ((mm-failp domain) domain)
                   ((mm-failp e) e)
                   (t :abort)))))
  :hints (("Goal" :in-theory (disable mm-bbs15-calculate-domain-is-bbs12))))

(local
 (defthm mm-bbs12-core-sign-length-mismatch
   (implies (not (equal (len generators) (+ 1 (len messages))))
            (equal (mm-bbs12-core-sign sk pk generators header messages api-id)
                   :invalid))))

;; Both CoreSigns fail on the same inputs, and return the same signature when either succeeds.
(defthm mm-bbs15-core-sign-fails-iff-bbs12
  (iff (mm-failp (mm-bbs15-core-sign sk pk generators header messages api-id))
       (mm-failp (mm-bbs12-core-sign sk pk generators header messages api-id)))
  :hints (("Goal" :in-theory (disable mm-bbs12-core-sign))))

(defthm mm-bbs15-core-sign-agrees-with-bbs12
  (implies (or (not (mm-failp (mm-bbs15-core-sign sk pk generators header messages api-id)))
               (not (mm-failp (mm-bbs12-core-sign sk pk generators header messages api-id))))
           (equal (mm-bbs15-core-sign sk pk generators header messages api-id)
                  (mm-bbs12-core-sign sk pk generators header messages api-id)))
  :hints (("Goal" :in-theory (disable mm-bbs12-core-sign))))

;; The exact difference of CoreVerify. Once the signature and the public key decode, with
;; length(generators) = length(messages) + 1 BBS-15's CoreVerify is BBS-12's; otherwise
;; BBS-12 returns INVALID (its deserialization step 7) and BBS-15 returns calculate_domain's
;; failure, else ABORT (multi_exponentiation_g1).
(defthm mm-bbs15-core-verify-vs-bbs12
  (equal (mm-bbs15-core-verify pk signature generators header messages api-id)
         (if (or (equal (len generators) (+ 1 (len messages)))
                 (eq (mm-bbs12-octets-to-signature signature) :invalid)
                 (eq (mm-bbs12-octets-to-pubkey pk) :invalid))
             (mm-bbs12-core-verify pk signature generators header messages api-id)
           (let ((domain (mm-bbs15-calculate-domain pk generators header api-id)))
             (if (mm-failp domain) domain :abort))))
  :hints (("Goal" :in-theory (disable mm-bbs15-calculate-domain-is-bbs12))))

(local
 (defthm mm-bbs12-core-verify-length-mismatch
   (implies (not (equal (len generators) (+ 1 (len messages))))
            (equal (mm-bbs12-core-verify pk signature generators header messages api-id)
                   :invalid))))

;; Both CoreVerifys return VALID on the same inputs.
(defthm mm-bbs15-core-verify-valid-iff-bbs12
  (equal (equal (mm-bbs15-core-verify pk signature generators header messages api-id) :valid)
         (equal (mm-bbs12-core-verify pk signature generators header messages api-id) :valid))
  :hints (("Goal" :in-theory (disable mm-bbs12-core-verify mm-bbs15-core-verify))))

(in-theory (disable mm-bbs15-core-sign mm-bbs15-core-verify))

;; ---------------------------------------------------------------------------------------------
;; MM-1 against BBS-15

;; The decoders' extra rejections against BBS-15's decoders (§4.2.5.3, §4.2.5.6): a
;; non-canonical encoding of A; a public key of length other than 96 or non-canonical.
(defthm mm-1-octets-to-signature-extra-rejections-bbs15
  (equal (mm-octets-to-signature sig)
         (let ((bbs (mm-bbs15-octets-to-signature sig)))
           (if (and (not (eq bbs :invalid))
                    (equal (mm-point-to-octets-e1 (car bbs)) (mm-slice sig 0 47)))
               bbs
             :invalid)))
  :hints (("Goal" :use mm-1-octets-to-signature-extra-rejections
           :in-theory (disable mm-1-octets-to-signature-extra-rejections
                               mm-octets-to-signature mm-bbs12-octets-to-signature))))

(defthm mm-1-octets-to-pubkey-extra-rejections-bbs15
  (equal (mm-octets-to-pubkey pk)
         (let ((bbs (mm-bbs15-octets-to-pubkey pk)))
           (if (and (not (eq bbs :invalid))
                    (equal (len pk) 96)
                    (equal (mm-point-to-octets-e2 bbs) pk))
               bbs
             :invalid)))
  :hints (("Goal" :use mm-1-octets-to-pubkey-extra-rejections
           :in-theory (disable mm-1-octets-to-pubkey-extra-rejections
                               mm-octets-to-pubkey mm-bbs12-octets-to-pubkey))))

;; MM-1 (CoreSign, extra rejections). The profile's CoreSign is BBS-15's CoreSign on the same
;; inputs, except where it rejects: SK not in (0, r); PK not decoding to SK * BP2; messages
;; not a valid_message_vector; generators not valid_generators (this includes BBS-15's
;; multi_exponentiation_g1 ABORT on length(generators) != L + 1, where the profile returns
;; INVALID); e = 0; SK + e = 0 mod r; B = Identity_G1. Every other failure (ABORT for an
;; over-long header or api_id) is BBS-15's. domain, e and B are BBS-15's values.
(defthm mm-1-core-sign-extra-rejections-bbs15
  (equal (mm-core-sign sk pk generators header messages api-id)
         (let* ((bbs (mm-bbs15-core-sign sk pk generators header messages api-id))
                (domain (mm-bbs15-calculate-domain pk generators header api-id))
                (e (mm-bbs15-sign-e sk messages domain api-id))
                (b (mm-bbs15-b generators messages domain))
                (w (mm-octets-to-pubkey pk)))
           (cond ((not (and (integerp sk) (< 0 sk) (< sk *mm-r*))) :invalid)
                 ((or (eq w :invalid) (not (equal w (mm-g2-mul (mm-g2-bp2) sk)))) :invalid)
                 ((not (mm-valid-message-vector messages)) :invalid)
                 ((not (mm-valid-generators generators (len messages))) :invalid)
                 ((mm-failp bbs) bbs)
                 ((equal e 0) :invalid)
                 ((equal (mod (+ sk e) *mm-r*) 0) :invalid)
                 ((equal b (mm-g1-identity)) :invalid)
                 (t bbs))))
  :hints (("Goal" :use mm-1-core-sign-extra-rejections
           :in-theory (disable mm-1-core-sign-extra-rejections mm-bbs15-calculate-domain-is-bbs12
                               mm-core-sign mm-bbs12-core-sign mm-octets-to-pubkey
                               mm-1-octets-to-pubkey-extra-rejections-bbs15))))

;; MM-1 (CoreSign, refinement). Whenever the profile's CoreSign returns a signature, BBS-15's
;; CoreSign returns the same octet string on the same inputs.
(defthm mm-1-core-sign-refines-bbs15
  (implies (not (mm-failp (mm-core-sign sk pk generators header messages api-id)))
           (equal (mm-core-sign sk pk generators header messages api-id)
                  (mm-bbs15-core-sign sk pk generators header messages api-id)))
  :hints (("Goal" :use mm-1-core-sign-extra-rejections-bbs15
           :in-theory (disable mm-1-core-sign-extra-rejections-bbs15 mm-core-sign
                               mm-bbs15-core-sign-vs-bbs12 mm-octets-to-pubkey
                               mm-1-octets-to-pubkey-extra-rejections-bbs15))))

;; length(generators) = L + 1 under valid_generators, in the form the lemmas above need.
(local
 (defthm mm-valid-generators-len-cdr
   (implies (and (mm-valid-generators generators l)
                 (natp l))
            (equal (len (cdr generators)) l))
   :hints (("Goal" :use mm-valid-generators-len
            :expand ((len generators))
            :in-theory (disable mm-valid-generators-len)))))

;; MM-1 (CoreSign, the values). Whenever the profile's CoreSign returns a signature, it is
;; point_to_octets_E1(A) || I2OSP(e, 32) with BBS-15's formulas (§3.6.1):
;;   domain = calculate_domain(PK, generators, header, api_id),
;;   e = hash_to_scalar(serialize((SK, ...messages, domain)), api_id || "H2S_"),
;;   B = multi_exponentiation_g1((P1, ...generators), (1, domain, ...messages)),
;;   A = B * (1 / (SK + e)).
(defthm mm-1-core-sign-is-bbs15-a-e
  (implies (not (mm-failp (mm-core-sign sk pk generators header messages api-id)))
           (equal (mm-core-sign sk pk generators header messages api-id)
                  (let* ((domain (mm-bbs15-calculate-domain pk generators header api-id))
                         (e (mm-hash-to-scalar
                             (mm-bbs15-serialize
                              (mm-scalar-fields (cons sk (append messages (list domain)))))
                             (mm-h2s-dst api-id)))
                         (b (mm-bbs15-multi-exponentiation-g1
                             (cons (mm-g1-p1) generators)
                             (cons 1 (cons domain messages))))
                         (a (mm-g1-mul b (mm-inverse (+ sk e)))))
                    (append (mm-point-to-octets-e1 a) (mm-i2osp e 32)))))
  :hints (("Goal" :use (mm-1-core-sign-is-bbs12-a-e mm-core-sign-success)
           :in-theory (disable mm-1-core-sign-is-bbs12-a-e mm-core-sign mm-octets-to-pubkey
                               mm-1-octets-to-pubkey-extra-rejections-bbs15
                               mm-1-core-sign-refines-bbs15 mm-1-core-sign-extra-rejections-bbs15
                               mm-1-core-sign-refines-bbs12 mm-1-core-sign-extra-rejections))))

;; MM-1 (CoreVerify, extra rejections). The profile's CoreVerify is BBS-15's CoreVerify,
;; except that it returns INVALID when its stricter decoders reject (above), when messages is
;; not a valid_message_vector, or when generators is not valid_generators (this includes
;; BBS-15's multi_exponentiation_g1 ABORT on length(generators) != L + 1).
(defthm mm-1-core-verify-extra-rejections-bbs15
  (equal (mm-core-verify pk signature generators header messages api-id)
         (if (and (not (eq (mm-octets-to-signature signature) :invalid))
                  (not (eq (mm-octets-to-pubkey pk) :invalid))
                  (mm-valid-message-vector messages)
                  (mm-valid-generators generators (len messages)))
             (mm-bbs15-core-verify pk signature generators header messages api-id)
           :invalid))
  :hints (("Goal" :use mm-1-core-verify-extra-rejections
           :in-theory (disable mm-1-core-verify-extra-rejections
                               mm-core-verify mm-bbs12-core-verify
                               mm-octets-to-signature mm-octets-to-pubkey
                               mm-1-octets-to-signature-extra-rejections-bbs15
                               mm-1-octets-to-pubkey-extra-rejections-bbs15))))

;; MM-1 (CoreVerify, refinement). If the profile's CoreVerify returns VALID, so does BBS-15's.
(defthm mm-1-core-verify-refines-bbs15
  (implies (equal (mm-core-verify pk signature generators header messages api-id) :valid)
           (equal (mm-bbs15-core-verify pk signature generators header messages api-id)
                  :valid))
  :hints (("Goal" :use mm-1-core-verify-extra-rejections-bbs15
           :in-theory (disable mm-1-core-verify-extra-rejections-bbs15 mm-core-verify
                               mm-bbs15-core-verify-vs-bbs12 mm-bbs15-core-verify-valid-iff-bbs12
                               mm-octets-to-signature mm-octets-to-pubkey
                               mm-1-octets-to-signature-extra-rejections-bbs15
                               mm-1-octets-to-pubkey-extra-rejections-bbs15))))

;; ---------------------------------------------------------------------------------------------
;; MM-1b against BBS-15

;; MM-1b (the map). With L <= 2^64 - 2 messages, every one an octet string typed OCTETS,
;; messages_to_scalars is BBS-15's messages_to_scalars (§4.1.2) under the same api_id.
(defthm mm-1b-all-octets-is-bbs15-map
  (implies (and (mm-all-octets-p message-types messages)
                (equal (len message-types) (len messages))
                (<= (len messages) *mm-max-l*))
           (equal (mm-messages-to-scalars messages message-types api-id)
                  (mm-bbs15-messages-to-scalars messages api-id)))
  :hints (("Goal" :use mm-1b-all-octets-is-bbs12-map
           :in-theory (disable mm-1b-all-octets-is-bbs12-map mm-messages-to-scalars
                               mm-bbs12-messages-to-scalars))))

;; MM-1b with MM-1. Whenever Sign returns a signature, it is BBS-15's CoreSign on the mapped
;; scalars and create_generators(L + 1, api_id).
(defthm mm-1b-sign-is-bbs15-core-sign
  (implies (not (mm-failp (mm-sign sk pk header messages message-types)))
           (equal (mm-sign sk pk header messages message-types)
                  (mm-bbs15-core-sign sk pk
                                      (mm-create-generators (+ (len messages) 1) *mm-api-id*)
                                      header
                                      (mm-messages-to-scalars messages message-types
                                                              *mm-api-id*)
                                      *mm-api-id*)))
  :hints (("Goal" :use (mm-1b-sign
                        (:instance mm-1-core-sign-refines-bbs15
                                   (generators (mm-create-generators (+ (len messages) 1)
                                                                     *mm-api-id*))
                                   (messages (mm-messages-to-scalars messages message-types
                                                                     *mm-api-id*))
                                   (api-id *mm-api-id*)))
           :in-theory (disable mm-1b-sign mm-1-core-sign-refines-bbs15 mm-sign
                               mm-messages-to-scalars mm-create-generators mm-core-sign
                               mm-1b-sign-is-bbs12-core-sign mm-bbs15-core-sign-vs-bbs12))))

;; MM-1b with MM-1. If Verify returns VALID, BBS-15's CoreVerify returns VALID on the mapped
;; scalars and create_generators(L + 1, api_id).
(defthm mm-1b-verify-valid-is-bbs15-valid
  (implies (equal (mm-verify pk signature header messages message-types) :valid)
           (equal (mm-bbs15-core-verify pk signature
                                        (mm-create-generators (+ (len messages) 1)
                                                              *mm-api-id*)
                                        header
                                        (mm-messages-to-scalars messages message-types
                                                                *mm-api-id*)
                                        *mm-api-id*)
                  :valid))
  :hints (("Goal" :use (mm-1b-verify
                        (:instance mm-1-core-verify-refines-bbs15
                                   (generators (mm-create-generators (+ (len messages) 1)
                                                                     *mm-api-id*))
                                   (messages (mm-messages-to-scalars messages message-types
                                                                     *mm-api-id*))
                                   (api-id *mm-api-id*)))
           :in-theory (disable mm-1b-verify mm-1-core-verify-refines-bbs15 mm-verify
                               mm-messages-to-scalars mm-create-generators mm-core-verify
                               mm-1b-verify-valid-is-bbs12-valid
                               mm-bbs15-core-verify-vs-bbs12
                               mm-bbs15-core-verify-valid-iff-bbs12))))
