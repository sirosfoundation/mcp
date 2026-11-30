; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; CoreSign and CoreVerify of the ETSI profile "BBS with Committed Disclosures"
; (TS 119 476-2 Annex A: A.5.6.2, A.5.6.3) and of BBS-12
; (draft-irtf-cfrg-bbs-signatures-12 §3.6.1, §3.6.2), with their utilities: serialize
; (A.6.2.4.2; BBS-12 §4.2.4.1), calculate_domain (A.6.2.3; BBS-12 §4.2.3), signature_to_octets
; and octets_to_signature (A.6.2.4.3-4; BBS-12 §4.2.4.2-3), decode_G1 and octets_to_pubkey
; (A.6.2.4.7; BBS-12 §4.2.4.6), valid_generators (A.6.1.4), dot (A.2.2).
;
; Annex A is based on BBS-15. MM-1 against BBS-15 is in
; bbs15.lisp, which models BBS-15's CoreSign, CoreVerify and utilities, proves each equal to
; the BBS-12 model of this book or states the difference, and restates the theorems below
; (mm-1-core-sign-refines-bbs15, ...). The BBS-12 theorems here are its lemmas.
;
; MM-1 against BBS-12:
;  - mm-1-core-sign-refines-bbs12: whenever CoreSign returns a signature, BBS-12's CoreSign
;    returns the same octets on the same inputs;
;  - mm-1-core-sign-is-bbs12-a-e: that signature is point_to_octets_E1(A) || I2OSP(e, 32)
;    with e = hash_to_scalar(serialize((SK, msg_1, ..., msg_L, domain)), api_id || "H2S_")
;    and A = B * (1 / (SK + e)), B = P1 + Q_1 * domain + H_1 * msg_1 + ... + H_L * msg_L, all
;    computed by the BBS-12 model;
;  - mm-1-core-sign-extra-rejections: CoreSign is BBS-12's CoreSign except for the listed
;    extra rejections (SK range, PK consistency, valid_message_vector, valid_generators,
;    e = 0, SK + e = 0 mod r, B = Identity_G1); signature_to_octets' own checks never fire;
;  - mm-1-core-verify-extra-rejections, mm-1-core-verify-refines-bbs12: CoreVerify is
;    BBS-12's CoreVerify except for the listed extra rejections (stricter decoders,
;    valid_message_vector, valid_generators); VALID implies BBS-12 VALID;
;  - mm-1-octets-to-signature-extra-rejections, mm-1-octets-to-pubkey-extra-rejections: the
;    decoders' extra checks (canonical re-encoding; the 96-octet public-key length).
;
; Typed vectors. serialize's input is "a vector of points of G1 or G2, scalars and unsigned
; integers, each typed by its field definition" (A.6.2.4.2). A field is (cons type value)
; with type :G1, :G2, :SCALAR or :UINT.

(in-package "ETSI-CD")

(include-book "group")
(local (include-book "kestrel/arithmetic-light/mod" :dir :system))

;; ---------------------------------------------------------------------------------------------
;; Typed fields

(defun mm-scalar-fields (xs)
  (if (endp xs)
      nil
    (cons (cons :scalar (car xs))
          (mm-scalar-fields (cdr xs)))))

(defun mm-g1-fields (ps)
  (if (endp ps)
      nil
    (cons (cons :g1 (car ps))
          (mm-g1-fields (cdr ps)))))

;; ---------------------------------------------------------------------------------------------
;; serialize (A.6.2.4.2)

;; A.6.2.4.2, the body of the FOR loop: el_octs of one field, or INVALID.
(defun mm-serialize-element (field)
  (let ((ty (car field))
        (el (cdr field)))
    (cond ((eq ty :g1) (if (mm-g1p el) (mm-point-to-octets-e1 el) :invalid))
          ((eq ty :g2) (if (mm-g2p el) (mm-point-to-octets-e2 el) :invalid))
          ((eq ty :scalar)
           (if (mm-canonical-scalar el) (mm-i2osp el *mm-s-len*) :invalid))
          ((eq ty :uint)
           ;; "IF el > 2^64 - 1 RETURN INVALID"; an unsigned-integer field holds a
           ;; non-negative integer.
           (if (and (natp el) (<= el (- (expt 2 64) 1))) (mm-i2osp el 8) :invalid))
          (t :invalid))))

;; A.6.2.4.2 serialize(input_array).
(defun mm-serialize (fields)
  (if (endp fields)
      nil
    (let ((el-octs (mm-serialize-element (car fields))))
      (if (eq el-octs :invalid)
          :invalid
        (let ((rest (mm-serialize (cdr fields))))
          (if (eq rest :invalid) :invalid (append el-octs rest)))))))

;; BBS-12 §4.2.4.1 serialize, steps 3-8, with the same field typing (the profile's A.6.2.4.2
;; note: "Scalar versus unsigned-integer typing is determined by the field's definition").
;; "el is a scalar" is BBS-12 §1.1's "an integer between 0 and r-1".
(defun mm-bbs12-serialize-element (field)
  (let ((ty (car field))
        (el (cdr field)))
    (cond ((and (eq ty :g1) (mm-g1p el)) (mm-point-to-octets-e1 el))
          ((and (eq ty :g2) (mm-g2p el)) (mm-point-to-octets-e2 el))
          ((and (eq ty :scalar) (mm-canonical-scalar el)) (mm-i2osp el *mm-s-len*))
          ((and (eq ty :uint) (natp el) (<= el (- (expt 2 64) 1))) (mm-i2osp el 8))
          (t :invalid))))

(defun mm-bbs12-serialize (fields)
  (if (endp fields)
      nil
    (let ((el-octs (mm-bbs12-serialize-element (car fields))))
      (if (eq el-octs :invalid)
          :invalid
        (let ((rest (mm-bbs12-serialize (cdr fields))))
          (if (eq rest :invalid) :invalid (append el-octs rest)))))))

;; ---------------------------------------------------------------------------------------------
;; calculate_domain (A.6.2.3; BBS-12 §4.2.3)

;; A.6.2.3 and BBS-12 §3.6.1, §4.2.3 (BBS-15 §3.6.1, §4.2.3): hash_to_scalar_dst =
;; api_id || "H2S_".
(defun mm-h2s-dst (api-id)
  (append api-id (mm-ascii "H2S_")))

;; A.6.2.3 calculate_domain(PK, Q_1, H_Points, header, api_id). The text does not check
;; serialize's INVALID; it can only occur when a generator is not a point of G1, which
;; CoreSign and CoreVerify exclude with valid_generators first. The model returns INVALID.
(defun mm-calculate-domain (pk q1 h-points header api-id)
  (let ((l (len h-points)))
    (if (or (> l (- (expt 2 64) 1))
            (> (len header) (- (expt 2 64) 1)))
        :abort
      (let ((ser (mm-serialize (append (list (cons :uint l) (cons :g1 q1)) ; concat((L, Q_1),
                                       (mm-g1-fields h-points)))))      ;        H_Points)
        (if (eq ser :invalid)
            :invalid
          (let* ((dom-octs (append ser api-id))
                 (dom-input (append pk dom-octs (mm-i2osp (len header) 8) header)))
            (mm-hash-to-scalar dom-input (mm-h2s-dst api-id))))))))

;; BBS-12 §4.2.3 calculate_domain: ABORT if length(header) > 2^64 - 1 or L > 2^64 - 1;
;; dom_array = (L, Q_1, H_1, ..., H_L); the same three procedure steps.
(defun mm-bbs12-calculate-domain (pk q1 h-points header api-id)
  (let ((l (len h-points)))
    (if (or (> (len header) (- (expt 2 64) 1))
            (> l (- (expt 2 64) 1)))
        :abort
      (let ((ser (mm-bbs12-serialize (cons (cons :uint l)
                                           (cons (cons :g1 q1) (mm-g1-fields h-points))))))
        (if (eq ser :invalid)
            :invalid
          (let* ((dom-octs (append ser api-id))
                 (dom-input (append pk dom-octs (mm-i2osp (len header) 8) header)))
            (mm-hash-to-scalar dom-input (mm-h2s-dst api-id))))))))

;; ---------------------------------------------------------------------------------------------
;; Points, generators, dot (A.2.2, A.6.1.4)

;; A.2.2 in_g1(P).
(defun mm-in-g1 (ps)
  (if (endp ps)
      t
    (and (mm-g1p (car ps))
         (mm-in-g1 (cdr ps)))))

;; A.2.2 nonidentity(P).
(defun mm-nonidentity (ps)
  (if (endp ps)
      t
    (and (not (equal (car ps) (mm-g1-identity)))
         (mm-nonidentity (cdr ps)))))

;; A.6.1.4 valid_generators(generators, L).
(defun mm-valid-generators (generators l)
  (and (<= l *mm-max-l*)
       (equal (len generators) (+ l 1))
       (mm-in-g1 generators)
       (mm-nonidentity generators)
       (mm-disjoint generators (list (mm-g1-p1)))
       (mm-distinct generators)))

;; A.2.2 dot(P, x) = P[0] * x[0] + ... + P[n-1] * x[n-1], summed left to right;
;; dot((), ()) = Identity_G1.
(defun mm-dot-acc (acc ps xs)
  (if (endp ps)
      acc
    (mm-dot-acc (mm-g1-add acc (mm-g1-mul (car ps) (car xs))) (cdr ps) (cdr xs))))

(defun mm-dot (ps xs)
  (if (endp ps)
      (mm-g1-identity)
    (mm-dot-acc (mm-g1-mul (car ps) (car xs)) (cdr ps) (cdr xs))))

;; BBS-12 §3.6.1 procedure step 3, "acc + H_1 * msg_1 + ... + H_L * msg_L" left to right.
(defun mm-bbs12-sum (acc hs ms)
  (if (endp hs)
      acc
    (mm-bbs12-sum (mm-g1-add acc (mm-g1-mul (car hs) (car ms))) (cdr hs) (cdr ms))))

;; ---------------------------------------------------------------------------------------------
;; Decoders (A.6.2.4.4, A.6.2.4.7; BBS-12 §4.2.4.3, §4.2.4.6)

;; A.6.2.4.7 decode_G1(octets, allow_identity).
(defun mm-decode-g1 (octets allow-identity)
  (if (not (equal (len octets) *mm-p-len*))
      :invalid
    (let ((x (mm-octets-to-point-e1 octets)))
      (cond ((eq x :invalid) :invalid)
            ((not (equal (mm-subgroup-check-g1 x) :valid)) :invalid)
            ((and (not allow-identity) (equal x (mm-g1-identity))) :invalid)
            ((not (equal (mm-point-to-octets-e1 x) octets)) :invalid)
            (t x)))))

;; A.6.2.4.7 octets_to_pubkey(PK).
(defun mm-octets-to-pubkey (pk)
  (if (not (equal (len pk) 96))
      :invalid
    (let ((w (mm-octets-to-point-e2 pk)))
      (cond ((eq w :invalid) :invalid)
            ((not (equal (mm-subgroup-check-g2 w) :valid)) :invalid)
            ((equal w (mm-g2-identity)) :invalid)
            ((not (equal (mm-point-to-octets-e2 w) pk)) :invalid)
            (t w)))))

;; BBS-12 §4.2.4.6 octets_to_pubkey(PK).
(defun mm-bbs12-octets-to-pubkey (pk)
  (let ((w (mm-octets-to-point-e2 pk)))
    (cond ((eq w :invalid) :invalid)
          ((equal (mm-subgroup-check-g2 w) :invalid) :invalid)
          ((equal w (mm-g2-identity)) :invalid)
          (t w))))

;; A.6.2.4.4 octets_to_signature(signature_octets): (list A e) or INVALID.
(defun mm-octets-to-signature (signature-octets)
  (if (not (equal (len signature-octets) (+ *mm-p-len* *mm-s-len*)))
      :invalid
    (let ((a (mm-decode-g1 (mm-slice signature-octets 0 (- *mm-p-len* 1)) nil)))
      (if (eq a :invalid)
          :invalid
        (let ((e (mm-os2ip (mm-slice signature-octets *mm-p-len*
                                     (+ *mm-p-len* *mm-s-len* -1)))))
          (if (not (mm-nonzero-scalar e))
              :invalid
            (list a e)))))))

;; BBS-12 §4.2.4.3 octets_to_signature(signature_octets).
(defun mm-bbs12-octets-to-signature (signature-octets)
  (if (not (equal (len signature-octets) (+ *mm-p-len* *mm-s-len*)))
      :invalid
    (let ((a (mm-octets-to-point-e1 (mm-slice signature-octets 0 (- *mm-p-len* 1)))))
      (cond ((eq a :invalid) :invalid)
            ((equal a (mm-g1-identity)) :invalid)
            ((equal (mm-subgroup-check-g1 a) :invalid) :invalid)
            (t (let ((e (mm-os2ip (mm-slice signature-octets *mm-p-len*
                                            (+ *mm-p-len* *mm-s-len* -1)))))
                 (if (or (equal e 0) (>= e *mm-r*))
                     :invalid
                   (list a e))))))))

;; ---------------------------------------------------------------------------------------------
;; signature_to_octets (A.6.2.4.3; BBS-12 §4.2.4.2)

;; A.6.2.4.3 signature_to_octets((A, e)).
(defun mm-signature-to-octets (a e)
  (if (or (not (mm-in-g1 (list a)))
          (equal a (mm-g1-identity))
          (not (mm-nonzero-scalar e)))
      :invalid
    (append (mm-point-to-octets-e1 a) (mm-i2osp e *mm-s-len*))))

;; BBS-12 §4.2.4.2 signature_to_octets((A, e)) = serialize((A, e)).
(defun mm-bbs12-signature-to-octets (a e)
  (mm-bbs12-serialize (list (cons :g1 a) (cons :scalar e))))

;; ---------------------------------------------------------------------------------------------
;; CoreSign and CoreVerify of the profile (A.5.6.2, A.5.6.3)

;; A.5.6.2 CoreSign(SK, PK, generators, header, messages, api_id).
;; "IF SK <= 0 OR SK >= r": SK is "a scalar", an integer; a non-integer SK fails the check.
(defun mm-core-sign (sk pk generators header messages api-id)
  (let ((w (mm-octets-to-pubkey pk))
        (l (len messages)))
    (cond ((not (and (integerp sk) (< 0 sk) (< sk *mm-r*))) :invalid)
          ((or (eq w :invalid) (not (equal w (mm-g2-mul (mm-g2-bp2) sk)))) :invalid)
          ((or (not (mm-valid-message-vector messages))
               (not (mm-valid-generators generators l)))
           :invalid)
          (t
           (let* ((q1 (nth 0 generators))
                  (msg-generators (mm-slice generators 1 l))
                  (domain (mm-calculate-domain pk q1 msg-generators header api-id)))
             (if (mm-failp domain)
                 domain
               (let ((ser (mm-serialize
                           (mm-scalar-fields (append (list sk) messages (list domain))))))
                 (if (eq ser :invalid)
                     :invalid
                   (let ((e (mm-hash-to-scalar ser (mm-h2s-dst api-id))))
                     (cond ((eq e :abort) :abort)
                           ((or (equal e 0) (equal (mod (+ sk e) *mm-r*) 0)) :invalid)
                           (t
                            (let ((b (mm-g1-add (mm-g1-add (mm-g1-p1) (mm-g1-mul q1 domain))
                                                (mm-dot msg-generators messages))))
                              (if (equal b (mm-g1-identity))
                                  :invalid
                                (mm-signature-to-octets
                                 (mm-g1-mul b (mm-inverse (+ sk e))) e))))))))))))))

;; A.5.6.3 CoreVerify(PK, signature, generators, header, messages, api_id).
(defun mm-core-verify (pk signature generators header messages api-id)
  (let ((signature-result (mm-octets-to-signature signature)))
    (if (eq signature-result :invalid)
        :invalid
      (let ((a (car signature-result))
            (e (cadr signature-result))
            (w (mm-octets-to-pubkey pk))
            (l (len messages)))
        (cond ((eq w :invalid) :invalid)
              ((or (not (mm-valid-message-vector messages))
                   (not (mm-valid-generators generators l)))
               :invalid)
              (t
               (let* ((q1 (nth 0 generators))
                      (msg-generators (mm-slice generators 1 l))
                      (domain (mm-calculate-domain pk q1 msg-generators header api-id)))
                 (if (mm-failp domain)
                     domain
                   (let ((b (mm-g1-add (mm-g1-add (mm-g1-p1) (mm-g1-mul q1 domain))
                                       (mm-dot msg-generators messages))))
                     (if (not (equal (mm-gt-mul (mm-pairing a w)
                                                (mm-pairing (mm-g1-sub (mm-g1-mul a e) b)
                                                            (mm-g2-bp2)))
                                     (mm-gt-identity)))
                         :invalid
                       :valid))))))))))

;; ---------------------------------------------------------------------------------------------
;; CoreSign and CoreVerify of BBS-12 (BBS-12 §3.6.1, §3.6.2)

;; BBS-12 §3.6.1 deserialization 4 and procedure step 1 (also §3.6.2 deserialization 9 and
;; procedure step 1): (Q_1, H_1, ..., H_L) = generators;
;; domain = calculate_domain(PK, Q_1, (H_1, ..., H_L), header, api_id).
(defun mm-bbs12-domain (pk generators header messages api-id)
  (mm-bbs12-calculate-domain pk (car generators) (take (len messages) (cdr generators))
                             header api-id))

;; BBS-12 §3.6.1 step 2: e = hash_to_scalar(serialize((SK, msg_1, ..., msg_L, domain)),
;; hash_to_scalar_dst).
(defun mm-bbs12-sign-e (sk messages domain api-id)
  (let ((ser (mm-bbs12-serialize (mm-scalar-fields (cons sk (append messages (list domain)))))))
    (if (eq ser :invalid)
        :invalid
      (mm-hash-to-scalar ser (mm-h2s-dst api-id)))))

;; BBS-12 §3.6.1 step 3 (and §3.6.2 step 2):
;; B = P1 + Q_1 * domain + H_1 * msg_1 + ... + H_L * msg_L.
(defun mm-bbs12-b (generators messages domain)
  (mm-bbs12-sum (mm-g1-add (mm-g1-p1) (mm-g1-mul (car generators) domain))
                (take (len messages) (cdr generators))
                messages))

;; BBS-12 §3.6.1 step 4: A = B * (1 / (SK + e)).
(defun mm-bbs12-a (b sk e)
  (mm-g1-mul b (mm-inverse (+ sk e))))

;; BBS-12 §3.6.1 CoreSign(SK, PK, generators, header, messages, api_id).
(defun mm-bbs12-core-sign (sk pk generators header messages api-id)
  (declare (ignorable pk))
  (if (not (equal (len generators) (+ (len messages) 1)))      ; deserialization 2
      :invalid
    (let ((domain (mm-bbs12-domain pk generators header messages api-id)))
      (if (mm-failp domain)
          domain
        (let ((e (mm-bbs12-sign-e sk messages domain api-id)))
          (if (mm-failp e)
              e
            (mm-bbs12-signature-to-octets                     ; step 5
             (mm-bbs12-a (mm-bbs12-b generators messages domain) sk e)
             e)))))))

;; BBS-12 §3.6.2 CoreVerify(PK, signature, generators, header, messages, api_id).
(defun mm-bbs12-core-verify (pk signature generators header messages api-id)
  (let ((signature-result (mm-bbs12-octets-to-signature signature)))
    (if (eq signature-result :invalid)
        :invalid
      (let ((a (car signature-result))
            (e (cadr signature-result))
            (w (mm-bbs12-octets-to-pubkey pk)))
        (cond ((eq w :invalid) :invalid)
              ((not (equal (len generators) (+ (len messages) 1))) :invalid)
              (t
               (let ((domain (mm-bbs12-domain pk generators header messages api-id)))
                 (if (mm-failp domain)
                     domain
                   (let ((b (mm-bbs12-b generators messages domain)))
                     (if (not (equal (mm-gt-mul (mm-pairing a w)
                                                (mm-pairing (mm-g1-sub (mm-g1-mul a e) b)
                                                            (mm-g2-bp2)))
                                     (mm-gt-identity)))
                         :invalid
                       :valid))))))))))

;; ---------------------------------------------------------------------------------------------
;; Lemmas: the two texts' utilities agree

(defthm mm-bbs12-serialize-is-serialize
  (equal (mm-bbs12-serialize fields)
         (mm-serialize fields)))

(defthm mm-bbs12-calculate-domain-is-calculate-domain
  (equal (mm-bbs12-calculate-domain pk q1 h-points header api-id)
         (mm-calculate-domain pk q1 h-points header api-id)))

(defthm mm-dot-acc-is-bbs12-sum
  (equal (mm-dot-acc acc ps xs)
         (mm-bbs12-sum acc ps xs)))

(defthm mm-g1p-of-bbs12-sum
  (implies (mm-g1p acc)
           (mm-g1p (mm-bbs12-sum acc hs ms))))

(local
 (defthm mm-add-bbs12-sum
   (implies (and (mm-g1p a) (mm-g1p b))
            (equal (mm-g1-add a (mm-bbs12-sum b ps xs))
                   (mm-bbs12-sum (mm-g1-add a b) ps xs)))))

;; P1 + Q_1 * domain + dot(H, m) (A.5.6.2) is P1 + Q_1 * domain + H_1 * m_1 + ... (BBS-12).
(defthm mm-add-dot-is-bbs12-sum
  (implies (mm-g1p a)
           (equal (mm-g1-add a (mm-dot ps xs))
                  (mm-bbs12-sum a ps xs))))

(defthm mm-slice-1
  (implies (natp l)
           (equal (mm-slice x 1 l)
                  (take l (cdr x)))))

(defthm mm-true-listp-of-i2osp
  (true-listp (mm-i2osp x n))
  :hints (("Goal" :use mm-octetsp-of-i2osp
           :in-theory (disable mm-octetsp-of-i2osp))))

(defthm mm-true-listp-of-point-to-octets-e1
  (true-listp (mm-point-to-octets-e1 p))
  :hints (("Goal" :use mm-octetsp-of-point-to-octets-e1
           :in-theory (disable mm-octetsp-of-point-to-octets-e1))))

(defthm mm-consp-of-i2osp
  (implies (posp n)
           (consp (mm-i2osp x n)))
  :hints (("Goal" :use mm-len-of-i2osp
           :in-theory (disable mm-len-of-i2osp))))

(defthm mm-consp-of-point-to-octets-e1
  (consp (mm-point-to-octets-e1 p))
  :hints (("Goal" :use mm-len-of-point-to-octets-e1
           :in-theory (disable mm-len-of-point-to-octets-e1))))

(defthm mm-not-invalid-of-append-consp
  (implies (consp a)
           (not (equal (append a b) :invalid))))

(defthm mm-serialize-of-valid-scalar-fields
  (implies (mm-valid-scalars xs)
           (not (equal (mm-serialize (mm-scalar-fields xs)) :invalid))))

(defthm mm-valid-scalars-of-append
  (equal (mm-valid-scalars (append x y))
         (and (mm-valid-scalars x) (mm-valid-scalars y))))

(defthm mm-serialize-of-g1-fields
  (implies (mm-in-g1 ps)
           (not (equal (mm-serialize (mm-g1-fields ps)) :invalid))))

(defthm mm-in-g1-of-take
  (implies (and (mm-in-g1 ps)
                (<= (nfix n) (len ps)))
           (mm-in-g1 (take n ps))))

;; Under valid generators, calculate_domain returns a scalar or ABORT, never INVALID.
(defthm mm-calculate-domain-valid
  (implies (and (mm-g1p q1)
                (mm-in-g1 h-points))
           (not (equal (mm-calculate-domain pk q1 h-points header api-id) :invalid))))

(defthm mm-calculate-domain-range
  (implies (not (mm-failp (mm-calculate-domain pk q1 h-points header api-id)))
           (mm-canonical-scalar (mm-calculate-domain pk q1 h-points header api-id)))
  :hints (("Goal" :in-theory (enable mm-hash-to-scalar-range))))

;; calculate_domain hashes with api_id || "H2S_", so it fails when that tag is too long.
(defthm mm-calculate-domain-long-dst
  (implies (> (len (mm-h2s-dst api-id)) 255)
           (mm-failp (mm-calculate-domain pk q1 h-points header api-id)))
  :hints (("Goal" :in-theory (disable mm-h2s-dst))))

(in-theory (disable mm-calculate-domain mm-bbs12-calculate-domain))

;; ---------------------------------------------------------------------------------------------
;; The pieces of CoreSign: each expression of A.5.6.2 is the corresponding BBS-12 value.

(defthm mm-valid-generators-len
  (implies (mm-valid-generators generators l)
           (equal (len generators) (+ 1 l)))
  :rule-classes (:rewrite :forward-chaining))

(defthm mm-valid-generators-consp
  (implies (and (mm-valid-generators generators l)
                (natp l))
           (consp generators))
  :rule-classes (:rewrite :forward-chaining))

(defthm mm-valid-generators-car
  (implies (and (mm-valid-generators generators l)
                (natp l))
           (mm-g1p (car generators))))

(defthm mm-valid-generators-msg-generators
  (implies (and (mm-valid-generators generators l)
                (natp l))
           (mm-in-g1 (take l (cdr generators)))))

(defthm mm-valid-message-vector-scalars
  (implies (mm-valid-message-vector messages)
           (mm-valid-scalars messages)))

;; domain: calculate_domain(PK, Q_1, generators[1..L], header, api_id) is BBS-12's domain.
(defthm mm-core-sign-domain
  (equal (mm-calculate-domain pk (car generators) (take (len messages) (cdr generators))
                              header api-id)
         (mm-bbs12-domain pk generators header messages api-id)))

(defthm mm-bbs12-domain-valid
  (implies (mm-valid-generators generators (len messages))
           (not (equal (mm-bbs12-domain pk generators header messages api-id) :invalid)))
  :hints (("Goal" :in-theory (disable mm-core-sign-domain mm-valid-generators))))

(defthm mm-bbs12-domain-range
  (implies (not (mm-failp (mm-bbs12-domain pk generators header messages api-id)))
           (mm-canonical-scalar (mm-bbs12-domain pk generators header messages api-id)))
  :hints (("Goal" :in-theory (disable mm-core-sign-domain))))

(defthm mm-bbs12-domain-long-dst
  (implies (> (len (mm-h2s-dst api-id)) 255)
           (mm-failp (mm-bbs12-domain pk generators header messages api-id)))
  :hints (("Goal" :in-theory (disable mm-core-sign-domain mm-h2s-dst mm-failp))))

(in-theory (disable mm-bbs12-domain))

;; e: hash_to_scalar(serialize(concat((SK), messages, (domain))), api_id || "H2S_") is
;; BBS-12's e, and serialize does not fail on canonical scalars.
(defthm mm-core-sign-serialize-valid
  (implies (and (mm-canonical-scalar sk)
                (mm-valid-scalars messages)
                (mm-canonical-scalar domain))
           (not (equal (mm-serialize (mm-scalar-fields (cons sk (append messages (list domain)))))
                       :invalid)))
  :hints (("Goal" :use (:instance mm-serialize-of-valid-scalar-fields
                                  (xs (cons sk (append messages (list domain)))))
           :in-theory (disable mm-serialize-of-valid-scalar-fields mm-serialize
                               mm-scalar-fields))))

(defthm mm-core-sign-e
  (implies (and (mm-canonical-scalar sk)
                (mm-valid-scalars messages)
                (mm-canonical-scalar domain))
           (equal (mm-hash-to-scalar (mm-serialize (mm-scalar-fields
                                                    (cons sk (append messages (list domain)))))
                                     (mm-h2s-dst api-id))
                  (mm-bbs12-sign-e sk messages domain api-id)))
  :hints (("Goal" :in-theory (disable mm-serialize mm-scalar-fields))))

(defthm mm-bbs12-sign-e-range
  (implies (not (mm-failp (mm-bbs12-sign-e sk messages domain api-id)))
           (mm-canonical-scalar (mm-bbs12-sign-e sk messages domain api-id)))
  :hints (("Goal" :in-theory (e/d (mm-hash-to-scalar-range)
                                  (mm-core-sign-e mm-serialize mm-scalar-fields
                                                  mm-bbs12-serialize)))))

(defthm mm-bbs12-sign-e-not-abort
  (implies (<= (len (mm-h2s-dst api-id)) 255)
           (not (equal (mm-bbs12-sign-e sk messages domain api-id) :abort)))
  :hints (("Goal" :in-theory (disable mm-core-sign-e mm-h2s-dst mm-serialize
                                      mm-scalar-fields mm-bbs12-serialize))))

(defthm mm-bbs12-sign-e-not-invalid
  (implies (and (mm-canonical-scalar sk)
                (mm-valid-scalars messages)
                (mm-canonical-scalar domain))
           (not (equal (mm-bbs12-sign-e sk messages domain api-id) :invalid)))
  :hints (("Goal" :in-theory (disable mm-core-sign-e mm-h2s-dst mm-serialize
                                      mm-scalar-fields mm-bbs12-serialize))))

(in-theory (disable mm-bbs12-sign-e))

;; B: P1 + Q_1 * domain + dot(msg_generators, messages) is BBS-12's B.
(defthm mm-core-sign-b
  (equal (mm-g1-add (mm-g1-add (mm-g1-p1) (mm-g1-mul (car generators) domain))
                    (mm-dot (take (len messages) (cdr generators)) messages))
         (mm-bbs12-b generators messages domain)))

(defthm mm-g1p-of-bbs12-b
  (mm-g1p (mm-bbs12-b generators messages domain))
  :hints (("Goal" :in-theory (disable mm-core-sign-b))))

(in-theory (disable mm-bbs12-b))

;; A: B * inverse(SK + e) is BBS-12's A, a point of G1, and not the identity when B is not
;; and SK + e != 0 mod r (G1 has prime order r).
(defthm mm-core-sign-a
  (equal (mm-g1-mul b (mm-inverse (+ sk e)))
         (mm-bbs12-a b sk e)))

(in-theory (disable mm-bbs12-a))

(defthm mm-g1p-of-bbs12-a
  (mm-g1p (mm-bbs12-a b sk e))
  :hints (("Goal" :in-theory (e/d (mm-bbs12-a) (mm-core-sign-a)))))

(defthm mm-bbs12-a-nonidentity
  (implies (and (mm-g1p b)
                (not (equal b (mm-g1-identity)))
                (integerp sk)
                (integerp e)
                (not (equal (mod (+ sk e) *mm-r*) 0)))
           (not (equal (mm-bbs12-a b sk e) (mm-g1-identity))))
  :hints (("Goal" :use ((:instance mm-inverse-nonzero (s (+ sk e)))
                        (:instance mm-g1-mul-nonidentity
                                   (p b) (s (mm-inverse (+ sk e)))))
           :in-theory (e/d (mm-bbs12-a)
                           (mm-core-sign-a mm-inverse-nonzero mm-g1-mul-nonidentity)))))

;; signature_to_octets: for A in G1, A != Identity_G1, e nonzero, the profile's encoding is
;; BBS-12's, point_to_octets_E1(A) || I2OSP(e, 32).
(defthm mm-core-sign-signature-to-octets
  (implies (and (mm-g1p a)
                (not (equal a (mm-g1-identity)))
                (mm-nonzero-scalar e))
           (equal (mm-signature-to-octets a e)
                  (mm-bbs12-signature-to-octets a e))))

(defthm mm-bbs12-signature-to-octets-value
  (implies (and (mm-g1p a)
                (mm-canonical-scalar e))
           (equal (mm-bbs12-signature-to-octets a e)
                  (append (mm-point-to-octets-e1 a) (mm-i2osp e 32)))))

(in-theory (disable mm-bbs12-signature-to-octets mm-signature-to-octets
                    mm-serialize mm-bbs12-serialize mm-scalar-fields mm-h2s-dst
                    mm-dot mm-bbs12-sum mm-slice mm-valid-generators
                    mm-valid-message-vector))

;; ---------------------------------------------------------------------------------------------
;; MM-1 for CoreSign

;; MM-1 (extra rejections). The profile's CoreSign equals BBS-12's CoreSign on the same
;; inputs, except where it rejects: SK not in (0, r); PK not decoding to SK * BP2; messages
;; not a valid_message_vector (a scalar outside [0, r-1], or L > 2^64 - 2); generators not
;; valid_generators (beyond BBS-12's length check: a point outside G1, the identity, P1, or a
;; repeated generator); e = 0; SK + e = 0 mod r; B = Identity_G1. ABORT (a long header or
;; api_id) is BBS-12's. e and B are BBS-12's values (mm-bbs12-sign-e, mm-bbs12-b).
;; signature_to_octets' checks (A in G1, A != Identity_G1, e nonzero) never reject here.
(defthm mm-1-core-sign-extra-rejections
  (equal (mm-core-sign sk pk generators header messages api-id)
         (let* ((bbs (mm-bbs12-core-sign sk pk generators header messages api-id))
                (domain (mm-bbs12-domain pk generators header messages api-id))
                (e (mm-bbs12-sign-e sk messages domain api-id))
                (b (mm-bbs12-b generators messages domain))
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
  :hints (("Goal" :in-theory (disable mm-octets-to-pubkey))))

;; MM-1 (refinement). Whenever CoreSign returns a signature, BBS-12's CoreSign returns the
;; same octet string on the same inputs.
(defthm mm-1-core-sign-refines-bbs12
  (implies (not (mm-failp (mm-core-sign sk pk generators header messages api-id)))
           (equal (mm-core-sign sk pk generators header messages api-id)
                  (mm-bbs12-core-sign sk pk generators header messages api-id)))
  :hints (("Goal" :use mm-1-core-sign-extra-rejections
           :in-theory (disable mm-1-core-sign-extra-rejections mm-core-sign
                               mm-bbs12-core-sign mm-octets-to-pubkey))))

;; MM-1 (the values). Whenever CoreSign returns a signature, it is
;; point_to_octets_E1(A) || I2OSP(e, 32) with BBS-12's formulas:
;;   domain = calculate_domain(PK, Q_1, (H_1, ..., H_L), header, api_id),
;;   e = hash_to_scalar(serialize((SK, msg_1, ..., msg_L, domain)), api_id || "H2S_"),
;;   B = P1 + Q_1 * domain + H_1 * msg_1 + ... + H_L * msg_L,  A = B * (1 / (SK + e)).
;; What a successful BBS-12 CoreSign has computed.
(defthm mm-bbs12-core-sign-success
  (implies (not (mm-failp (mm-bbs12-core-sign sk pk generators header messages api-id)))
           (and (not (mm-failp (mm-bbs12-domain pk generators header messages api-id)))
                (not (mm-failp (mm-bbs12-sign-e sk messages
                                                (mm-bbs12-domain pk generators header messages
                                                                 api-id)
                                                api-id)))))
  :rule-classes nil)

;; What a successful CoreSign has established.
(defthm mm-core-sign-success
  (implies (not (mm-failp (mm-core-sign sk pk generators header messages api-id)))
           (let* ((domain (mm-bbs12-domain pk generators header messages api-id))
                  (e (mm-bbs12-sign-e sk messages domain api-id)))
             (and (mm-canonical-scalar sk)
                  (mm-valid-message-vector messages)
                  (mm-valid-generators generators (len messages))
                  (mm-canonical-scalar domain)
                  (mm-canonical-scalar e)
                  (not (equal (mod (+ sk e) *mm-r*) 0))
                  (not (equal (mm-bbs12-b generators messages domain) (mm-g1-identity))))))
  :rule-classes nil
  :hints (("Goal" :use (mm-1-core-sign-extra-rejections mm-bbs12-core-sign-success)
           :in-theory (disable mm-1-core-sign-extra-rejections mm-1-core-sign-refines-bbs12
                               mm-core-sign mm-bbs12-core-sign mm-octets-to-pubkey))))

(defthm mm-1-core-sign-is-bbs12-a-e
  (implies (not (mm-failp (mm-core-sign sk pk generators header messages api-id)))
           (equal (mm-core-sign sk pk generators header messages api-id)
                  (let* ((l (len messages))
                         (q1 (car generators))
                         (h-points (take l (cdr generators)))
                         (domain (mm-bbs12-calculate-domain pk q1 h-points header api-id))
                         (e (mm-hash-to-scalar
                             (mm-bbs12-serialize
                              (mm-scalar-fields (cons sk (append messages (list domain)))))
                             (mm-h2s-dst api-id)))
                         (b (mm-bbs12-sum (mm-g1-add (mm-g1-p1) (mm-g1-mul q1 domain))
                                          h-points messages))
                         (a (mm-g1-mul b (mm-inverse (+ sk e)))))
                    (append (mm-point-to-octets-e1 a) (mm-i2osp e 32)))))
  :hints (("Goal" :use (mm-1-core-sign-refines-bbs12 mm-core-sign-success)
           :in-theory (e/d (mm-bbs12-b)
                           (mm-1-core-sign-refines-bbs12 mm-core-sign
                                                         mm-octets-to-pubkey)))))

;; ---------------------------------------------------------------------------------------------
;; MM-1 for CoreVerify

;; The profile's decoders accept a subset of what BBS-12's accept, with the same values.
;; Extra rejections of octets_to_signature: a non-canonical encoding of A.
(defthm mm-1-octets-to-signature-extra-rejections
  (equal (mm-octets-to-signature sig)
         (let ((bbs (mm-bbs12-octets-to-signature sig)))
           (if (and (not (eq bbs :invalid))
                    (equal (mm-point-to-octets-e1 (car bbs)) (mm-slice sig 0 47)))
               bbs
             :invalid)))
  :hints (("Goal" :use (:instance mm-subgroup-check-g1-values
                                  (p (mm-octets-to-point-e1 (mm-slice sig 0 47)))))))

;; Extra rejections of octets_to_pubkey: a length other than 96, a non-canonical encoding.
(defthm mm-1-octets-to-pubkey-extra-rejections
  (equal (mm-octets-to-pubkey pk)
         (let ((bbs (mm-bbs12-octets-to-pubkey pk)))
           (if (and (not (eq bbs :invalid))
                    (equal (len pk) 96)
                    (equal (mm-point-to-octets-e2 bbs) pk))
               bbs
             :invalid)))
  :hints (("Goal" :use (:instance mm-subgroup-check-g2-values
                                  (p (mm-octets-to-point-e2 pk))))))

;; MM-1 (extra rejections). The profile's CoreVerify is BBS-12's CoreVerify, except that it
;; rejects when its stricter decoders reject (see above), when messages is not a
;; valid_message_vector, or when generators is not valid_generators.
(defthm mm-1-core-verify-extra-rejections
  (equal (mm-core-verify pk signature generators header messages api-id)
         (if (and (not (eq (mm-octets-to-signature signature) :invalid))
                  (not (eq (mm-octets-to-pubkey pk) :invalid))
                  (mm-valid-message-vector messages)
                  (mm-valid-generators generators (len messages)))
             (mm-bbs12-core-verify pk signature generators header messages api-id)
           :invalid))
  :hints (("Goal" :in-theory (disable mm-1-octets-to-signature-extra-rejections
                                      mm-1-octets-to-pubkey-extra-rejections
                                      mm-octets-to-signature mm-octets-to-pubkey
                                      mm-bbs12-octets-to-signature mm-bbs12-octets-to-pubkey)
           :use ((:instance mm-1-octets-to-signature-extra-rejections (sig signature))
                 mm-1-octets-to-pubkey-extra-rejections))))

;; MM-1 (refinement). If the profile's CoreVerify returns VALID, so does BBS-12's.
(defthm mm-1-core-verify-refines-bbs12
  (implies (equal (mm-core-verify pk signature generators header messages api-id) :valid)
           (equal (mm-bbs12-core-verify pk signature generators header messages api-id)
                  :valid))
  :hints (("Goal" :use mm-1-core-verify-extra-rejections
           :in-theory (disable mm-1-core-verify-extra-rejections mm-core-verify
                               mm-bbs12-core-verify))))
