; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; RP-7: challenge binding of the range proof (Annex A clause A.7.3.5; A.7.1.9 rules a) and
; b)).
;
; In words: "The challenge input of the range proof is an injective encoding of the plugin
; index, the attribute name, the parameters, the digest of env, the nonce, the bounds, D, the
; digit commitments and the first messages; a proof accepted for two different bindings yields
; a collision of SHA-256 or of hash_to_scalar."
;
; Statement:
;  (a) for one instance and two argument sets that meet range_challenge's input conditions
;      (rp-binding-ok), the two challenge inputs are equal exactly when (plugin_index, name,
;      params, SHA256(env), nonce, lo, hi, D, (D_i), (A_i), (B_i)) are equal
;                                                              rp-7-transcript-injective;
;      env enters only through SHA256(env), and request_ctx only through env (EnvContext
;      has no request_ctx field, A.7.1.9)                                 (the fields);
;      when the instance computes C' = D - Y0 lo and n = hi - lo from the binding (as
;      DateRangeVerify does), C' and n are functions of (D, lo, hi)       (by definition);
;  (b) if range_proof_verify returns VALID for one C', n and proof with two bindings that meet
;      the input conditions and differ in plugin_index, env, nonce, name, params, lo, hi or D,
;      then env != env' with SHA256(env) = SHA256(env'), or the two challenge inputs are
;      distinct octet strings with equal hash_to_scalar under DST_CHALLENGE_H2S (the collision
;      form: these hypotheses are meant to be unsatisfiable, as NP-4's)
;                                                              rp-7-acceptance-binding;
;  (c) the date instance's PLUGIN_ID is the plugin_id of Table A.7.1.9-3, and its two DSTs have
;      1 to 255 octets, differ from each other and from every identifier of Table A.7.1.3-1;
;      the instance meets rp-binding-ok's instance conditions              rp-7-date-dsts.
; Statement helper: rp-transcript-fields. Hypotheses: the input conditions. Assumptions: none
; in the theorem; collision resistance (assumption c) of A.9.3) gives the meaning of (b).

(in-package "ETSI-CD")

(include-book "acceptance")
(include-book "../date/plugin")
(local (include-book "kestrel/bv-lists/unsigned-byte-listp" :dir :system))
(local (include-book "kestrel/bv/bvchop" :dir :system))
(local (include-book "std/lists/append" :dir :system))

;; ---------------------------------------------------------------------------------------------
;; Statement helper

;; The fields of the challenge input that the binding and the proof determine (A.7.3.5):
;; (plugin_index, name, params, SHA256(env), nonce, lo, hi, D, (D_i), (A_i), (B_i)).
(defun rp-transcript-fields (binding ds as bs)
  (let ((ec (rp-binding-env-context binding)))
    (list (a7-ec-plugin-index ec)
          (rp-binding-name binding)
          (rp-binding-params binding)
          (a7-sha256 (a7-ec-env ec))
          (a7-ec-nonce ec)
          (rp-binding-lo binding)
          (rp-binding-hi binding)
          (rp-binding-d binding)
          ds as bs)))

;; ---------------------------------------------------------------------------------------------
;; Octet-string facts

(local
 (defthm rp-true-listp-when-octetsp
   (implies (mm-octetsp x) (true-listp x))
   :rule-classes :forward-chaining
   :hints (("Goal" :in-theory (enable mm-octetsp)))))

(local
 (defun rp-ind-2 (a b)
   (if (or (endp a) (endp b))
       (list a b)
     (rp-ind-2 (cdr a) (cdr b)))))

(local
 (defthm rp-os2ip-of-i2osp
   (implies (and (natp n) (natp x) (< x (expt 2 (* 8 n))))
            (equal (mm-os2ip (mm-i2osp x n)) x))
   :hints (("Goal" :in-theory (enable unsigned-byte-p mm-os2ip mm-i2osp)))))

(local
 (defthm rp-append-cancel
   (implies (and (true-listp a) (true-listp b) (equal (len a) (len b)))
            (equal (equal (append a x) (append b y))
                   (and (equal a b) (equal x y))))
   :hints (("Goal" :induct (rp-ind-2 a b)))))

(local
 (defthm rp-i2osp-injective
   (implies (and (natp n) (natp x) (natp y)
                 (< x (expt 2 (* 8 n))) (< y (expt 2 (* 8 n))))
            (equal (equal (mm-i2osp x n) (mm-i2osp y n))
                   (equal x y)))
   :hints (("Goal" :use ((:instance rp-os2ip-of-i2osp (x x))
                         (:instance rp-os2ip-of-i2osp (x y)))
            :in-theory (disable rp-os2ip-of-i2osp)))))

(local (in-theory (disable mm-octetsp)))

;; ---------------------------------------------------------------------------------------------
;; Tr with fixed labels is injective in its values (A.7.1.2)

;; A list of Tr fields (label value): labels and values octet strings within the limits.
(local
 (defun rp-tr-fields-ok (fields)
   (if (atom fields)
       (null fields)
     (and (mm-octetsp (car (car fields)))
          (<= (len (car (car fields))) 255)
          (mm-octetsp (cadr (car fields)))
          (< (len (cadr (car fields))) (expt 2 32))
          (rp-tr-fields-ok (cdr fields))))))

(local
 (defun rp-labels (fields)
   (if (endp fields)
       nil
     (cons (car (car fields)) (rp-labels (cdr fields))))))

(local
 (defthm rp-not-keyword-when-octetsp
   (implies (mm-octetsp x)
            (and (not (equal x :abort)) (not (equal x :invalid))))
   :hints (("Goal" :in-theory (enable mm-octetsp)))))

(local
 (defthm rp-octetsp-of-append
   (implies (and (mm-octetsp a) (mm-octetsp b))
            (mm-octetsp (append a b)))
   :hints (("Goal" :in-theory (enable mm-octetsp)))))

(local
 (defthm rp-tr-loop-octetsp
   (implies (rp-tr-fields-ok fields)
            (mm-octetsp (a7-tr-loop fields)))
   :hints (("Goal" :in-theory (enable a7-u8 a7-u32 a7-uint)))))

(local
 (defthm rp-tr-loop-true-listp
   (implies (rp-tr-fields-ok fields)
            (true-listp (a7-tr-loop fields)))
   :hints (("Goal" :use rp-tr-loop-octetsp
            :in-theory (e/d (mm-octetsp) (rp-tr-loop-octetsp))))))

(local
 (defthm rp-true-list-fix-of-tr-loop
   (implies (rp-tr-fields-ok fields)
            (equal (true-list-fix (a7-tr-loop fields)) (a7-tr-loop fields)))
   :hints (("Goal" :use rp-tr-loop-true-listp
            :in-theory (disable rp-tr-loop-true-listp a7-tr-loop)))))

(local
 (defthm rp-fail-in-of-field-values
   (implies (rp-tr-fields-ok fields)
            (equal (a7-fail-in (a7-field-values fields)) nil))))

(local
 (defthm rp-a7-tr-form
   (implies (and (rp-tr-fields-ok fields)
                 (mm-octetsp dst) (<= 1 (len dst)) (<= (len dst) 255))
            (equal (a7-tr dst fields)
                   (append (mm-i2osp (len dst) 1) dst (a7-tr-loop fields))))
   :hints (("Goal" :use (rp-tr-loop-true-listp rp-tr-loop-octetsp)
            :in-theory (e/d (a7-u8 a7-uint)
                            (rp-tr-loop-true-listp rp-tr-loop-octetsp a7-tr-loop))))))

(local
 (defthm rp-tr-loop-values-injective
   (implies (and (rp-tr-fields-ok f1) (rp-tr-fields-ok f2)
                 (equal (rp-labels f1) (rp-labels f2))
                 (equal (a7-tr-loop f1) (a7-tr-loop f2)))
            (equal (a7-field-values f1) (a7-field-values f2)))
   :hints (("Goal" :induct (rp-ind-2 f1 f2)
            :in-theory (enable a7-u8 a7-u32 a7-uint)))))

;; point_to_octets_E1 and serialize are injective on points of G1.
(local
 (defthm rp-point-to-octets-injective
   (implies (and (mm-g1p x) (mm-g1p y))
            (equal (equal (mm-point-to-octets-e1 x) (mm-point-to-octets-e1 y))
                   (equal x y)))
   :hints (("Goal" :use ((:instance curve-g1-decode-encode (p x))
                         (:instance curve-g1-decode-encode (p y)))))))

(local
 (defthm rp-serialize-g1-fields-ok
   (implies (mm-in-g1 ps)
            (and (not (equal (mm-serialize (mm-g1-fields ps)) :invalid))
                 (true-listp (mm-serialize (mm-g1-fields ps)))))
   :hints (("Goal" :in-theory (enable mm-serialize mm-serialize-element mm-g1-fields)))))

(local
 (defthm rp-serialize-g1-fields-cons
   (implies (and (consp ps) (mm-g1p (car ps)) (mm-in-g1 (cdr ps)))
            (equal (mm-serialize (mm-g1-fields ps))
                   (append (mm-point-to-octets-e1 (car ps))
                           (mm-serialize (mm-g1-fields (cdr ps))))))
   :hints (("Goal" :in-theory (enable mm-serialize mm-serialize-element mm-g1-fields)))))

(local
 (defthm rp-serialize-g1-fields-endp
   (implies (not (consp ps))
            (equal (mm-serialize (mm-g1-fields ps)) nil))
   :hints (("Goal" :in-theory (enable mm-serialize mm-g1-fields)))))

(local
 (defthm rp-len-of-point-to-octets
   (equal (len (mm-point-to-octets-e1 p)) 48)
   :hints (("Goal" :in-theory (enable curve-g1-encode-len)))))

(local
 (defthm rp-true-listp-of-point-to-octets
   (true-listp (mm-point-to-octets-e1 p))
   :hints (("Goal" :use (:instance curve-g1-encode-octets)
            :in-theory (enable acl2::unsigned-byte-listp)))))

(local
 (defthm rp-serialize-g1-injective
   (implies (and (true-listp a) (mm-in-g1 a) (true-listp b) (mm-in-g1 b)
                 (equal (mm-serialize (mm-g1-fields a)) (mm-serialize (mm-g1-fields b))))
            (equal a b))
   :rule-classes nil
   :hints (("Goal" :induct (rp-ind-2 a b)
            :in-theory (disable mm-serialize mm-g1-fields)))))

;; ---------------------------------------------------------------------------------------------
;; (a) the challenge input is injective in the transcript fields

;; The Tr fields of the challenge input, from the instance and the transcript fields.
(local
 (defun rp-tr-fields-of (inst fl)
   (list (list (mm-ascii "plugin") (rp-inst-plugin-id inst))
         (list (mm-ascii "plugin_index") (a7-u16 (nth 0 fl)))
         (list (mm-ascii "attribute") (nth 1 fl))
         (list (mm-ascii "params") (nth 2 fl))
         (list (mm-ascii "env") (nth 3 fl))
         (list (mm-ascii "nonce") (nth 4 fl))
         (list (mm-ascii "lo") (a7-u32 (nth 5 fl)))
         (list (mm-ascii "hi") (a7-u32 (nth 6 fl)))
         (list (mm-ascii "D") (mm-point-to-octets-e1 (nth 7 fl)))
         (list (mm-ascii "Di") (mm-serialize (mm-g1-fields (nth 8 fl))))
         (list (mm-ascii "A") (mm-serialize (mm-g1-fields (nth 9 fl))))
         (list (mm-ascii "B") (mm-serialize (mm-g1-fields (nth 10 fl)))))))

;; The challenge input as a function of the instance and the fields.
(local
 (defun rp-tr-of-fields (inst fl)
   (a7-tr (rp-inst-dst-challenge inst) (rp-tr-fields-of inst fl))))

(local
 (defthm rp-challenge-input-is-tr-of-fields
   (equal (rp-challenge-input inst binding ds as bs)
          (rp-tr-of-fields inst (rp-transcript-fields binding ds as bs)))
   :hints (("Goal" :in-theory (e/d (a7-env-digest) (a7-tr a7-sha256))))))

(local (in-theory (disable rp-tr-of-fields)))

;; The values of the fields of rp-tr-of-fields.
(local
 (defun rp-tr-values (inst fl)
   (list (rp-inst-plugin-id inst)
         (a7-u16 (nth 0 fl)) (nth 1 fl) (nth 2 fl) (nth 3 fl) (nth 4 fl)
         (a7-u32 (nth 5 fl)) (a7-u32 (nth 6 fl))
         (mm-point-to-octets-e1 (nth 7 fl))
         (mm-serialize (mm-g1-fields (nth 8 fl)))
         (mm-serialize (mm-g1-fields (nth 9 fl)))
         (mm-serialize (mm-g1-fields (nth 10 fl))))))

(local
 (defthm rp-field-values-of-tr-fields-of
   (equal (a7-field-values (rp-tr-fields-of inst fl))
          (rp-tr-values inst fl))))

(local
 (defthm rp-labels-of-tr-fields-of
   (equal (rp-labels (rp-tr-fields-of inst fl))
          (list (mm-ascii "plugin") (mm-ascii "plugin_index") (mm-ascii "attribute")
                (mm-ascii "params") (mm-ascii "env") (mm-ascii "nonce") (mm-ascii "lo")
                (mm-ascii "hi") (mm-ascii "D") (mm-ascii "Di") (mm-ascii "A")
                (mm-ascii "B")))))

;; Equal transcripts with one DST and equal labels have equal field values.
(local
 (defthm rp-tr-values-injective-generic
   (implies (and (rp-tr-fields-ok f1) (rp-tr-fields-ok f2)
                 (equal (rp-labels f1) (rp-labels f2))
                 (mm-octetsp dst) (<= 1 (len dst)) (<= (len dst) 255)
                 (equal (a7-tr dst f1) (a7-tr dst f2)))
            (equal (a7-field-values f1) (a7-field-values f2)))
   :rule-classes nil
   :hints (("Goal" :use (rp-tr-loop-values-injective
                         (:instance rp-append-cancel
                                    (a (mm-i2osp (len dst) 1)) (b (mm-i2osp (len dst) 1))
                                    (x (append dst (a7-tr-loop f1)))
                                    (y (append dst (a7-tr-loop f2))))
                         (:instance rp-append-cancel (a dst) (b dst)
                                    (x (a7-tr-loop f1)) (y (a7-tr-loop f2))))
            :in-theory (disable rp-tr-loop-values-injective rp-append-cancel a7-tr
                                a7-tr-loop rp-tr-fields-ok)))))

;; Under the input conditions, the fields of the challenge input are within Tr's limits.
(local
 (defthm rp-octetsp-of-sha256
   (and (mm-octetsp (sha2::sha-256-bytes x))
        (equal (len (sha2::sha-256-bytes x)) 32))
   :hints (("Goal" :in-theory (enable mm-octetsp sha2::sha-256-bytes sha2::sha-256)
            :use ((:instance sha2::all-unsigned-byte-p-of-sha-256-bytes (sha2::bytes x)))))))

(local
 (defthm rp-serialize-g1-octets
   (implies (mm-in-g1 ps)
            (and (mm-octetsp (mm-serialize (mm-g1-fields ps)))
                 (equal (len (mm-serialize (mm-g1-fields ps))) (* 48 (len ps)))))
   :hints (("Goal" :induct (mm-g1-fields ps)
            :in-theory (enable mm-serialize mm-serialize-element mm-g1-fields mm-octetsp
                               curve-g1-encode-octets curve-g1-encode-len)))))

(local
 (defthm rp-fields-ok-of-binding
   (implies (rp-binding-ok inst b ds as bs)
            (rp-tr-fields-ok (rp-tr-fields-of inst (rp-transcript-fields b ds as bs))))
   :hints (("Goal" :in-theory (enable a7-u16 a7-u32 a7-uint a7-sha256 mm-octetsp
                                      curve-g1-encode-octets curve-g1-encode-len)))))

;; Under the input conditions, equal challenge inputs have equal field values.
(local
 (defthm rp-equal-tr-equal-values
   (implies (and (rp-binding-ok inst b1 ds1 as1 bs1)
                 (rp-binding-ok inst b2 ds2 as2 bs2)
                 (equal (rp-challenge-input inst b1 ds1 as1 bs1)
                        (rp-challenge-input inst b2 ds2 as2 bs2)))
            (equal (rp-tr-values inst (rp-transcript-fields b1 ds1 as1 bs1))
                   (rp-tr-values inst (rp-transcript-fields b2 ds2 as2 bs2))))
   :rule-classes nil
   :hints (("Goal" :use ((:instance rp-tr-values-injective-generic
                                    (dst (rp-inst-dst-challenge inst))
                                    (f1 (rp-tr-fields-of inst
                                                         (rp-transcript-fields b1 ds1 as1 bs1)))
                                    (f2 (rp-tr-fields-of inst
                                                         (rp-transcript-fields b2 ds2 as2 bs2))))
                         (:instance rp-fields-ok-of-binding (b b1) (ds ds1) (as as1) (bs bs1))
                         (:instance rp-fields-ok-of-binding (b b2) (ds ds2) (as as2) (bs bs2)))
            :in-theory (e/d (rp-tr-of-fields)
                            (rp-fields-ok-of-binding rp-tr-fields-of rp-tr-values
                             rp-transcript-fields a7-tr rp-tr-fields-ok rp-labels))))))

;; Equal field values give equal fields (u16, u32, point_to_octets_E1, serialize are injective on
;; their inputs).
(local
 (defthm rp-equal-values-equal-fields
   (implies (and (rp-binding-ok inst b1 ds1 as1 bs1)
                 (rp-binding-ok inst b2 ds2 as2 bs2)
                 (equal (rp-tr-values inst (rp-transcript-fields b1 ds1 as1 bs1))
                        (rp-tr-values inst (rp-transcript-fields b2 ds2 as2 bs2))))
            (equal (rp-transcript-fields b1 ds1 as1 bs1)
                   (rp-transcript-fields b2 ds2 as2 bs2)))
   :rule-classes nil
   :hints (("Goal" :use ((:instance rp-serialize-g1-injective (a ds1) (b ds2))
                         (:instance rp-serialize-g1-injective (a as1) (b as2))
                         (:instance rp-serialize-g1-injective (a bs1) (b bs2)))
            :in-theory (enable a7-u16 a7-u32 a7-uint)))))

(local
 (defthm rp-tr-of-fields-congruence
   (implies (equal f1 f2)
            (equal (rp-tr-of-fields inst f1) (rp-tr-of-fields inst f2)))
   :rule-classes nil))

(defthm rp-7-transcript-injective
  (implies (and (rp-binding-ok inst b1 ds1 as1 bs1)
                (rp-binding-ok inst b2 ds2 as2 bs2))
           (equal (equal (rp-challenge-input inst b1 ds1 as1 bs1)
                         (rp-challenge-input inst b2 ds2 as2 bs2))
                  (equal (rp-transcript-fields b1 ds1 as1 bs1)
                         (rp-transcript-fields b2 ds2 as2 bs2))))
  :hints (("Goal" :use (rp-equal-tr-equal-values
                        rp-equal-values-equal-fields
                        (:instance rp-tr-of-fields-congruence
                                   (f1 (rp-transcript-fields b1 ds1 as1 bs1))
                                   (f2 (rp-transcript-fields b2 ds2 as2 bs2))))
           :in-theory (disable rp-transcript-fields rp-binding-ok rp-tr-values))))

;; ---------------------------------------------------------------------------------------------
;; (b) a proof accepted for two bindings: a collision (the form of NP-4)

;; The abstract argument: equal challenges c = h(t1) = h(t2); equal t1, t2 give equal fields.
(local
 (defthm rp-7-collision-abstract
   (implies (and (rp-binding-ok inst b1 ds as bs)
                 (rp-binding-ok inst b2 ds as bs)
                 (equal c (mm-hash-to-scalar (rp-challenge-input inst b1 ds as bs)
                                             (rp-inst-dst-challenge-h2s inst)))
                 (equal c (mm-hash-to-scalar (rp-challenge-input inst b2 ds as bs)
                                             (rp-inst-dst-challenge-h2s inst)))
                 (or (not (equal (a7-ec-plugin-index (rp-binding-env-context b1))
                                 (a7-ec-plugin-index (rp-binding-env-context b2))))
                     (not (equal (a7-ec-env (rp-binding-env-context b1))
                                 (a7-ec-env (rp-binding-env-context b2))))
                     (not (equal (a7-ec-nonce (rp-binding-env-context b1))
                                 (a7-ec-nonce (rp-binding-env-context b2))))
                     (not (equal (rp-binding-name b1) (rp-binding-name b2)))
                     (not (equal (rp-binding-params b1) (rp-binding-params b2)))
                     (not (equal (rp-binding-lo b1) (rp-binding-lo b2)))
                     (not (equal (rp-binding-hi b1) (rp-binding-hi b2)))
                     (not (equal (rp-binding-d b1) (rp-binding-d b2)))))
            (let ((e1 (a7-ec-env (rp-binding-env-context b1)))
                  (e2 (a7-ec-env (rp-binding-env-context b2)))
                  (t1 (rp-challenge-input inst b1 ds as bs))
                  (t2 (rp-challenge-input inst b2 ds as bs)))
              (or (and (not (equal e1 e2))
                       (equal (a7-sha256 e1) (a7-sha256 e2)))
                  (and (mm-octetsp t1)
                       (mm-octetsp t2)
                       (not (equal t1 t2))
                       (equal (mm-hash-to-scalar t1 (rp-inst-dst-challenge-h2s inst))
                              (mm-hash-to-scalar t2 (rp-inst-dst-challenge-h2s inst)))))))
   :rule-classes nil
   :hints (("Goal" :use ((:instance rp-7-transcript-injective
                                    (ds1 ds) (as1 as) (bs1 bs) (ds2 ds) (as2 as) (bs2 bs))
                         (:instance rp-2-challenge (binding b1))
                         (:instance rp-2-challenge (binding b2)))
            :in-theory (disable rp-7-transcript-injective rp-2-challenge rp-binding-ok
                                rp-challenge-input mm-hash-to-scalar a7-sha256)))))

(defthm rp-7-acceptance-binding
  (let* ((gens (mm-commitment-generators *mm-api-id*))
         (y0 (nth 0 gens))
         (y1 (nth 1 gens))
         (k (len (rp-range-bases n)))
         (p (rp-parse-proof proof k))
         (ds (nth 1 p))
         (as (rp-recompute-a ds (nth 2 p) (nth 0 p) y0 y1))
         (bs (rp-recompute-b ds (nth 2 p) (nth 0 p) y1))
         (ec1 (rp-binding-env-context b1))
         (ec2 (rp-binding-env-context b2))
         (e1 (a7-ec-env ec1))
         (e2 (a7-ec-env ec2))
         (t1 (rp-challenge-input inst b1 ds as bs))
         (t2 (rp-challenge-input inst b2 ds as bs)))
    (implies (and (equal (rp-range-proof-verify inst c-prime n proof b1) :valid)
                  (equal (rp-range-proof-verify inst c-prime n proof b2) :valid)
                  (rp-binding-ok inst b1 ds as bs)
                  (rp-binding-ok inst b2 ds as bs)
                  (or (not (equal (a7-ec-plugin-index ec1) (a7-ec-plugin-index ec2)))
                      (not (equal e1 e2))
                      (not (equal (a7-ec-nonce ec1) (a7-ec-nonce ec2)))
                      (not (equal (rp-binding-name b1) (rp-binding-name b2)))
                      (not (equal (rp-binding-params b1) (rp-binding-params b2)))
                      (not (equal (rp-binding-lo b1) (rp-binding-lo b2)))
                      (not (equal (rp-binding-hi b1) (rp-binding-hi b2)))
                      (not (equal (rp-binding-d b1) (rp-binding-d b2)))))
             (or (and (not (equal e1 e2))
                      (equal (a7-sha256 e1) (a7-sha256 e2)))
                 (and (mm-octetsp t1)
                      (mm-octetsp t2)
                      (not (equal t1 t2))
                      (equal (mm-hash-to-scalar t1 (rp-inst-dst-challenge-h2s inst))
                             (mm-hash-to-scalar t2 (rp-inst-dst-challenge-h2s inst)))))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance rp-2-accepts (proof proof) (binding b1))
                 (:instance rp-2-accepts (proof proof) (binding b2))
                 (:instance rp-7-collision-abstract
                            (c (nth 0 (rp-parse-proof proof (len (rp-range-bases n)))))
                            (ds (nth 1 (rp-parse-proof proof (len (rp-range-bases n)))))
                            (as (rp-recompute-a
                                 (nth 1 (rp-parse-proof proof (len (rp-range-bases n))))
                                 (nth 2 (rp-parse-proof proof (len (rp-range-bases n))))
                                 (nth 0 (rp-parse-proof proof (len (rp-range-bases n))))
                                 (nth 0 (mm-commitment-generators *mm-api-id*))
                                 (nth 1 (mm-commitment-generators *mm-api-id*))))
                            (bs (rp-recompute-b
                                 (nth 1 (rp-parse-proof proof (len (rp-range-bases n))))
                                 (nth 2 (rp-parse-proof proof (len (rp-range-bases n))))
                                 (nth 0 (rp-parse-proof proof (len (rp-range-bases n))))
                                 (nth 1 (mm-commitment-generators *mm-api-id*))))))
           :in-theory (e/d (rp-verify-conditions)
                           (rp-2-accepts rp-range-proof-verify rp-challenge-input
                            mm-hash-to-scalar rp-parse-proof rp-recompute-a rp-recompute-b
                            rp-checks-but-challenge rp-range-bases rp-binding-ok a7-sha256
                            mm-commitment-generators)))))

;; ---------------------------------------------------------------------------------------------
;; (c) the date instance's identifiers

(defthm rp-7-date-dsts
  (let ((tags (list *a7-framework-id* *a7-dst-schema* *a7-dst-hdr* *a7-dst-ctx* *a7-dst-ph*
                    *a7-dst-cstmt* *a7-dst-env* *a7-magic*)))
    (and (equal (rp-inst-plugin-id *dr-instance*) *a7-plugin-id-date-range*)
         (equal (rp-inst-dst-challenge *dr-instance*) *dr-dst-challenge*)
         (equal (rp-inst-dst-challenge-h2s *dr-instance*) *dr-dst-challenge-h2s*)
         (mm-octetsp *dr-dst-challenge*)
         (<= 1 (len *dr-dst-challenge*))
         (<= (len *dr-dst-challenge*) 255)
         (mm-octetsp *dr-dst-challenge-h2s*)
         (<= 1 (len *dr-dst-challenge-h2s*))
         (<= (len *dr-dst-challenge-h2s*) 255)
         (not (equal *dr-dst-challenge* *dr-dst-challenge-h2s*))
         (not (member-equal *dr-dst-challenge* tags))
         (not (member-equal *dr-dst-challenge-h2s* tags))
         ;; the instance conditions of rp-binding-ok
         (rp-field-octets-p (rp-inst-plugin-id *dr-instance*))))
  :rule-classes nil)
