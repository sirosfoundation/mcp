; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; CD-9 (a): completeness of the signature pseudocode of the ETSI profile "BBS with Committed
; Disclosures" (TS 119 476-2 Annex A), Sign (A.5.5.2) and Verify (A.5.5.3) with CoreSign
; (A.5.6.2) and CoreVerify (A.5.6.3), SHA-256 suite (api_id = *mm-api-id*, A.5.2.1), over the
; one curve model (G-1).
;
; Plain-language statement (CD-9 (a)):
;   "Whenever Sign(SK, PK, header, messages, message_types) returns a signature,
;    Verify(PK, signature, header, messages, message_types) returns VALID."
;
; Theorem: cd9-a-sign-verify. Its only hypothesis is that Sign returned a signature (neither
; INVALID nor ABORT). Sign checks its inputs itself: CoreSign rejects SK outside (0, r) and a PK
; that does not decode to SK * BP2.
;
; Models (each cites its section): mm-sign, mm-verify (mm/interface.lisp), mm-core-sign,
; mm-core-verify, mm-octets-to-signature, mm-signature-to-octets, mm-octets-to-pubkey
; (mm/core.lisp).
;
; Also exported: cd9-core-sign-verify, the same for CoreSign and CoreVerify on any generators,
; scalar messages and api_id.
;
; Proof. Verify recomputes Sign's message scalars and generators (the same functions on the same
; arguments, MM-1b), so it calls CoreVerify on CoreSign's arguments. CoreSign returned
; signature_to_octets(A, e) with A = B * inverse(SK + e), A in G1 and not the identity, e a
; nonzero scalar; octets_to_signature returns (A, e) on it (the curve model's decode-encode and
; subgroup-check constraints, OS2IP(I2OSP(e, 32)) = e). CoreVerify's checks are CoreSign's
; (octets_to_pubkey(PK) = SK * BP2, valid_message_vector, valid_generators, calculate_domain
; did not fail), its B is CoreSign's, and its pairing equation holds by
; core-equation-of-core-sign (curve/pairing.lisp).

(in-package "ETSI-CD")

(include-book "../curve/pairing")
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/append" :dir :system))

;; ---------------------------------------------------------------------------------------------
;; signature_to_octets and octets_to_signature (A.6.2.4.3, A.6.2.4.4)

;; I2OSP and OS2IP of mm/hash.lisp have etsi/encoding.lisp's bodies (A.2.3).
(local
 (defthm cd9-mm-os2ip-of-mm-i2osp
   (implies (and (natp n)
                 (natp x)
                 (< x (expt 2 (* 8 n))))
            (equal (mm-os2ip (mm-i2osp x n)) x))
   :hints (("Goal" :use os2ip-of-i2osp
            :in-theory (e/d (mm-os2ip mm-i2osp os2ip i2osp) (os2ip-of-i2osp))))))

;; The suffix after a prefix of known length.
(local
 (defthm cd9-nthcdr-of-append-len
   (implies (equal n (len a))
            (equal (nthcdr n (append a b)) b))))

;; octets_to_signature inverts signature_to_octets on a point of G1 other than the identity and
;; a nonzero scalar.
(local
 (defthm cd9-octets-to-signature-of-signature-to-octets
   (implies (and (mm-g1p a)
                 (not (equal a (mm-g1-identity)))
                 (mm-nonzero-scalar e))
            (equal (mm-octets-to-signature (mm-signature-to-octets a e))
                   (list a e)))
   :hints (("Goal" :in-theory (e/d (mm-signature-to-octets mm-slice mm-decode-g1
                                    curve-g1-decode-encode curve-g1-subgroup-check
                                    curve-g1p-not-invalid)
                                   (acl2::open-small-nthcdr))))))

;; ---------------------------------------------------------------------------------------------
;; CoreSign and CoreVerify (A.5.6.2, A.5.6.3)

;; What a successful CoreSign has checked and computed, in its own terms (not BBS-12's names).
(local
 (defthm cd9-core-sign-success
   (let* ((sig (mm-core-sign sk pk generators header messages api-id))
          (l (len messages))
          (q1 (nth 0 generators))
          (msg-generators (mm-slice generators 1 l))
          (domain (mm-calculate-domain pk q1 msg-generators header api-id))
          (e (mm-hash-to-scalar (mm-serialize (mm-scalar-fields
                                               (append (list sk) messages (list domain))))
                                (mm-h2s-dst api-id)))
          (b (mm-g1-add (mm-g1-add (mm-g1-p1) (mm-g1-mul q1 domain))
                        (mm-dot msg-generators messages))))
     (implies (not (mm-failp sig))
              (and (integerp sk) (< 0 sk) (< sk *mm-r*)
                   (equal (mm-octets-to-pubkey pk) (mm-g2-mul (mm-g2-bp2) sk))
                   (mm-valid-message-vector messages)
                   (mm-valid-generators generators l)
                   (not (mm-failp domain))
                   (natp e) (< e *mm-r*) (not (equal e 0))
                   (not (equal (mod (+ sk e) *mm-r*) 0))
                   (not (equal b (mm-g1-identity)))
                   (equal sig (mm-signature-to-octets (mm-g1-mul b (mm-inverse (+ sk e)))
                                                      e)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable mm-core-sign-a mm-core-sign-b mm-core-sign-e
                                       mm-core-sign-domain g1-mm-dot-is-dot mm-slice-1
                                       mm-1-core-sign-extra-rejections
                                       mm-octets-to-pubkey mm-calculate-domain)))))

;; A = B * inverse(SK + e) is not the identity when B is not and SK + e != 0 mod r (prime
;; order).
(local
 (defthm cd9-signed-a-nonidentity
   (implies (and (mm-g1p b)
                 (not (equal b (mm-g1-identity)))
                 (integerp sk)
                 (integerp e)
                 (not (equal (mod (+ sk e) *mm-r*) 0)))
            (not (equal (mm-g1-mul b (mm-inverse (+ sk e))) (mm-g1-identity))))))

;; The rules kept off in the proof below: the MM-1 rewrites to BBS-12's names, the decoders
;; and encoders, and the group normalizer, so that the procedures' terms stay as written.
(local
 (deftheory cd9-a-off
   '(mm-core-sign-a mm-core-sign-b mm-core-sign-e mm-core-sign-domain g1-mm-dot-is-dot
     mm-slice-1 mm-add-dot-is-bbs12-sum g1-lc-meta-correct
     mm-1-octets-to-signature-extra-rejections mm-1-octets-to-pubkey-extra-rejections
     mm-1-core-verify-extra-rejections mm-1-core-sign-extra-rejections mm-octets-to-pubkey
     mm-octets-to-signature mm-calculate-domain mm-signature-to-octets
     mm-core-sign-signature-to-octets mm-bbs12-signature-to-octets-value mm-dot)))

;; CoreVerify accepts signature_to_octets(B * inverse(SK + e), e) under the checks CoreSign
;; made.
(local
 (defthm cd9-core-verify-of-signed
   (let* ((l (len messages))
          (q1 (nth 0 generators))
          (msg-generators (mm-slice generators 1 l))
          (domain (mm-calculate-domain pk q1 msg-generators header api-id))
          (b (mm-g1-add (mm-g1-add (mm-g1-p1) (mm-g1-mul q1 domain))
                        (mm-dot msg-generators messages))))
     (implies (and (integerp sk)
                   (mm-nonzero-scalar e)
                   (equal (mm-octets-to-pubkey pk) (mm-g2-mul (mm-g2-bp2) sk))
                   (mm-valid-message-vector messages)
                   (mm-valid-generators generators l)
                   (not (mm-failp domain))
                   (not (equal (mod (+ sk e) *mm-r*) 0))
                   (not (equal b (mm-g1-identity))))
              (equal (mm-core-verify pk (mm-signature-to-octets
                                         (mm-g1-mul b (mm-inverse (+ sk e))) e)
                                     generators header messages api-id)
                     :valid)))
   :rule-classes nil
   :hints (("Goal" :do-not-induct t
            :use ((:instance core-equation-of-core-sign
                             (b (mm-g1-add (mm-g1-add (mm-g1-p1)
                                                      (mm-g1-mul (nth 0 generators)
                                                                 (mm-calculate-domain
                                                                  pk (nth 0 generators)
                                                                  (mm-slice generators 1
                                                                            (len messages))
                                                                  header api-id)))
                                           (mm-dot (mm-slice generators 1 (len messages))
                                                   messages)))))
            :in-theory (set-difference-theories (current-theory :here)
                                                (union-theories (theory 'cd9-a-off)
                                                                (theory 'g1-algebra-rules)))))))

;; CoreSign-level completeness: whenever CoreSign returns a signature, CoreVerify accepts it on
;; the same PK, generators, header, messages and api_id.
(defthm cd9-core-sign-verify
  (let ((sig (mm-core-sign sk pk generators header messages api-id)))
    (implies (not (mm-failp sig))
             (equal (mm-core-verify pk sig generators header messages api-id)
                    :valid)))
  :rule-classes nil
  :hints (("Goal" :use (cd9-core-sign-success
                        (:instance cd9-core-verify-of-signed
                                   (e (mm-hash-to-scalar
                                       (mm-serialize
                                        (mm-scalar-fields
                                         (append (list sk) messages
                                                 (list (mm-calculate-domain
                                                        pk (nth 0 generators)
                                                        (mm-slice generators 1 (len messages))
                                                        header api-id)))))
                                       (mm-h2s-dst api-id)))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(mm-nonzero-scalar mm-canonical-scalar natp)))))

;; ---------------------------------------------------------------------------------------------
;; CD-9 (a)

;; CD-9 (a). Whenever Sign returns a signature, Verify accepts it on the same PK, header,
;; messages and message_types.
(defthm cd9-a-sign-verify
  (let ((signature (mm-sign sk pk header messages message-types)))
    (implies (not (mm-failp signature))
             (equal (mm-verify pk signature header messages message-types)
                    :valid)))
  :hints (("Goal" :use ((:instance cd9-core-sign-verify
                                   (generators (mm-create-generators
                                                (+ 1 (len (mm-messages-to-scalars
                                                           messages message-types *mm-api-id*)))
                                                *mm-api-id*))
                                   (messages (mm-messages-to-scalars messages message-types
                                                                     *mm-api-id*))
                                   (api-id *mm-api-id*)))
           :in-theory (disable mm-core-sign mm-core-verify mm-messages-to-scalars
                               mm-create-generators (:e mm-create-generators)))))
