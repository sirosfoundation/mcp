; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Annex A.7.2.6 and A.7.2.8: the byte-level device message, binding digest
; and challenge derivation, for both registered point-addition profiles.

(in-package "ETSI-CD")

(include-book "proof-encoding")
(include-book "../envelope/plugin")
(include-book "kestrel/crypto/keccak/keccak" :dir :system)

(defconst *ep-dst-prefix* (mm-ascii "ETSI-TS-119-476-2/BBS-CD/1/ecdsa-pop/"))
(defconst *ep-dst-statement* (append *ep-dst-prefix* (mm-ascii "statement")))
(defconst *ep-dst-device-message* (append *ep-dst-prefix* (mm-ascii "device-message")))
(defconst *ep-dst-binding* (append *ep-dst-prefix* (mm-ascii "hashed-binding-challenge")))
(defconst *ep-dst-transfer* (append *ep-dst-prefix* (mm-ascii "transfer-challenge")))
(defconst *ep-dst-sm-bits* (append *ep-dst-prefix* (mm-ascii "sm-bits")))
(defconst *ep-dst-pa* (append *ep-dst-prefix* (mm-ascii "pa-challenge")))
(defconst *ep-dst-pa-h2f* (append *ep-dst-prefix* (mm-ascii "pa-challenge-h2f")))
(defconst *ep-dst-on-curve* (append *ep-dst-prefix* (mm-ascii "on-curve-challenge")))
(defconst *ep-dst-on-curve-h2f* (append *ep-dst-prefix* (mm-ascii "on-curve-challenge-h2f")))
(defconst *ep-dst-link* (append *ep-dst-prefix* (mm-ascii "link-challenge")))
(defconst *ep-dst-link-h2f* (append *ep-dst-prefix* (mm-ascii "link-challenge-h2f")))

(defun ep-plugin-statement (env-context attribute-name params t-oct)
  (a7-tr* *ep-dst-statement*
          ("plugin" *a7-plugin-id-device-binding*)
          ("plugin_index" (a7-u16 (a7-ec-plugin-index env-context)))
          ("attribute" attribute-name)
          ("params" params)
          ("env" (a7-ec-env env-context))
          ("T" t-oct)))

(defun ep-device-message (pstmt nonce nh)
  (a7-tr* *ep-dst-device-message*
          ("statement" pstmt)
          ("nv" nonce)
          ("nh" nh)))

(defun ep-device-message-from-proof (env-context view params pr)
  (ep-device-message (ep-plugin-statement env-context
                                          (a7-attr-name (a7-cv-attribute view))
                                          params (ep-pr-t-oct pr))
                     (a7-ec-nonce env-context) (ep-pr-nh pr)))

(defun ep-binding-digest (msg k-oct tr-ann oc-first-oct link-oct sm-first-oct)
  (a7-sha256 (a7-tr* *ep-dst-binding*
                     ("message_digest" (a7-sha256 msg))
                     ("K" k-oct)
                     ("transfer_announcements" tr-ann)
                     ("on_curve_first" oc-first-oct)
                     ("link_first" link-oct)
                     ("sm_first_messages" sm-first-oct))))

(defun ep-proof-binding-digest (msg pr)
  (ep-binding-digest msg (ep-pr-k-oct pr) (ep-pr-tr-ann pr) (ep-pr-oc-first-oct pr)
                     (ep-pr-link-oct pr) (ep-pr-sm-first-oct pr)))

(defun ep-device-message-representative (msg)
  (let ((digest (a7-sha256 msg)))
    (if (mm-failp digest)
        digest
      (mod (mm-os2ip digest) *ep-p256-n*))))

;; A.7.2.2 hash_to_fp uses the same RFC 9380 SHA-256 XMD as the core,
;; with a 48-octet output reduced in the P-256 base field.
(defun ep-hash-to-fp (octets dst)
  (if (mm-failp octets)
      octets
    (let ((uniform (mm-expand-message-xmd octets dst 48)))
      (if (mm-failp uniform)
          uniform
        (mod (mm-os2ip uniform) *ep-p256-p*)))))

(defun ep-transfer-challenge (m-prime i b-c)
  (let ((digest (a7-sha256 (a7-tr* *ep-dst-transfer* ("M" m-prime) ("i" (a7-u16 i))))))
    (if (mm-failp digest)
        digest
      (mm-os2ip (take (floor b-c 8) digest)))))

(defun ep-transfer-challenges-from (remaining i m-prime b-c)
  (if (zp remaining)
      nil
    (let ((c (ep-transfer-challenge m-prime i b-c)))
      (if (mm-failp c)
          c
        (let ((rest (ep-transfer-challenges-from (1- remaining) (1+ i) m-prime b-c)))
          (if (mm-failp rest) rest (cons c rest)))))))

;; FIPS 202, section 6.2: SHAKE256 uses capacity 512 with suffix 1111.
;; Kestrel's h2b/b2h are FIPS 202's byte and bit string conversions.
(defun ep-shake256-16 (octets)
  (if (mm-failp octets)
      octets
    (let ((input-bits (append (keccak::h2b octets) '(1 1 1 1))))
      (keccak::b2h (keccak::k-string-to-bitstring 128
                                               (keccak::keccak-c 512 input-bits 128))))))

(defun ep-sm-challenge-octets (m-prime)
  (ep-shake256-16 (a7-tr* *ep-dst-sm-bits* ("M" m-prime))))

;; Each octet supplies eight rounds, in low-bit to high-bit order.
(defun ep-sm-bits (m-prime)
  (let ((octets (ep-sm-challenge-octets m-prime)))
    (if (mm-failp octets) octets (keccak::h2b octets))))

(defun ep-pa-challenge (m-prime i)
  (ep-hash-to-fp (a7-tr* *ep-dst-pa* ("M" m-prime) ("round" (a7-u16 i)))
                 *ep-dst-pa-h2f*))

(defun ep-pa-challenges-from (remaining i m-prime)
  (if (zp remaining)
      nil
    (let ((e (ep-pa-challenge m-prime i)))
      (if (mm-failp e)
          e
        (let ((rest (ep-pa-challenges-from (1- remaining) (1+ i) m-prime)))
          (if (mm-failp rest) rest (cons e rest)))))))

(defun ep-on-curve-challenge (m-prime)
  (ep-hash-to-fp (a7-tr* *ep-dst-on-curve* ("M" m-prime)) *ep-dst-on-curve-h2f*))

(defun ep-link-challenge (m-prime)
  (ep-hash-to-fp (a7-tr* *ep-dst-link* ("M" m-prime)) *ep-dst-link-h2f*))

(defun ep-ecdsa-pop-challenges (m-prime entry-count b-c profile)
  (acl2::b* ((cs (ep-transfer-challenges-from entry-count 0 m-prime b-c))
             ((when (mm-failp cs)) cs)
             (bits (ep-sm-bits m-prime))
             ((when (mm-failp bits)) bits)
             (es (cond ((equal profile *ep-profile-shared*) bits)
                       ((equal profile *ep-profile-separate*)
                        (ep-pa-challenges-from *ep-sm-rounds* 0 m-prime))
                       (t :invalid)))
             ((when (mm-failp es)) es)
             (e-oc (ep-on-curve-challenge m-prime))
             ((when (mm-failp e-oc)) e-oc)
             (e-link (ep-link-challenge m-prime))
             ((when (mm-failp e-link)) e-link))
    (list cs e-oc e-link bits es)))

;; A SHA-256, SHAKE256 and XMD cross-check of the frozen transcript labels,
;; field order and output conventions. The octets are transcript fixtures.
(local
 (assert-event
  (let* ((pstmt (ep-plugin-statement (a7-env-context '(7 8) '(3 4) 7)
                                      (mm-ascii "device") '(1 2) '(5 6)))
         (msg (ep-device-message pstmt '(7 8) (mm-i2osp 0 32)))
         (m-prime (ep-binding-digest msg '(9) '(10) '(11) '(12) '(13))))
    (and (equal (mm-os2ip (a7-sha256 pstmt))
                #x027245fb4003e5098aa55f4dabe0b74bff931730ea007378dbc326f26e17d03f)
         (equal (mm-os2ip (a7-sha256 msg))
                #x724faebcb74ad6f54593dba4fbeb1cfd24f600932c911d7adecc34acffcc7b93)
         (equal (mm-os2ip m-prime)
                #xc043de231f7de6436d05e2caf666287846c0b8e562bfc37c9dbad11b04709059)
         (equal (ep-sm-challenge-octets m-prime)
                (mm-i2osp #x727eca4a96ba4df3f00d2c6ae62b4ed2 16))
         (equal (ep-transfer-challenge m-prime 3 112) #xf33e4e7b7ca11bf529754846ceef)
         (equal (ep-pa-challenge m-prime 3)
                #x1d25d74e9d60f1ebdb32694e3a44d03944d5f59f130b994304918e52edb76cec)
         (equal (ep-on-curve-challenge m-prime)
                #x1639da90bb697b9c67a0f7b62b17f6d920e00590a8d5562c2a17fe2faee7f826)
         (equal (ep-link-challenge m-prime)
                #xcc88cc63f835967bbacb5c5601b23c4ae1bf7dcdf47112bf2b48b4a161be1276)))))

(defthm ep-challenge-transcript-tags-distinct
  (no-duplicatesp-equal
   (list *ep-dst-statement* *ep-dst-device-message* *ep-dst-binding*
         *ep-dst-transfer* *ep-dst-sm-bits* *ep-dst-pa* *ep-dst-pa-h2f*
         *ep-dst-on-curve* *ep-dst-on-curve-h2f* *ep-dst-link* *ep-dst-link-h2f*))
  :rule-classes nil)

(local (include-book "kestrel/arithmetic-light/mod" :dir :system))

(defthm ep-hash-to-fp-range
  (let ((e (ep-hash-to-fp octets dst)))
    (implies (not (mm-failp e))
             (and (natp e) (< e *ep-p256-p*))))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable mm-expand-message-xmd mm-os2ip mod))))

(local
 (defthm ep-shake256-16-length
   (implies (not (mm-failp (ep-shake256-16 octets)))
            (equal (len (ep-shake256-16 octets)) 16))
   :hints (("Goal" :in-theory (e/d (keccak::b2h keccak::len-mult-of-8p)
                                   (keccak::keccak-c keccak::h2b
                                    keccak::k-string-to-bitstring))))))

(local
 (defthm ep-sm-bits-length
   (implies (not (mm-failp (ep-sm-bits m-prime)))
            (equal (len (ep-sm-bits m-prime)) *ep-sm-rounds*))
   :hints (("Goal" :in-theory (disable ep-shake256-16 a7-tr
                                      keccak::k-string-to-bitstring
                                      acl2::bytes-to-bits-little)))))

(local
 (defthm ep-transfer-challenges-count
   (implies (not (mm-failp (ep-transfer-challenges-from remaining i m-prime b-c)))
            (equal (len (ep-transfer-challenges-from remaining i m-prime b-c))
                   (nfix remaining)))
   :hints (("Goal" :induct (ep-transfer-challenges-from remaining i m-prime b-c)
            :in-theory (disable ep-transfer-challenge)))))

(local
 (defthm ep-pa-challenges-count
   (implies (not (mm-failp (ep-pa-challenges-from remaining i m-prime)))
            (equal (len (ep-pa-challenges-from remaining i m-prime))
                   (nfix remaining)))
   :hints (("Goal" :induct (ep-pa-challenges-from remaining i m-prime)
            :in-theory (disable ep-pa-challenge)))))

(defthm ep-ecdsa-pop-challenges-profile
  (let* ((ch (ep-ecdsa-pop-challenges m-prime entry-count b-c profile))
         (bits (nth 3 ch))
         (es (nth 4 ch)))
    (implies (not (mm-failp ch))
             (and (equal (len ch) 5)
                  (equal (len (nth 0 ch)) (nfix entry-count))
                  (equal (nth 1 ch) (ep-on-curve-challenge m-prime))
                  (equal (nth 2 ch) (ep-link-challenge m-prime))
                  (equal bits (ep-sm-bits m-prime))
                  (equal (len bits) *ep-sm-rounds*)
                  (equal (len es) *ep-sm-rounds*)
                  (or (equal profile *ep-profile-shared*) (equal profile *ep-profile-separate*))
                  (if (equal profile *ep-profile-shared*)
                      (equal es bits)
                    (equal es (ep-pa-challenges-from *ep-sm-rounds* 0 m-prime))))))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable ep-sm-bits ep-transfer-challenges-from
                                     ep-pa-challenges-from (:e ep-pa-challenges-from)
                                     ep-on-curve-challenge ep-link-challenge a7-tr))))

(in-theory (disable ep-ecdsa-pop-challenges ep-device-message-from-proof ep-proof-binding-digest))
