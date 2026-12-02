; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Exact primitive-interface inputs for the single core/date/pseudonym/device
; layout. The outer SHA-256, SHAKE256 and XMD interfaces are explicit.
; An XMD address denotes an expansion, whose internal SHA-256 calls have
; their own preimages. Address uniqueness at this interface concerns those
; input bytes and tags, independently of any equality of outputs.

(in-package "ETSI-CD")

(include-book "mixed-addresses")

(defun ep-root-input-with-digest (digest k tr oc link sm)
  (a7-tr* *ep-dst-binding*
          ("message_digest" digest)
          ("K" k)
          ("transfer_announcements" tr)
          ("on_curve_first" oc)
          ("link_first" link)
          ("sm_first_messages" sm)))

;; The verifier uses the same SHA-256(msg) for both the ECDSA
;; representative and the message_digest field of the binding preimage.
(defthm ep-device-message-digest-reuse
  (let ((digest (a7-sha256 msg)))
    (and (equal (ep-binding-hash-input msg k tr oc link sm)
                (ep-root-input-with-digest digest k tr oc link sm))
         (equal (ep-device-message-representative msg)
                (if (mm-failp digest)
                    digest
                  (mod (mm-os2ip digest) *ep-p256-n*)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (e/d (ep-binding-hash-input ep-binding-hash-fields
                                   ep-root-input-with-digest ep-device-message-representative)
                                  (a7-sha256 a7-tr mod mm-os2ip)))))

(defun ep-derivation-role-p (role)
  (member-eq role '(:transfer :sm-bits :pa :on-curve :link)))

(defun ep-indexed-derivation-p (role)
  (member-eq role '(:transfer :pa)))

(defun ep-derivation-transcript-tag (role)
  (case role
    (:transfer *ep-dst-transfer*)
    (:sm-bits *ep-dst-sm-bits*)
    (:pa *ep-dst-pa*)
    (:on-curve *ep-dst-on-curve*)
    (:link *ep-dst-link*)
    (otherwise nil)))

(defun ep-derivation-fields (role root i)
  (cons (list (mm-ascii "M") root)
        (case role
          (:transfer (list (list (mm-ascii "i") (a7-u16 i))))
          (:pa (list (list (mm-ascii "round") (a7-u16 i))))
          (otherwise nil))))

(defun ep-derivation-input (role root i)
  (a7-tr (ep-derivation-transcript-tag role) (ep-derivation-fields role root i)))

(defun ep-derivation-address (role root i)
  (let ((input (ep-derivation-input role root i)))
    (case role
      (:transfer (list :sha256 input))
      (:sm-bits (list :shake256-16 input))
      (:pa (list :xmd-sha256-48 *ep-dst-pa-h2f* input))
      (:on-curve (list :xmd-sha256-48 *ep-dst-on-curve-h2f* input))
      (:link (list :xmd-sha256-48 *ep-dst-link-h2f* input))
      (otherwise nil))))

(defun ep-mixed-raw-address (slot payload)
  (let ((key (ep-mixed-address slot payload)))
    (case (car key)
      (:hash-to-scalar (list :xmd-sha256-48 (cadr key) (caddr key)))
      (:sha256 key)
      (otherwise nil))))

(defun ep-raw-digest (address)
  (case (car address)
    (:sha256 (a7-sha256 (cadr address)))
    (:shake256-16 (ep-shake256-16 (cadr address)))
    (:xmd-sha256-48
     (let ((payload (caddr address)))
       (if (mm-failp payload)
           payload
         (mm-expand-message-xmd payload (cadr address) 48))))
    (otherwise :invalid)))

(defun ep-reduce-word (bytes modulus)
  (if (mm-failp bytes) bytes (mod (mm-os2ip bytes) modulus)))

(defun ep-transfer-prefix (bytes b-c)
  (if (mm-failp bytes) bytes (mm-os2ip (take (floor b-c 8) bytes))))

(defun ep-sm-round-bits (bytes)
  (if (mm-failp bytes) bytes (keccak::h2b bytes)))

(defthm ep-raw-transfer-challenge
  (equal (ep-transfer-challenge root i b-c)
         (ep-transfer-prefix (ep-raw-digest (ep-derivation-address :transfer root i)) b-c))
  :rule-classes nil
  :hints (("Goal" :in-theory (e/d (ep-transfer-challenge)
                                  (a7-tr a7-sha256 a7-u16 mm-failp mm-os2ip floor take)))))

(defthm ep-raw-sm-bits
  (equal (ep-sm-bits root)
         (ep-sm-round-bits (ep-raw-digest (ep-derivation-address :sm-bits root 0))))
  :rule-classes nil
  :hints (("Goal" :in-theory (e/d (ep-sm-bits ep-sm-challenge-octets)
                                  (a7-tr ep-shake256-16 mm-failp keccak::h2b)))))

(defthm ep-raw-pa-challenge
  (equal (ep-pa-challenge root i)
         (ep-reduce-word (ep-raw-digest (ep-derivation-address :pa root i)) *ep-p256-p*))
  :rule-classes nil
  :hints (("Goal" :in-theory (e/d (ep-pa-challenge ep-hash-to-fp)
                                  (a7-tr a7-u16 mm-expand-message-xmd mm-failp mm-os2ip mod)))))

(defthm ep-raw-on-curve-challenge
  (equal (ep-on-curve-challenge root)
         (ep-reduce-word (ep-raw-digest (ep-derivation-address :on-curve root 0)) *ep-p256-p*))
  :rule-classes nil
  :hints (("Goal" :in-theory (e/d (ep-on-curve-challenge ep-hash-to-fp)
                                  (a7-tr mm-expand-message-xmd mm-failp mm-os2ip mod)))))

(defthm ep-raw-link-challenge
  (equal (ep-link-challenge root)
         (ep-reduce-word (ep-raw-digest (ep-derivation-address :link root 0)) *ep-p256-p*))
  :rule-classes nil
  :hints (("Goal" :in-theory (e/d (ep-link-challenge ep-hash-to-fp)
                                  (a7-tr mm-expand-message-xmd mm-failp mm-os2ip mod)))))

(local
 (defthm ep-xmd-48-not-invalid
   (not (equal (mm-expand-message-xmd payload dst 48) :invalid))
   :hints (("Goal" :in-theory (e/d (mm-expand-message-xmd)
                                   (sha2::sha-256-bytes mm-i2osp mm-xmd-blocks
                                    mm-expand-message-xmd-48-abort))))))

(defthm ep-mixed-scalar-via-raw-word
  (implies (and (natp slot) (< slot 3))
           (equal (ep-mixed-evaluate (ep-mixed-address slot payload))
                  (ep-reduce-word (ep-raw-digest (ep-mixed-raw-address slot payload)) *mm-r*)))
  :rule-classes nil
  :hints (("Goal" :in-theory (e/d (ep-mixed-evaluate ep-mixed-address mm-hash-to-scalar mm-failp)
                                  (mm-expand-message-xmd mm-os2ip mod)))))

(defthm ep-mixed-device-root-via-raw-digest
  (equal (ep-binding-digest msg k tr oc link sm)
         (ep-raw-digest (ep-mixed-raw-address 3 (ep-binding-hash-input msg k tr oc link sm))))
  :rule-classes nil
  :hints (("Goal" :use ep-binding-digest-as-sha256
                  :in-theory (e/d (ep-mixed-address)
                                  (ep-binding-digest ep-binding-hash-input a7-sha256)))))
