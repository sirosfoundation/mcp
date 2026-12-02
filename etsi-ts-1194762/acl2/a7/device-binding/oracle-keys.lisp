; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "challenges")
(include-book "../envelope/codec")

;; A.7.2.8's root oracle is keyed by these exact bytes.  Expose the key
;; separately so that repetition of the same input is distinguishable from
;; a collision of the binding hash on different inputs.
(defun ep-binding-hash-fields (msg k tr oc link sm)
  (list (list (mm-ascii "message_digest") (a7-sha256 msg))
        (list (mm-ascii "K") k)
        (list (mm-ascii "transfer_announcements") tr)
        (list (mm-ascii "on_curve_first") oc)
        (list (mm-ascii "link_first") link)
        (list (mm-ascii "sm_first_messages") sm)))

(defun ep-binding-hash-input (msg k tr oc link sm)
  (a7-tr *ep-dst-binding* (ep-binding-hash-fields msg k tr oc link sm)))

(defthm ep-binding-digest-as-sha256
  (equal (ep-binding-digest msg k tr oc link sm)
         (a7-sha256 (ep-binding-hash-input msg k tr oc link sm)))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable ep-binding-digest ep-binding-hash-input ep-binding-hash-fields))))

(local
 (defthm ep-true-listp-of-successful-sha256
   (implies (not (mm-failp x)) (true-listp (a7-sha256 x)))
   :hints (("Goal" :in-theory (enable a7-sha256 sha2::sha-256-bytes sha2::sha-256)))))

;; The argument lists describe the fields of the successfully parsed keys.
;; The inner SHA-256 digest is the only hashed field in this encoding.
(defthm ep-binding-hash-input-injective-on-fields
  (implies (and (not (mm-failp msg1)) (not (mm-failp msg2))
                (true-listp k1) (true-listp k2) (true-listp tr1) (true-listp tr2)
                (true-listp oc1) (true-listp oc2) (true-listp link1) (true-listp link2)
                (true-listp sm1) (true-listp sm2)
                (not (mm-failp (ep-binding-hash-input msg1 k1 tr1 oc1 link1 sm1)))
                (equal (ep-binding-hash-input msg1 k1 tr1 oc1 link1 sm1)
                       (ep-binding-hash-input msg2 k2 tr2 oc2 link2 sm2)))
           (and (equal (a7-sha256 msg1) (a7-sha256 msg2))
                (equal k1 k2) (equal tr1 tr2) (equal oc1 oc2)
                (equal link1 link2) (equal sm1 sm2)))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance ev-tr-normal-injective
                            (d1 *ep-dst-binding*) (d2 *ep-dst-binding*)
                            (f1 (ep-binding-hash-fields msg1 k1 tr1 oc1 link1 sm1))
                            (f2 (ep-binding-hash-fields msg2 k2 tr2 oc2 link2 sm2))))
           :in-theory (e/d (ep-binding-hash-input ep-binding-hash-fields ev-normal-fields)
                           (a7-tr a7-sha256 mm-failp)))))

;; For different root-source fields, either the concrete binding inputs
;; differ and their binding hash collided, or the pre-hashed messages differ
;; and their inner SHA-256 digest collided.  The theorem uses no probabilistic
;; assumption about either SHA-256 call.
(defthm ep-binding-digest-collision-cases
  (implies (and (not (mm-failp msg1)) (not (mm-failp msg2))
                (true-listp k1) (true-listp k2) (true-listp tr1) (true-listp tr2)
                (true-listp oc1) (true-listp oc2) (true-listp link1) (true-listp link2)
                (true-listp sm1) (true-listp sm2)
                (not (mm-failp (ep-binding-hash-input msg1 k1 tr1 oc1 link1 sm1)))
                (not (mm-failp (ep-binding-hash-input msg2 k2 tr2 oc2 link2 sm2)))
                (not (equal (list msg1 k1 tr1 oc1 link1 sm1)
                            (list msg2 k2 tr2 oc2 link2 sm2)))
                (equal (ep-binding-digest msg1 k1 tr1 oc1 link1 sm1)
                       (ep-binding-digest msg2 k2 tr2 oc2 link2 sm2)))
           (let ((key1 (ep-binding-hash-input msg1 k1 tr1 oc1 link1 sm1))
                 (key2 (ep-binding-hash-input msg2 k2 tr2 oc2 link2 sm2)))
             (or (and (not (equal key1 key2))
                      (equal (a7-sha256 key1) (a7-sha256 key2)))
                 (and (not (equal msg1 msg2))
                      (equal (a7-sha256 msg1) (a7-sha256 msg2))))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance ep-binding-digest-as-sha256
                            (msg msg1) (k k1) (tr tr1) (oc oc1) (link link1) (sm sm1))
                 (:instance ep-binding-digest-as-sha256
                            (msg msg2) (k k2) (tr tr2) (oc oc2) (link link2) (sm sm2))
                 (:instance ep-binding-hash-input-injective-on-fields))
           :in-theory (disable ep-binding-hash-input ep-binding-digest a7-sha256 mm-failp))))
