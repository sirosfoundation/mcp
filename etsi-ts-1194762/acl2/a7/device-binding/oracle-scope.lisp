; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "oracle-keys")

(local
 (defthm ep-true-listp-of-u16
   (implies (not (mm-failp (a7-u16 x)))
            (true-listp (a7-u16 x)))
   :hints (("Goal" :in-theory (enable a7-u16)))))

(local
 (defthm ep-u16-injective
   (implies (and (not (mm-failp (a7-u16 x)))
                 (not (mm-failp (a7-u16 y)))
                 (equal (a7-u16 x) (a7-u16 y)))
            (equal x y))
   :rule-classes nil
   :hints (("Goal" :use ((:instance ev-os2ip-of-i2osp (n 2) (x x))
                         (:instance ev-os2ip-of-i2osp (n 2) (x y)))
            :in-theory (e/d (a7-u16 a7-uint) (ev-os2ip-of-i2osp))))))

(local
 (defun ep-device-message-fields (pstmt nonce nh)
   (list (list (mm-ascii "statement") pstmt)
         (list (mm-ascii "nv") nonce)
         (list (mm-ascii "nh") nh))))

;; The two SHA-256 calls in the binding construction have disjoint
;; preimages for every successfully framed device message. This statement
;; is about their input bytes, regardless of the digest values.
(defthm ep-device-message-distinct-from-binding-input
  (implies (not (mm-failp (ep-device-message stmt nonce nh)))
           (not (equal (ep-device-message stmt nonce nh)
                       (ep-binding-hash-input msg k tr oc link sm))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ev-tr-normal-injective
                         (d1 *ep-dst-device-message*) (d2 *ep-dst-binding*)
                         (f1 (ep-device-message-fields stmt nonce nh))
                         (f2 (ep-binding-hash-fields msg k tr oc link sm))))
           :in-theory (e/d (ep-device-message ep-device-message-fields ep-binding-hash-input)
                           (a7-tr ep-binding-hash-fields mm-failp)))))

(defthm ep-device-message-injective-on-fields
  (implies (and (true-listp stmt1) (true-listp stmt2)
                (true-listp nonce1) (true-listp nonce2)
                (true-listp nh1) (true-listp nh2)
                (not (mm-failp (ep-device-message stmt1 nonce1 nh1)))
                (equal (ep-device-message stmt1 nonce1 nh1)
                       (ep-device-message stmt2 nonce2 nh2)))
           (and (equal stmt1 stmt2) (equal nonce1 nonce2) (equal nh1 nh2)))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ev-tr-normal-injective
                         (d1 *ep-dst-device-message*) (d2 *ep-dst-device-message*)
                         (f1 (ep-device-message-fields stmt1 nonce1 nh1))
                         (f2 (ep-device-message-fields stmt2 nonce2 nh2))))
           :in-theory (e/d (ep-device-message ep-device-message-fields ev-normal-fields)
                           (a7-tr mm-failp)))))

(local
 (defun ep-plugin-statement-fields (ec name params t-oct)
   (list (list (mm-ascii "plugin") *a7-plugin-id-device-binding*)
         (list (mm-ascii "plugin_index") (a7-u16 (a7-ec-plugin-index ec)))
         (list (mm-ascii "attribute") name)
         (list (mm-ascii "params") params)
         (list (mm-ascii "env") (a7-ec-env ec))
         (list (mm-ascii "T") t-oct))))

(defthm ep-plugin-statement-injective-on-fields
  (implies (and (true-listp name1) (true-listp name2)
                (true-listp params1) (true-listp params2)
                (true-listp t1) (true-listp t2)
                (true-listp (a7-ec-env ec1)) (true-listp (a7-ec-env ec2))
                (not (mm-failp (ep-plugin-statement ec1 name1 params1 t1)))
                (equal (ep-plugin-statement ec1 name1 params1 t1)
                       (ep-plugin-statement ec2 name2 params2 t2)))
           (and (equal (a7-ec-plugin-index ec1) (a7-ec-plugin-index ec2))
                (equal name1 name2) (equal params1 params2)
                (equal (a7-ec-env ec1) (a7-ec-env ec2)) (equal t1 t2)))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ev-tr-normal-injective
                         (d1 *ep-dst-statement*) (d2 *ep-dst-statement*)
                         (f1 (ep-plugin-statement-fields ec1 name1 params1 t1))
                         (f2 (ep-plugin-statement-fields ec2 name2 params2 t2)))
                        (:instance ev-fail-in-when-tr-not-fail
                         (dst *ep-dst-statement*)
                         (fields (ep-plugin-statement-fields ec1 name1 params1 t1)))
                        (:instance ev-fail-in-when-tr-not-fail
                         (dst *ep-dst-statement*)
                         (fields (ep-plugin-statement-fields ec2 name2 params2 t2)))
                        (:instance ep-u16-injective
                         (x (a7-ec-plugin-index ec1)) (y (a7-ec-plugin-index ec2))))
           :in-theory (e/d (ep-plugin-statement ep-plugin-statement-fields ev-normal-fields
                                               a7-field-values a7-fail-in)
                           (a7-tr a7-u16 a7-ec-plugin-index a7-ec-env mm-failp
                                  ev-fail-in-when-tr-not-fail)))))

(local
 (defthm ep-true-listp-of-plugin-statement
   (implies (not (mm-failp (ep-plugin-statement ec name params t-oct)))
            (true-listp (ep-plugin-statement ec name params t-oct)))
   :hints (("Goal" :in-theory (e/d (ep-plugin-statement) (a7-tr mm-failp))))))

;; The verifier's exact device message fixes both the plugin scope and the
;; nonce/commitment data.  Distinct typed scopes can yield the same binding
;; digest only through the inner or outer collision cases in oracle-keys.
(defthm ep-device-message-from-proof-determines-scope
  (let* ((name1 (a7-attr-name (a7-cv-attribute view1)))
         (name2 (a7-attr-name (a7-cv-attribute view2)))
         (nonce1 (a7-ec-nonce ec1)) (nonce2 (a7-ec-nonce ec2))
         (t1 (ep-pr-t-oct pr1)) (t2 (ep-pr-t-oct pr2))
         (nh1 (ep-pr-nh pr1)) (nh2 (ep-pr-nh pr2))
         (stmt1 (ep-plugin-statement ec1 name1 params1 t1))
         (stmt2 (ep-plugin-statement ec2 name2 params2 t2)))
    (implies (and (true-listp name1) (true-listp name2)
                  (true-listp params1) (true-listp params2)
                  (true-listp t1) (true-listp t2) (true-listp nh1) (true-listp nh2)
                  (true-listp (a7-ec-env ec1)) (true-listp (a7-ec-env ec2))
                  (true-listp nonce1) (true-listp nonce2)
                  (not (mm-failp stmt1)) (not (mm-failp stmt2))
                  (not (mm-failp (ep-device-message-from-proof ec1 view1 params1 pr1)))
                  (equal (ep-device-message-from-proof ec1 view1 params1 pr1)
                         (ep-device-message-from-proof ec2 view2 params2 pr2)))
             (and (equal (a7-ec-plugin-index ec1) (a7-ec-plugin-index ec2))
                  (equal name1 name2) (equal params1 params2)
                  (equal (a7-ec-env ec1) (a7-ec-env ec2)) (equal nonce1 nonce2)
                  (equal t1 t2) (equal nh1 nh2))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ep-true-listp-of-plugin-statement
                         (ec ec1) (name (a7-attr-name (a7-cv-attribute view1)))
                         (params params1) (t-oct (ep-pr-t-oct pr1)))
                        (:instance ep-true-listp-of-plugin-statement
                         (ec ec2) (name (a7-attr-name (a7-cv-attribute view2)))
                         (params params2) (t-oct (ep-pr-t-oct pr2)))
                        (:instance ep-device-message-injective-on-fields
                         (stmt1 (ep-plugin-statement ec1 (a7-attr-name (a7-cv-attribute view1))
                                                    params1 (ep-pr-t-oct pr1)))
                         (stmt2 (ep-plugin-statement ec2 (a7-attr-name (a7-cv-attribute view2))
                                                    params2 (ep-pr-t-oct pr2)))
                         (nonce1 (a7-ec-nonce ec1)) (nonce2 (a7-ec-nonce ec2))
                         (nh1 (ep-pr-nh pr1)) (nh2 (ep-pr-nh pr2)))
                        (:instance ep-plugin-statement-injective-on-fields
                         (name1 (a7-attr-name (a7-cv-attribute view1)))
                         (name2 (a7-attr-name (a7-cv-attribute view2)))
                         (t1 (ep-pr-t-oct pr1)) (t2 (ep-pr-t-oct pr2))))
           :in-theory (e/d (ep-device-message-from-proof)
                           (ep-plugin-statement ep-device-message mm-failp a7-ec-nonce
                                                a7-ec-plugin-index a7-ec-env a7-attr-name
                                                a7-cv-attribute ep-pr-t-oct ep-pr-nh
                                                ep-true-listp-of-plugin-statement)))))
