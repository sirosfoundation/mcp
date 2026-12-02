; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "oracle-transcripts")

(local
 (defthm ep-derivation-ok-u16
   (implies (and (ep-indexed-derivation-p role)
                 (not (mm-failp (ep-derivation-input role root i))))
            (not (mm-failp (a7-u16 i))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance ev-fail-in-when-tr-not-fail
                             (dst (ep-derivation-transcript-tag role))
                             (fields (ep-derivation-fields role root i))))
            :in-theory (e/d (ep-indexed-derivation-p ep-derivation-input
                             ep-derivation-fields a7-field-values a7-fail-in)
                            (ev-fail-in-when-tr-not-fail a7-tr a7-u16 mm-failp))))))

(local
 (defthm ep-derivation-nonfailed-u16-is-canonical
   (implies (not (mm-failp (a7-u16 i)))
            (and (true-listp (a7-u16 i))
                 (equal (mm-os2ip (a7-u16 i)) i)))
   :rule-classes nil
   :hints (("Goal" :use ((:instance ev-os2ip-of-i2osp (n 2) (x i)))
                   :in-theory (e/d (a7-u16 a7-uint) (ev-os2ip-of-i2osp mm-os2ip))))))

(local
 (defthm ep-same-derivation-input-readback
   (implies (and (not (mm-failp (ep-derivation-input r1 root1 i)))
                 (equal (ep-derivation-input r1 root1 i) (ep-derivation-input r2 root2 j)))
            (and (equal (true-list-fix (ep-derivation-transcript-tag r1))
                        (true-list-fix (ep-derivation-transcript-tag r2)))
                 (equal (ev-normal-fields (ep-derivation-fields r1 root1 i))
                        (ev-normal-fields (ep-derivation-fields r2 root2 j)))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance ev-tr-normal-injective
                             (d1 (ep-derivation-transcript-tag r1))
                             (d2 (ep-derivation-transcript-tag r2))
                             (f1 (ep-derivation-fields r1 root1 i))
                             (f2 (ep-derivation-fields r2 root2 j))))
            :in-theory (union-theories (theory 'minimal-theory) '(ep-derivation-input))))))

(local
 (defthm ep-derivation-transcript-tag-injective
   (implies (and (ep-derivation-role-p r1) (ep-derivation-role-p r2)
                 (equal (true-list-fix (ep-derivation-transcript-tag r1))
                        (true-list-fix (ep-derivation-transcript-tag r2))))
            (equal r1 r2))
   :rule-classes nil
   :hints (("Goal"
            :in-theory (union-theories (theory 'minimal-theory)
                                      '(ep-derivation-transcript-tag ep-derivation-role-p member-equal
                                        (:executable-counterpart true-list-fix)))))))

(local
 (defthm ep-derivation-read-root
   (implies (true-listp root)
            (equal (cadar (ev-normal-fields (ep-derivation-fields role root i))) root))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (ep-derivation-fields ev-normal-fields) (a7-u16))))))

(local
 (defthm ep-derivation-read-index
   (implies (and (ep-indexed-derivation-p role)
                 (not (mm-failp (ep-derivation-input role root i))))
            (equal (mm-os2ip (cadadr (ev-normal-fields (ep-derivation-fields role root i)))) i))
   :rule-classes nil
   :hints (("Goal" :use (ep-derivation-ok-u16 ep-derivation-nonfailed-u16-is-canonical)
                   :in-theory (e/d (ep-indexed-derivation-p ep-derivation-fields ev-normal-fields)
                                    (ep-derivation-input a7-u16 mm-os2ip mm-failp))))))

;; At a successfully framed derivation call, the byte key identifies the
;; role, the exact root digest and, where present, its canonical u16 index.
;; The index has no meaning in the three unindexed roles.
(defthm ep-derivation-input-identifies-role-root-index
  (implies (and (ep-derivation-role-p r1) (ep-derivation-role-p r2)
                (true-listp root1) (true-listp root2)
                (not (mm-failp (ep-derivation-input r1 root1 i)))
                (equal (ep-derivation-input r1 root1 i) (ep-derivation-input r2 root2 j)))
           (and (equal r1 r2) (equal root1 root2)
                (implies (ep-indexed-derivation-p r1) (equal i j))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-same-derivation-input-readback ep-derivation-transcript-tag-injective
                 (:instance ep-derivation-read-root (role r1) (root root1))
                 (:instance ep-derivation-read-root (role r2) (root root2) (i j))
                 (:instance ep-derivation-read-index (role r1) (root root1))
                 (:instance ep-derivation-read-index (role r2) (root root2) (i j)))
           :in-theory (theory 'minimal-theory))))

(defthm ep-derivation-address-identifies-role-root-index
  (implies (and (ep-derivation-role-p r1) (ep-derivation-role-p r2)
                (true-listp root1) (true-listp root2)
                (not (mm-failp (ep-derivation-input r1 root1 i)))
                (equal (ep-derivation-address r1 root1 i) (ep-derivation-address r2 root2 j)))
           (and (equal r1 r2) (equal root1 root2)
                (implies (ep-indexed-derivation-p r1) (equal i j))))
  :rule-classes nil
  :hints (("Goal" :use ep-derivation-input-identifies-role-root-index
                  :in-theory (e/d (ep-derivation-address ep-derivation-role-p)
                                  (ep-derivation-input a7-tr a7-u16 mm-failp)))))

;; Challenge evaluation depends on the root value. Equal root values reuse
;; all of these addresses and results, including the SM block and each PA
;; entry. Distinct original sources with equal roots are accounted for by
;; ep-binding-digest-collision-cases. Repeating the source is ordinary reuse.
(defthm ep-derivation-reuses-root
  (implies (equal root1 root2)
           (equal (ep-raw-digest (ep-derivation-address role root1 i))
                  (ep-raw-digest (ep-derivation-address role root2 i))))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable ep-raw-digest ep-derivation-address))))

;; Direct SHA-256 of a device message, of its binding preimage, and of a
;; transfer challenge have disjoint preimages because their framing tags
;; differ (the first pair is ep-device-message-distinct-from-binding-input).
;; SHA-256 calls *within* an XMD expansion are outside these claims.
(defthm ep-derivation-input-distinct-from-binding
  (implies (and (ep-derivation-role-p role)
                (not (mm-failp (ep-derivation-input role root i))))
           (not (equal (ep-derivation-input role root i)
                       (ep-binding-hash-input msg k tr oc link sm))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ev-tr-normal-injective
                                   (d1 (ep-derivation-transcript-tag role))
                                   (d2 *ep-dst-binding*)
                                   (f1 (ep-derivation-fields role root i))
                                   (f2 (ep-binding-hash-fields msg k tr oc link sm))))
                  :in-theory (e/d (ep-derivation-role-p ep-derivation-input
                                   ep-derivation-transcript-tag ep-binding-hash-input)
                                  (a7-tr ep-derivation-fields ep-binding-hash-fields
                                   ev-normal-fields mm-failp)))))

(defthm ep-derivation-input-distinct-from-device-message
  (implies (and (ep-derivation-role-p role)
                (not (mm-failp (ep-derivation-input role root i))))
           (not (equal (ep-derivation-input role root i)
                       (ep-device-message statement nonce nh))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ev-tr-normal-injective
                                   (d1 (ep-derivation-transcript-tag role))
                                   (d2 *ep-dst-device-message*)
                                   (f1 (ep-derivation-fields role root i))
                                   (f2 (list (list (mm-ascii "statement") statement)
                                             (list (mm-ascii "nv") nonce)
                                             (list (mm-ascii "nh") nh)))))
                  :in-theory (e/d (ep-derivation-role-p ep-derivation-input
                                   ep-derivation-transcript-tag ep-device-message)
                                  (a7-tr ep-derivation-fields ev-normal-fields mm-failp)))))

(defthm ep-mixed-raw-addresses-identify-slot
  (implies (and (natp i) (< i 4) (natp j) (< j 4)
                (equal (ep-mixed-raw-address i payload) (ep-mixed-raw-address j other)))
           (equal i j))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable ep-mixed-address))))

;; Neither a transfer nor a device SHAKE/XMD derivation can share the
;; primitive interface address of any of the three scalar slots.
(defthm ep-derived-interface-address-distinct-from-mixed-scalar
  (implies (and (ep-derivation-role-p role) (natp slot) (< slot 3))
           (not (equal (ep-derivation-address role root i) (ep-mixed-raw-address slot payload))))
  :rule-classes nil
  :hints (("Goal" :in-theory (e/d (ep-mixed-address)
                                  (ep-derivation-input ep-derivation-fields a7-tr mm-failp)))))
