; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-public-verifier-loop")
(include-book "oracle-xmd")
(local (include-book "kestrel/arithmetic-light/mod" :dir :system))

;; In the single-credential device theorem the request names one registered
;; issuer and schema. Express the actual credential guard both before and
;; after filling its digest from the public table.
(defthm ep-single-credential-schema-guard
  (let* ((schema (a7-ip-schema issuer))
         (digest (ep-read-only-sha256 sha (ep-schema-sha-address schema))))
    (equal (ep-public-credentials-ok sha
              (list (list (a7-ip-pk issuer) supplied disclosures)) (list issuer))
           (and (a7-valid-schema schema)
                (not (mm-failp digest))
                (equal supplied digest)
                (a7-disclose-ok disclosures schema -1)
                t)))
  :rule-classes nil
  :hints (("Goal" :in-theory (e/d (ep-public-credentials-ok a7-creq-issuer-pk
                                    a7-creq-schema-digest a7-creq-disclose)
                                   (ep-read-only-sha256 ep-schema-sha-address a7-valid-schema
                                    a7-ip-schema a7-ip-pk a7-disclose-ok mm-failp)))))

(defthm ep-single-credential-provisioned-schema-guard
  (let* ((schema (a7-ip-schema issuer))
         (digest (ep-read-only-sha256 sha (ep-schema-sha-address schema))))
    (equal (ep-public-credentials-ok sha
              (list (list (a7-ip-pk issuer) digest disclosures)) (list issuer))
           (and (a7-valid-schema schema)
                (not (mm-failp digest))
                (a7-disclose-ok disclosures schema -1)
                t)))
  :rule-classes nil
  :hints (("Goal" :use (:instance ep-single-credential-schema-guard
                          (supplied (ep-read-only-sha256 sha (ep-schema-sha-address
                                                               (a7-ip-schema issuer)))))
                  :in-theory (theory 'ground-zero))))

(local
 (defthm ep-last-of-nonempty-tail
   (implies (consp y)
            (equal (last (append x y)) (last y)))
   :hints (("Goal" :induct (binary-append x y)))))

(local
 (defthm ep-end-zero-implies-cons
   (implies (equal (last x) '(0)) (consp x))
   :rule-classes :forward-chaining))

(local
 (defthm ep-encoded-attribute-last-byte
   (implies (and (or (eq (a7-attr-kind attr) :octets)
                     (equal (a7-attr-blind attr) 0))
                 (not (mm-failp (a7-encode-attribute attr))))
            (equal (last (a7-encode-attribute attr)) '(0)))
   :hints (("Goal" :in-theory (e/d (a7-encode-attribute a7-cat-list a7-fail-in a7-append-all mm-failp)
                                      (a7-var8 a7-u16 a7-attr-kind a7-attr-blind))))))

(local
 (defthm ep-encoded-attributes-last-byte
   (implies (and (consp attrs) (a7-valid-schema-loop attrs prev l)
                 (not (mm-failp (a7-encode-attributes attrs))))
            (equal (last (a7-encode-attributes attrs)) '(0)))
   :hints (("Goal" :induct (a7-valid-schema-loop attrs prev l)
                   :in-theory (e/d (a7-encode-attributes a7-scalars-fields-ok a7-octets-fields-ok
                                     a7-cat-list a7-fail-in a7-append-all mm-failp)
                                   (a7-encode-attribute a7-valid-name a7-attr-kind a7-attr-blind
                                    a7-attr-name a7-message-count))))))

(defthm ep-valid-encoded-schema-last-byte
  (implies (and (a7-valid-schema schema) (not (mm-failp (a7-encode-schema schema))))
           (equal (last (a7-encode-schema schema)) '(0)))
  :rule-classes nil
  :hints (("Goal" :use (:instance ep-encoded-attributes-last-byte
                          (attrs (a7-schema-attributes schema)) (prev nil) (l 0))
                  :in-theory (e/d (a7-encode-schema a7-valid-schema a7-cat-list a7-fail-in
                                   a7-append-all mm-failp)
                                  (a7-valid-schema-loop a7-encode-attributes a7-valid-name
                                   a7-var8 a7-u8 a7-schema-id a7-schema-attributes)))))

;; The schema address begins with its nonempty transcript tag. Its final
;; field is the canonical schema: the last Octets attribute ends in its
;; zero kind byte, and a valid Scalars attribute ends in its zero blind flag.
(defthm ep-registered-schema-address-ends
  (let ((key (ep-schema-sha-address schema)))
    (implies (and (a7-valid-schema schema) (not (mm-failp key)))
             (and (equal (car key) (len *a7-dst-schema*))
                  (equal (last key) '(0)))))
  :rule-classes nil
  :hints (("Goal" :use ep-valid-encoded-schema-last-byte
                  :in-theory (e/d (ep-schema-sha-address a7-tr a7-tr-loop a7-field-values
                                   a7-cat-list a7-fail-in a7-append-all mm-failp)
                                  (a7-encode-schema a7-valid-schema a7-u32)))))

(local
 (defthm ep-nonempty-dst-last-octet
   (implies (and (< 0 (len dst)) (< (len dst) 256))
            (equal (last (ep-xmd-block-input seed round dst)) (list (len dst))))
   :hints (("Goal" :in-theory (e/d (ep-xmd-block-input ep-xmd-dst-prime mm-i2osp
                                    acl2::unpackbv acl2::bvchop)
                                   (len))))))

;; This applies to every block seed and every round. A wallet may still
;; make arbitrary raw SHA queries at the schema address.
(defthm ep-registered-schema-outside-xmd
  (let ((key (ep-schema-sha-address schema)))
    (implies (and (a7-valid-schema schema) (not (mm-failp key))
                  (< 0 (len dst)) (< (len dst) 256))
             (and (not (equal key (ep-xmd-b0-input msg dst)))
                  (not (equal key (ep-xmd-block-input seed round dst))))))
  :rule-classes nil
  :hints (("Goal" :use (ep-registered-schema-address-ends ep-xmd-b0-input-is-zero-prefixed
                        ep-nonempty-dst-last-octet)
                  :in-theory (theory 'ground-zero))))

(defthm ep-registered-schema-outside-other-transcripts
  (implies (and (not (mm-failp (ep-schema-sha-address schema)))
                (not (equal (true-list-fix dst) *a7-dst-schema*)))
           (not (equal (ep-schema-sha-address schema) (a7-tr dst fields))))
  :rule-classes nil
  :hints (("Goal" :use (:instance ev-tr-normal-injective
                          (d1 *a7-dst-schema*) (d2 dst) (f2 fields)
                          (f1 (list (list (mm-ascii "schema") (a7-encode-schema schema)))))
                  :in-theory (union-theories (theory 'ground-zero)
                               '(ep-schema-sha-address (:executable-counterpart true-list-fix))))))
