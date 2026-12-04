; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-public-wire-framing")
(local (include-book "kestrel/lists-light/append" :dir :system))

;; The four vectors of the source CD-5 tuple in wire order. The three
;; non-message scalar responses precede m_hat. The challenge follows s_hat.
(defun ep-cd5-source-first (proof)
  (list (nth 0 proof) (nth 1 proof) (nth 2 proof)))

(defun ep-cd5-source-responses (proof)
  (list* (nth 3 proof) (nth 4 proof) (nth 5 proof) (nth 6 proof)))

(defun ep-cd5-source-openings (proof)
  (append (nth 9 proof) (list (nth 10 proof))))

(defun ep-cd5-source-frame (proof)
  (append (i2osp (nth 7 proof) 8)
          (serialize (typed :g1 (ep-cd5-source-first proof)))
          (serialize (typed :scalar (ep-cd5-source-responses proof)))
          (serialize (typed :g1 (nth 8 proof)))
          (serialize (typed :scalar (ep-cd5-source-openings proof)))))

(local
 (defthm ep-typed-of-append
   (equal (typed type (append left right))
          (append (typed type left) (typed type right)))
   :hints (("Goal" :induct (typed type left)
            :in-theory (union-theories (theory 'ground-zero) '(typed binary-append))))))

(local
 (defthm ep-proof-to-octets-of-source-fields
   (implies (valid-proof-tuple proof)
            (equal (ep-cd5-source-frame proof) (proof-to-octets proof)))
   :hints (("Goal" :in-theory (e/d (ep-cd5-source-frame ep-cd5-source-first ep-cd5-source-responses
                                   ep-cd5-source-openings proof-to-octets ep-typed-of-append
                                   valid-proof-tuple serialize-element valid-scalars in-g1)
                                  (octets-to-proof i2osp mm-i2osp nonidentity
                                   canonical-scalar disjoint nth))))))

(defun ep-cd5-positive-scalars-p (words)
  (if (endp words) (null words)
    (and (nonzero-scalar (car words))
         (ep-cd5-positive-scalars-p (cdr words)))))

(local
 (defthm ep-cd5-positive-scalars-from-valid
   (implies (and (valid-scalars words) (true-listp words) (not (member-equal 0 words)))
            (ep-cd5-positive-scalars-p words))
   :hints (("Goal" :induct (ep-cd5-positive-scalars-p words)
            :in-theory (union-theories (theory 'ground-zero)
                        '(ep-cd5-positive-scalars-p valid-scalars nonzero-scalar true-listp member-equal))))))

(local
 (defthm ep-cd5-disjoint-zero
   (equal (disjoint words '(0)) (not (member-equal 0 words)))
   :hints (("Goal" :induct (member-equal 0 words)
            :in-theory (enable disjoint intersectp-equal)))))

(local
 (defthm ep-cd5-source-fields-valid
   (implies (valid-proof-tuple proof)
            (and (in-g1 (ep-cd5-source-first proof)) (nonidentity (ep-cd5-source-first proof))
                 (in-g1 (nth 8 proof)) (nonidentity (nth 8 proof))
                 (ep-cd5-positive-scalars-p (ep-cd5-source-responses proof))
                 (ep-cd5-positive-scalars-p (ep-cd5-source-openings proof))))
   :hints (("Goal" :in-theory (e/d (valid-proof-tuple ep-cd5-source-first ep-cd5-source-responses
                                   ep-cd5-source-openings ep-cd5-disjoint-zero in-g1 nonidentity valid-scalars)
                                  (octets-to-proof proof-to-octets i2osp
                                   disjoint canonical-scalar nth))))))

;; A successful decoder ties the source's native operands to the original
;; bytes. The two scalar vectors already satisfy the nonzero wire policy.
(defthm ep-cd5-source-words-of-decode
  (let ((proof (octets-to-proof raw)))
    (implies (and (acl2::unsigned-byte-listp 8 raw) (not (equal proof :invalid)))
             (and (equal (ep-cd5-source-frame proof) raw)
                  (in-g1 (ep-cd5-source-first proof)) (nonidentity (ep-cd5-source-first proof))
                  (in-g1 (nth 8 proof)) (nonidentity (nth 8 proof))
                  (ep-cd5-positive-scalars-p (ep-cd5-source-responses proof))
                  (ep-cd5-positive-scalars-p (ep-cd5-source-openings proof)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance cd5-decode-valid (s raw))
                        (:instance cd5-encode-decode (s raw))
                        (:instance ep-cd5-source-fields-valid (proof (octets-to-proof raw)))
                        (:instance ep-proof-to-octets-of-source-fields (proof (octets-to-proof raw))))
           :in-theory (theory 'ground-zero))))

(local
 (defthm ep-wire-credential-proof-octets-at
   (implies (and (ep-wire-credentials-fit-p pcs) (natp k) (< k (len pcs)))
            (mm-octetsp (a7-pc-bbs-proof (nth k pcs))))
   :hints (("Goal" :induct (nth k pcs)
            :in-theory (union-theories (theory 'ground-zero)
                         '(ep-wire-credentials-fit-p a7-pc-bbs-proof natp nth len))))))

;; For each admitted source row the proof word premises come from the
;; actual parser and the full public acceptance at the original address.
(defthm ep-public-accepted-cd5-source-words
  (let* ((parsed (a7-parse-presentation presentation issuers request))
         (pcs (nth 0 parsed))
         (raw (a7-pc-bbs-proof (nth k pcs)))
         (proof (octets-to-proof raw)))
    (implies (and (mm-octetsp presentation)
                  (ep-public-presentation-accepts sha shake registry issuers request presentation)
                  (natp k) (< k (len issuers)))
             (and (not (equal proof :invalid))
                  (equal (ep-cd5-source-frame proof) raw)
                  (in-g1 (ep-cd5-source-first proof)) (nonidentity (ep-cd5-source-first proof))
                  (in-g1 (nth 8 proof)) (nonidentity (nth 8 proof))
                  (ep-cd5-positive-scalars-p (ep-cd5-source-responses proof))
                  (ep-cd5-positive-scalars-p (ep-cd5-source-openings proof)))))
  :rule-classes nil
  :hints (("Goal" :use
           (ep-public-accepted-presentation-wire-framing
            (:instance ep-envelope-credential-parts-of-presentation)
            (:instance ep-envelope-credential-parts-at (i k)
                       (configs (ep-envelope-credential-configs 0 issuers request))
                       (pcs (nth 0 (a7-parse-presentation presentation issuers request))))
            (:instance ep-wire-credential-proof-octets-at
                       (pcs (nth 0 (a7-parse-presentation presentation issuers request))))
            (:instance ep-cd5-source-words-of-decode
                       (raw (a7-pc-bbs-proof (nth k (nth 0 (a7-parse-presentation presentation issuers request)))))))
           :in-theory (union-theories (theory 'ground-zero)
                        '(ep-public-presentation-accepts ep-envelope-credential-configs-length
                          mm-octetsp)))))

(local
 (defthm ep-issuer-key-of-successful-public-decode
   (let ((key (mm-octets-to-pubkey pk)))
     (implies (not (equal key :invalid))
              (and (equal (len pk) 96)
                   (equal key (mm-octets-to-point-e2 pk))
                   (equal (mm-subgroup-check-g2 key) :valid)
                   (not (equal key (mm-g2-identity)))
                   (equal (mm-point-to-octets-e2 key) pk))))
   :rule-classes nil
   :hints (("Goal" :in-theory (union-theories (theory 'ground-zero) '(mm-octets-to-pubkey))))))

;; The admitted source row uses the actual fixed-suite generators and a
;; canonical subgroup public key. Distinctness and nonidentity of generators
;; follow from their successful registered generation.
(defthm ep-public-accepted-bbs-issuer-and-generators
  (let* ((ip (nth k issuers))
         (schema (a7-ip-schema ip))
         (l (len (a7-schema-message-types schema)))
         (pk (a7-ip-pk ip))
         (key (mm-octets-to-pubkey pk))
         (generators (mm-create-generators (+ l 1) *mm-api-id*))
         (pedersen (mm-commitment-generators *mm-api-id*)))
    (implies (and (ep-public-presentation-accepts sha shake registry issuers request presentation)
                  (natp k) (< k (len issuers)))
             (and (equal (len pk) 96)
                  (equal key (mm-octets-to-point-e2 pk))
                  (equal (mm-subgroup-check-g2 key) :valid)
                  (not (equal key (mm-g2-identity)))
                  (equal (mm-point-to-octets-e2 key) pk)
                  (mm-valid-generators generators l)
                  (mm-valid-generators pedersen 1))))
  :rule-classes nil
  :hints (("Goal" :use
           ((:instance ep-public-all-bbs-at (n (len issuers)) (ph (a7-presentation-header request))
                      (parsed (a7-parse-presentation presentation issuers request)))
            (:instance ep-issuer-key-of-successful-public-decode (pk (a7-ip-pk (nth k issuers))))
            (:instance cd7-create-generators-valid
                       (l (len (a7-schema-message-types (a7-ip-schema (nth k issuers)))))
                       (api-id *mm-api-id*))
            (:instance cd7-create-generators-valid
                       (l 1) (api-id (append (mm-ascii "COM_DIS_") *mm-api-id*))))
           :in-theory (union-theories (theory 'ground-zero)
                        '(ep-public-presentation-accepts ep-public-bbs-at ep-provisioned-cd7-guards
                          mm-commitment-generators natp (:type-prescription len))))))
