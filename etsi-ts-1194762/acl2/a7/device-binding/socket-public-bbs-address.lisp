; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-public-verifier-loop")
(local (include-book "kestrel/arithmetic-light/mod" :dir :system))

;; A table observation is a word modulo r whenever its three SHA reads succeed.
;; A partial trace missing a domain answer need not have this property.
(local
 (defthm ep-read-xmd-canonical-on-success
   (let ((x (ep-read-only-xmd-word sha msg dst *mm-r*)))
     (implies (not (mm-failp x)) (mm-canonical-scalar x)))
   :hints (("Goal" :in-theory (e/d (ep-read-only-xmd-word ep-reduce-word mm-canonical-scalar mm-failp)
                                      (ep-read-only-xmd-48 mm-os2ip))))))

(local
 (defthm ep-read-messages-public-shape
   (let ((out (ep-read-messages-loop sha messages types)))
     (implies (not (mm-failp out))
              (and (true-listp out) (equal (len out) (len messages))
                   (mm-valid-scalars out))))
   :hints (("Goal" :induct (ep-read-messages-loop sha messages types)
            :in-theory (e/d (ep-read-messages-loop mm-valid-scalars mm-failp)
                            (mm-canonical-scalar ep-read-only-xmd-word mm-map-dst mm-octetsp))))))

(defthm ep-provision-scalars-public-shape
  (let ((out (ep-provision-scalars sha messages types)))
    (implies (not (mm-failp out))
             (and (true-listp out) (equal (len out) (len messages))
                  (mm-valid-scalars out))))
  :hints (("Goal" :in-theory (e/d (ep-provision-scalars mm-failp)
                                      (ep-read-messages-loop mm-valid-scalars)))))

(defthm ep-provision-domain-canonical-on-success
  (let ((domain (ep-provision-domain sha pk q1 hs header)))
    (implies (not (mm-failp domain)) (mm-canonical-scalar domain)))
  :hints (("Goal" :in-theory (e/d (ep-provision-domain mm-failp)
                                      (ep-domain-preimage ep-read-only-xmd-word mm-canonical-scalar)))))

;; Spell out the operands of the real source call. Expansion of this
;; macro uses exactly the registered key, mapped disclosures and decoded
;; proof passed to ep-provisioned-cd7-preimage.
(defmacro ep-bbs-wire-terms (body)
   `(let* ((l (len message-disclosures))
           (indexes (mm-disclosure-indexes message-disclosures l))
           (di (car indexes)) (ci (cadr indexes))
           (ms (ep-provision-scalars sha disclosed-messages (mm-select message-types di)))
           (pr (octets-to-proof proof))
           (gs (mm-create-generators (+ 1 l) *mm-api-id*))
           (q1 (nth 0 gs)) (hs (mm-slice gs 1 l))
           (domain (ep-provision-domain sha pk q1 hs header))
           (cg (mm-commitment-generators *mm-api-id*))
           (rec (cd7-recompute (mm-g1-p1) q1 hs (nth 0 cg) (nth 1 cg) domain ms di ci pr))
           (init (list (nth 0 pr) (nth 1 pr) (nth 2 pr) (nth 0 rec) (nth 1 rec) domain (nth 2 rec))))
      (declare (ignorable di ci ms pr q1 hs domain rec init))
      ,body))

(defthm ep-provisioned-wire-challenge-decode
  (ep-bbs-wire-terms
   (let ((address (ep-provisioned-cd7-preimage sha pk proof header ph disclosed-messages
                                                commitments message-types message-disclosures)))
     (implies
      (and (ep-provisioned-cd7-guards sha pk proof header ph disclosed-messages commitments
                                      message-types message-disclosures)
           (acl2::unsigned-byte-listp 8 ph)
           (not (mm-failp domain)))
      (and (acl2::unsigned-byte-listp 8 address)
           (equal (decode-challenge-octets address) (list init ms di commitments ci ph))))))
  :rule-classes nil
  :hints (("Goal" :do-not-induct t
           :use ((:instance mm-disclosure-indexes-valid (l (len message-disclosures)))
                 (:instance mm-disclosure-indexes-bound (l (len message-disclosures)))
                 (:instance cd5-decode-valid (s proof))
                 (:instance ep-provision-scalars-public-shape (messages disclosed-messages)
                            (types (ep-bbs-wire-terms (mm-select message-types di))))
                 (:instance cd7-proof-challenge-octets-ok (l (len message-disclosures))
                            (disclosed-messages (ep-bbs-wire-terms ms))
                            (disclosed-indexes (ep-bbs-wire-terms di)) (commitment-indexes (ep-bbs-wire-terms ci))
                            (a-bar (nth 0 (octets-to-proof proof))) (b-bar (nth 1 (octets-to-proof proof)))
                            (d (nth 2 (octets-to-proof proof))) (t1 (ep-bbs-wire-terms (nth 0 rec)))
                            (t2 (ep-bbs-wire-terms (nth 1 rec))) (c-tildes (ep-bbs-wire-terms (nth 2 rec)))
                            (domain (ep-bbs-wire-terms domain)))
                 (:instance challenge-octets-parts-valid (init-res (ep-bbs-wire-terms init))
                            (disclosed-messages (ep-bbs-wire-terms ms))
                            (disclosed-indexes (ep-bbs-wire-terms di)) (commitment-indexes (ep-bbs-wire-terms ci)))
                 (:instance cd6-decode-challenge-octets (init-res (ep-bbs-wire-terms init))
                            (disclosed-messages (ep-bbs-wire-terms ms))
                            (disclosed-indexes (ep-bbs-wire-terms di)) (commitment-indexes (ep-bbs-wire-terms ci))))
           :in-theory (e/d (ep-provisioned-cd7-guards ep-provisioned-cd7-preimage)
                           (mm-disclosure-indexes ep-provision-scalars octets-to-proof mm-octets-to-pubkey
                            mm-create-generators mm-commitment-generators (:e mm-commitment-generators)
                            (:e mm-create-generators) ep-provision-domain cd7-recompute proof-challenge-octets
                            valid-proof-tuple mm-valid-generators mm-disclosure-indexes-valid mm-valid-indexes
                            mm-valid-message-vector mm-slice cd5-decode-count mm-1-octets-to-pubkey-extra-rejections
                            cd5-decode-valid challenge-octets-parts-valid decode-challenge-octets)))))

(defmacro ep-bbs-wire-at-selected (body)
  `(let* ((entry (nth p (a7-req-plugins request)))
          (k (a7-pe-credential entry))
          (ip (nth k issuers)) (pk (a7-ip-pk ip)) (schema (a7-ip-schema ip))
          (parsed (a7-parse-presentation presentation issuers request))
          (pc (nth k (nth 0 parsed)))
          (proof (a7-pc-bbs-proof pc)) (header (a7-credential-header ip))
          (ph (a7-presentation-header request)) (disclosed-messages (a7-pc-disclosed pc))
          (commitments (a7-pc-commitments pc)) (message-types (a7-schema-message-types schema))
          (message-disclosures (a7-disclosure-states request k schema)))
     (declare (ignorable entry k pk schema proof header ph disclosed-messages commitments
                         message-types message-disclosures))
     ,body))

;; The only extra table requirement is that the registered domain read has
;; returned. Its contents can be arbitrary. The presentation header is an
;; octet string as required by the source interface.
(defthm ep-accepted-public-bbs-address-readback
  (ep-bbs-wire-at-selected
   (ep-bbs-wire-terms
    (let* ((bbs (ep-prepare-public-bbs-operands sha issuers request presentation p))
           (address (nth 3 bbs)))
      (implies (and (ep-public-presentation-accepts sha shake registry issuers request presentation)
                    (natp p) (< p (len (a7-req-plugins request)))
                    (natp k) (< k (len issuers))
                    (equal (a7-pe-plugin-id entry) *a7-plugin-id-device-binding*)
                    (acl2::unsigned-byte-listp 8 ph) (not (mm-failp domain)))
               (and (acl2::unsigned-byte-listp 8 address)
                    (equal (decode-challenge-octets address) (list init ms di commitments ci ph))
                    (cd7-pairing-ok (nth 0 pr) (nth 1 pr) (mm-octets-to-pubkey pk))
                    (equal (ep-read-only-xmd-word sha address (cd7-proof-dst *mm-api-id*) *mm-r*)
                           (nth 10 pr)))))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-public-full-acceptance-selected-operands
                 (:instance ep-provisioned-wire-challenge-decode
                            (pk (ep-bbs-wire-at-selected pk)) (proof (ep-bbs-wire-at-selected proof))
                            (header (ep-bbs-wire-at-selected header)) (ph (a7-presentation-header request))
                            (disclosed-messages (ep-bbs-wire-at-selected disclosed-messages))
                            (commitments (ep-bbs-wire-at-selected commitments))
                            (message-types (ep-bbs-wire-at-selected message-types))
                            (message-disclosures (ep-bbs-wire-at-selected message-disclosures))))
           :in-theory (union-theories (theory 'ground-zero)
                       '(ep-check-public-bbs-operands ep-prepare-public-bbs-operands
                         ep-selected-provisioned-challenge-payload)))))

;; Presence is tested on this table's own replies, including the third
;; address computed from b0 and b1. No reply is compared with SHA-256.
(defun ep-public-xmd-three-replies (sha msg dst)
  (let ((b0 (ep-read-only-sha256 sha (ep-xmd-b0-input msg dst))))
    (and (mm-octetsp b0) (equal (len b0) 32)
         (let ((b1 (ep-read-only-sha256 sha (ep-xmd-block-input b0 1 dst))))
           (and (mm-octetsp b1) (equal (len b1) 32)
                (let ((b2 (ep-read-only-sha256 sha
                            (ep-xmd-block-input (mm-strxor b0 b1) 2 dst))))
                  (and (mm-octetsp b2) (equal (len b2) 32))))))))

(defthm ep-read-only-xmd-has-word
  (implies (and (ep-public-xmd-three-replies sha msg dst) (<= (len dst) 255))
           (not (mm-failp (ep-read-only-xmd-word sha msg dst *mm-r*))))
  :hints (("Goal" :in-theory (e/d (ep-public-xmd-three-replies ep-read-only-xmd-word
                      ep-read-only-xmd-48 ep-reduce-word mm-failp)
                     (ep-read-only-sha256 ep-xmd-b0-input ep-xmd-block-input mm-os2ip
                      mm-strxor mm-octetsp mod)))))

(local
 (defthm ep-domain-input-failure-propagates
   (implies (mm-failp (ep-domain-preimage pk q1 hs header))
            (mm-failp (mm-calculate-domain pk q1 hs header *mm-api-id*)))
   :hints (("Goal" :in-theory (e/d (ep-domain-preimage mm-calculate-domain mm-failp)
                   (mm-serialize mm-i2osp mm-g1-fields mm-hash-to-scalar))))))

(defthm ep-public-domain-defined-on-table
  (let ((address (ep-domain-preimage pk q1 hs header)))
    (implies (and (mm-g1p q1) (mm-in-g1 hs) (<= (len hs) *mm-max-l*)
                  (<= (len header) *u64-max*)
                  (ep-public-xmd-three-replies sha (car address) (mm-h2s-dst *mm-api-id*)))
             (not (mm-failp (ep-provision-domain sha pk q1 hs header)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance cd7-calculate-domain-profile (h-points hs))
                        (:instance ep-domain-input-failure-propagates)
                        (:instance ep-read-only-xmd-has-word (msg (car (ep-domain-preimage pk q1 hs header)))
                                   (dst (mm-h2s-dst *mm-api-id*))))
                  :in-theory (union-theories (theory 'ground-zero)
                              '(ep-provision-domain)))))

(local
 (defthm ep-registered-guards-domain-on-three-reads
   (ep-bbs-wire-terms
     (implies (and (ep-provisioned-cd7-guards sha pk proof header ph disclosed-messages commitments
                                               message-types message-disclosures)
                   (ep-public-xmd-three-replies sha (car (ep-domain-preimage pk q1 hs header))
                                                (mm-h2s-dst *mm-api-id*)))
              (not (mm-failp domain))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance cd7-create-generators-valid
                             (l (len message-disclosures)) (api-id *mm-api-id*))
                  (:instance ep-public-domain-defined-on-table
                             (q1 (ep-bbs-wire-terms q1)) (hs (ep-bbs-wire-terms hs)))
                  (:instance mm-valid-generators-car (generators (ep-bbs-wire-terms gs))
                               (l (len message-disclosures)))
                  (:instance mm-valid-generators-msg-generators (generators (ep-bbs-wire-terms gs))
                               (l (len message-disclosures)))
                  (:instance cd7-valid-generators-bound (generators (ep-bbs-wire-terms gs))
                               (l (len message-disclosures))))
            :in-theory (union-theories (theory 'ground-zero)
                        '(ep-provisioned-cd7-guards mm-slice-1 acl2::len-of-take natp
                          (:type-prescription len) nfix nth))))))


(defthm ep-accepted-public-bbs-address-on-three-domain-reads
  (ep-bbs-wire-at-selected
   (ep-bbs-wire-terms
    (let ((address (nth 3 (ep-prepare-public-bbs-operands sha issuers request presentation p))))
      (implies (and (ep-public-presentation-accepts sha shake registry issuers request presentation)
                    (natp p) (< p (len (a7-req-plugins request)))
                    (natp k) (< k (len issuers))
                    (equal (a7-pe-plugin-id entry) *a7-plugin-id-device-binding*)
                    (acl2::unsigned-byte-listp 8 ph)
                    (ep-public-xmd-three-replies sha (car (ep-domain-preimage pk q1 hs header))
                                                 (mm-h2s-dst *mm-api-id*)))
               (and (acl2::unsigned-byte-listp 8 address)
                    (equal (decode-challenge-octets address) (list init ms di commitments ci ph))
                    (cd7-pairing-ok (nth 0 pr) (nth 1 pr) (mm-octets-to-pubkey pk))
                    (equal (ep-read-only-xmd-word sha address (cd7-proof-dst *mm-api-id*) *mm-r*)
                           (nth 10 pr)))))))
  :rule-classes nil
  :hints (("Goal" :use (ep-public-full-acceptance-selected-operands
                        ep-accepted-public-bbs-address-readback
                        (:instance ep-registered-guards-domain-on-three-reads
                            (pk (ep-bbs-wire-at-selected pk)) (proof (ep-bbs-wire-at-selected proof))
                            (header (ep-bbs-wire-at-selected header)) (ph (a7-presentation-header request))
                            (disclosed-messages (ep-bbs-wire-at-selected disclosed-messages))
                            (commitments (ep-bbs-wire-at-selected commitments))
                            (message-types (ep-bbs-wire-at-selected message-types))
                            (message-disclosures (ep-bbs-wire-at-selected message-disclosures))))
           :in-theory (union-theories (theory 'ground-zero)
                       '(ep-check-public-bbs-operands ep-prepare-public-bbs-operands)))))
