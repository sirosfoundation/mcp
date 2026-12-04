; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-read-only-equations")

;; All three addresses are those reached by one concrete XMD expansion.
(defun ep-three-sha-agree (sha msg dst)
  (let ((calls (ep-xmd-48-sha256-inputs msg dst)))
    (and (ep-read-only-sha-agrees sha (nth 0 calls))
         (ep-read-only-sha-agrees sha (nth 1 calls))
         (ep-read-only-sha-agrees sha (nth 2 calls)))))

(local
 (defthm ep-read-only-domain-scalar
   (let* ((dst (mm-h2s-dst *mm-api-id*))
          (calls (ep-xmd-48-sha256-inputs msg dst)))
     (implies (and (ep-read-only-sha-agrees sha (nth 0 calls))
                   (ep-read-only-sha-agrees sha (nth 1 calls))
                   (ep-read-only-sha-agrees sha (nth 2 calls)))
              (equal (ep-read-only-xmd-word sha msg dst *mm-r*)
                     (mm-hash-to-scalar msg dst))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance ep-read-only-xmd-word-agrees (dst (mm-h2s-dst *mm-api-id*))
                              (modulus *mm-r*))
                  (:instance ep-xmd-48-via-sha256-inputs (dst (mm-h2s-dst *mm-api-id*))))
            :in-theory (e/d (mm-hash-to-scalar ep-reduce-word mm-failp)
                            (mm-expand-message-xmd ep-xmd-48-sha256-inputs a7-sha256
                             ep-read-only-sha-agrees mm-os2ip mod take))))))

(local
 (defthm ep-read-only-message-scalar
   (let* ((dst (mm-map-dst *mm-api-id*))
          (calls (ep-xmd-48-sha256-inputs msg dst)))
     (implies (and (ep-read-only-sha-agrees sha (nth 0 calls))
                   (ep-read-only-sha-agrees sha (nth 1 calls))
                   (ep-read-only-sha-agrees sha (nth 2 calls)))
              (equal (ep-read-only-xmd-word sha msg dst *mm-r*)
                     (mm-hash-to-scalar msg dst))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance ep-read-only-xmd-word-agrees (dst (mm-map-dst *mm-api-id*))
                              (modulus *mm-r*))
                  (:instance ep-xmd-48-via-sha256-inputs (dst (mm-map-dst *mm-api-id*))))
            :in-theory (e/d (mm-hash-to-scalar ep-reduce-word mm-failp)
                            (mm-expand-message-xmd ep-xmd-48-sha256-inputs a7-sha256
                             ep-read-only-sha-agrees mm-os2ip mod take))))))

;; The issuer input reproduces the error exits of mm-calculate-domain.
(defun ep-domain-preimage (pk q1 hs header)
  (if (or (> (len hs) (- (expt 2 64) 1)) (> (len header) (- (expt 2 64) 1)))
      :abort
    (let ((ser (mm-serialize (append (list (cons :uint (len hs)) (cons :g1 q1))
                                     (mm-g1-fields hs)))))
      (if (eq ser :invalid) :invalid
        (list (append pk (append ser *mm-api-id*) (mm-i2osp (len header) 8) header))))))

(defun ep-provision-domain (sha pk q1 hs header)
  (let ((msg (ep-domain-preimage pk q1 hs header)))
    (if (mm-failp msg) msg
      (ep-read-only-xmd-word sha (car msg) (mm-h2s-dst *mm-api-id*) *mm-r*))))

(defthm ep-provision-domain-at-source
  (implies (ep-three-sha-agree sha (car (ep-domain-preimage pk q1 hs header)) (mm-h2s-dst *mm-api-id*))
           (equal (ep-provision-domain sha pk q1 hs header)
                  (mm-calculate-domain pk q1 hs header *mm-api-id*)))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ep-read-only-domain-scalar (msg (car (ep-domain-preimage pk q1 hs header)))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(ep-three-sha-agree ep-domain-preimage ep-provision-domain
                                        mm-calculate-domain mm-failp car-cons (:executable-counterpart equal))))))

(defun ep-read-messages-loop (sha messages types)
  (if (endp messages)
      nil
    (let ((msg (car messages))
          (ty (car types)))
      (cond ((and (eq ty :octets) (mm-octetsp msg))
             (let ((s (ep-read-only-xmd-word sha msg (mm-map-dst *mm-api-id*) *mm-r*)))
               (if (mm-failp s)
                   s
                 (let ((rest (ep-read-messages-loop sha (cdr messages) (cdr types))))
                   (if (mm-failp rest) rest (cons s rest))))))
            ((and (eq ty :scalar) (mm-canonical-scalar msg))
             (let ((rest (ep-read-messages-loop sha (cdr messages) (cdr types))))
               (if (mm-failp rest) rest (cons msg rest))))
            (t :invalid)))))

(defun ep-map-reads-agree (sha messages types)
  (if (endp messages) t
    (and (or (not (eq (car types) :octets))
             (ep-three-sha-agree sha (car messages) (mm-map-dst *mm-api-id*)))
         (ep-map-reads-agree sha (cdr messages) (cdr types)))))

(local (defthm ep-mapped-hash-not-invalid
  (not (equal (mm-hash-to-scalar msg (mm-map-dst *mm-api-id*)) :invalid))
  :hints (("Goal" :in-theory (e/d (mm-hash-to-scalar) (mm-expand-message-xmd mm-os2ip mod))))))

(defthm ep-read-messages-loop-at-source
  (implies (ep-map-reads-agree sha messages types)
           (equal (ep-read-messages-loop sha messages types)
                  (mm-messages-to-scalars-loop messages types (mm-map-dst *mm-api-id*))))
  :hints (("Goal" :induct (ep-map-reads-agree sha messages types)
           :in-theory (union-theories (theory 'minimal-theory)
                      '(ep-map-reads-agree ep-read-messages-loop mm-messages-to-scalars-loop
                        ep-three-sha-agree ep-mapped-hash-not-invalid mm-failp)))
          (and stable-under-simplificationp
               '(:use ((:instance ep-read-only-message-scalar (msg (car messages))))))))

(defun ep-provision-scalars (sha messages message-types)
  (let ((l (len messages)))
    (cond ((> l *mm-max-l*) :abort)
          ((or (not (equal (len message-types) l))
               (not (mm-valid-message-types message-types)))
           :invalid)
          (t (ep-read-messages-loop sha messages message-types)))))

(defthm ep-provision-scalars-at-source
  (implies (ep-map-reads-agree sha messages types)
           (equal (ep-provision-scalars sha messages types)
                  (mm-messages-to-scalars messages types *mm-api-id*)))
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
     '(ep-provision-scalars mm-messages-to-scalars ep-read-messages-loop-at-source)))))


;; Setup point generation and point serialization retain the source group
;; interpretation. Scalar hashes in the selected credential share one table.
(defun ep-cd7-setup-agrees (sha pk header messages types disclosures)
  (let* ((l (len disclosures))
         (idx (car (mm-disclosure-indexes disclosures l)))
         (gens (mm-create-generators (+ l 1) *mm-api-id*))
         (input (ep-domain-preimage pk (nth 0 gens) (mm-slice gens 1 l) header)))
    (and (ep-three-sha-agree sha (car input) (mm-h2s-dst *mm-api-id*))
         (ep-map-reads-agree sha messages (mm-select types idx)))))

(defun ep-provisioned-cd7-preimage (sha pk proof header ph disclosed-messages commitments
                                           message-types message-disclosures)
  (let* ((l (len message-disclosures))
         (indexes (mm-disclosure-indexes message-disclosures l))
         (disclosed-indexes (car indexes))
         (commitment-indexes (cadr indexes))
         (disclosed-scalars (ep-provision-scalars sha disclosed-messages
                                                    (mm-select message-types disclosed-indexes)))
         (proof-result (octets-to-proof proof))
         (generators (mm-create-generators (+ l 1) *mm-api-id*))
         (q1 (nth 0 generators))
         (msg-generators (mm-slice generators 1 l))
         (domain (ep-provision-domain sha pk q1 msg-generators header))
         (commitment-gens (mm-commitment-generators *mm-api-id*))
         (rec (cd7-recompute (mm-g1-p1) q1 msg-generators
                             (nth 0 commitment-gens) (nth 1 commitment-gens)
                             domain disclosed-scalars disclosed-indexes commitment-indexes proof-result)))
    (proof-challenge-octets
     (list (nth 0 proof-result) (nth 1 proof-result) (nth 2 proof-result)
           (nth 0 rec) (nth 1 rec) domain (nth 2 rec))
     disclosed-scalars disclosed-indexes commitments commitment-indexes ph)))

(defthm ep-provisioned-cd7-preimage-at-source
  (implies (ep-cd7-setup-agrees sha pk header messages types disclosures)
    (equal (ep-provisioned-cd7-preimage sha pk proof header ph messages commitments types disclosures)
           (ep-cd7-proof-challenge-preimage pk proof header ph messages commitments types disclosures)))
  :hints (("Goal"
    :use ((:instance ep-provision-domain-at-source
            (q1 (nth 0 (mm-create-generators (+ (len disclosures) 1) *mm-api-id*)))
            (hs (mm-slice (mm-create-generators (+ (len disclosures) 1) *mm-api-id*) 1 (len disclosures)))))
    :in-theory (union-theories (theory 'minimal-theory)
      '(ep-cd7-setup-agrees ep-provisioned-cd7-preimage ep-cd7-proof-challenge-preimage ep-provision-scalars-at-source)))))

(defun ep-provisioned-cd7-guards (sha pk proof header ph disclosed-messages commitments message-types
                             message-disclosures)
  (let* ((l (len message-disclosures))
         (indexes (mm-disclosure-indexes message-disclosures l))
         (disclosed-indexes (car indexes))
         (commitment-indexes (cadr indexes))
         (r (len disclosed-indexes))
         (n (len commitment-indexes))
         (disclosed-scalars (ep-provision-scalars sha disclosed-messages
                                                    (mm-select message-types disclosed-indexes)))
         (proof-result (octets-to-proof proof)))
    (and
     ;; A.5.5.5, "// Input Validation"
     (equal (len message-types) l)
     (mm-valid-message-types message-types)
     (not (eq indexes :invalid))
     (equal (len disclosed-messages) r)
     (equal (len commitments) n)
     (not (mm-failp disclosed-scalars))
     ;; A.5.5.5, "// Proof Parsing"
     (not (eq proof-result :invalid))
     (equal (len (nth 6 proof-result)) (- l r))
     (equal (nth 7 proof-result) n)
     (equal (nth 8 proof-result) commitments)
     ;; A.5.5.5, "// Proof Verification": create_generators(L + 1, api_id)
     (not (mm-failp (mm-create-generators (+ l 1) *mm-api-id*)))
     ;; A.5.6.5: octets_to_pubkey(PK)
     (not (eq (mm-octets-to-pubkey pk) :invalid))
     ;; A.5.7.4 calculate_domain (A.6.2.3: ABORT if Length(header) > 2^64 - 1)
     (<= (len header) *u64-max*)
     ;; A.5.7.4: commitment_generators(api_id)
     (not (mm-failp (mm-commitment-generators *mm-api-id*)))
     ;; A.5.7.5: ABORT if Length(ph) > 2^64 - 1
     (<= (len ph) *u64-max*))))

(defthm ep-provisioned-cd7-guards-at-source
  (implies (ep-cd7-setup-agrees sha pk header messages types disclosures)
    (equal (ep-provisioned-cd7-guards sha pk proof header ph messages commitments types disclosures)
           (cd7-verify-checks pk proof header ph messages commitments types disclosures)))
  :hints (("Goal"
    :use ((:instance ep-provision-domain-at-source
            (q1 (nth 0 (mm-create-generators (+ (len disclosures) 1) *mm-api-id*)))
            (hs (mm-slice (mm-create-generators (+ (len disclosures) 1) *mm-api-id*) 1 (len disclosures)))))
    :in-theory (union-theories (theory 'minimal-theory)
      '(ep-cd7-setup-agrees ep-provisioned-cd7-guards cd7-verify-checks ep-provision-scalars-at-source)))))

(defun ep-selected-setup-agrees (sha issuers request presentation p)
  (let* ((parsed (a7-parse-presentation presentation issuers request))
         (k (a7-pe-credential (nth p (a7-req-plugins request))))
         (ip (nth k issuers))
         (pc (nth k (nth 0 parsed)))
         (schema (a7-ip-schema ip)))
    (ep-cd7-setup-agrees sha (a7-ip-pk ip) (a7-credential-header ip) (a7-pc-disclosed pc)
                         (a7-schema-message-types schema) (a7-disclosure-states request k schema))))

(defun ep-selected-provisioned-challenge-payload (sha issuers request presentation p)
  (let* ((parsed (a7-parse-presentation presentation issuers request))
         (k (a7-pe-credential (nth p (a7-req-plugins request))))
         (ip (nth k issuers))
         (pc (nth k (nth 0 parsed)))
         (schema (a7-ip-schema ip)))
    (ep-provisioned-cd7-preimage sha
     (a7-ip-pk ip) (a7-pc-bbs-proof pc) (a7-credential-header ip)
     (a7-presentation-header request) (a7-pc-disclosed pc) (a7-pc-commitments pc)
     (a7-schema-message-types schema) (a7-disclosure-states request k schema))))

(defthm ep-selected-provisioned-challenge-payload-at-source
  (implies (ep-selected-setup-agrees sha issuers request presentation p)
    (equal (ep-selected-provisioned-challenge-payload sha issuers request presentation p)
           (ep-socket-bbs-challenge-payload issuers request presentation p)))
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
    '(ep-selected-setup-agrees ep-selected-provisioned-challenge-payload
      ep-socket-bbs-challenge-payload ep-provisioned-cd7-preimage-at-source)))))

(defun ep-provisioned-socket-bbs-check (sha issuers request presentation p)
  (let* ((parsed (a7-parse-presentation presentation issuers request))
         (k (a7-pe-credential (nth p (a7-req-plugins request))))
         (ip (nth k issuers))
         (pk (a7-ip-pk ip))
         (pc (nth k (nth 0 parsed)))
         (schema (a7-ip-schema ip))
         (proof (a7-pc-bbs-proof pc))
         (pr (octets-to-proof proof)))
    (and (ep-provisioned-cd7-guards sha pk proof (a7-credential-header ip) (a7-presentation-header request)
                            (a7-pc-disclosed pc) (a7-pc-commitments pc)
                            (a7-schema-message-types schema) (a7-disclosure-states request k schema))
         (cd7-pairing-ok (nth 0 pr) (nth 1 pr) (mm-octets-to-pubkey pk))
         (equal (ep-read-only-xmd-word sha (ep-selected-provisioned-challenge-payload sha issuers request presentation p)
                                       (cd7-proof-dst *mm-api-id*) *mm-r*) (nth 10 pr)))))

(defthm ep-provisioned-socket-bbs-check-at-source
  (implies (ep-selected-setup-agrees sha issuers request presentation p)
    (equal (ep-provisioned-socket-bbs-check sha issuers request presentation p)
           (ep-read-only-socket-bbs-check sha issuers request presentation p)))
  :hints (("Goal" :use (ep-selected-provisioned-challenge-payload-at-source)
    :in-theory (union-theories (theory 'minimal-theory)
      '(ep-selected-setup-agrees ep-provisioned-socket-bbs-check ep-read-only-socket-bbs-check
        ep-read-only-socket-bbs-challenge ep-provisioned-cd7-guards-at-source)))))

(defun ep-provisioned-socket-target (sha shake issuers request presentation p)
  (if (and (equal (a7-validate-request request issuers) :valid)
           (ep-provisioned-socket-bbs-check sha issuers request presentation p))
      (ep-read-only-socket-device-target sha shake issuers request presentation p)
    :invalid))

(defthm ep-provisioned-socket-target-of-full-acceptance
  (let* ((pes (a7-req-plugins request))
         (inputs (ep-retained-device-inputs issuers request (a7-parse-presentation presentation issuers request) p)))
    (implies (and (not (mm-failp (ep-verify-presentation registry issuers request presentation)))
                  (natp p) (< p (len pes))
                  (equal (a7-pe-plugin-id (nth p pes)) *a7-plugin-id-device-binding*)
                  (ep-selected-setup-agrees sha issuers request presentation p)
                  (ep-original-socket-bbs-read-agrees sha issuers request presentation p)
                  (ep-original-socket-device-read-agrees sha shake issuers request presentation p))
             (equal (ep-provisioned-socket-target sha shake issuers request presentation p)
                    (list (nth 2 inputs)))))
  :rule-classes nil
  :hints (("Goal" :use (ep-read-only-socket-selected-target-of-full-acceptance)
           :in-theory (union-theories (theory 'minimal-theory)
             '(ep-provisioned-socket-target ep-read-only-socket-selected-target
               ep-provisioned-socket-bbs-check-at-source)))))
