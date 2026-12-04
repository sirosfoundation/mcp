; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-public-envelope")

;; The registered credential determines the issuer, disclosure indices and
;; exact BBS challenge address. Keep the arguments to both final checks.
(defun ep-prepare-public-bbs-operands (sha issuers request presentation p)
  (let* ((parsed (a7-parse-presentation presentation issuers request))
         (k (a7-pe-credential (nth p (a7-req-plugins request))))
         (ip (nth k issuers))
         (pk (a7-ip-pk ip))
         (pc (nth k (nth 0 parsed)))
         (schema (a7-ip-schema ip))
         (proof (a7-pc-bbs-proof pc))
         (guards (ep-provisioned-cd7-guards sha pk proof (a7-credential-header ip)
                   (a7-presentation-header request) (a7-pc-disclosed pc)
                   (a7-pc-commitments pc) (a7-schema-message-types schema)
                   (a7-disclosure-states request k schema)))
         (address (ep-selected-provisioned-challenge-payload sha issuers request presentation p)))
    (list guards (octets-to-proof proof) (mm-octets-to-pubkey pk) address
          (ep-read-only-xmd-word sha address (cd7-proof-dst *mm-api-id*) *mm-r*))))

(defun ep-check-public-bbs-operands (bbs)
  (let ((pr (nth 1 bbs)))
    (and (nth 0 bbs)
         (cd7-pairing-ok (nth 0 pr) (nth 1 pr) (nth 2 bbs))
         (equal (nth 4 bbs) (nth 10 pr)))))

(defthm ep-checked-public-bbs-operands
  (equal (ep-check-public-bbs-operands (ep-prepare-public-bbs-operands sha issuers request presentation p))
         (ep-provisioned-socket-bbs-check sha issuers request presentation p))
  :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
            '(ep-check-public-bbs-operands ep-prepare-public-bbs-operands ep-provisioned-socket-bbs-check)))))

;; Return the exact envelope, registered commitment view, limb width and
;; public device operands before evaluating any of the four device equations.
(defun ep-prepare-public-device-operands (sha shake issuers request presentation p)
  (acl2::b* ((pes (a7-req-plugins request))
             ((unless (and (natp p) (< p (len pes)))) :invalid)
             (pe (nth p pes))
             ((unless (equal (a7-pe-plugin-id pe) *a7-plugin-id-device-binding*)) :invalid)
             (parsed (a7-parse-presentation presentation issuers request))
             ((when (eq parsed :invalid)) :invalid)
             (statements (ep-public-verifier-statements sha issuers request parsed))
             ((when (mm-failp statements)) statements)
             (env (nth 0 statements))
             (view (nth p (nth 1 statements)))
             (params (a7-pe-params pe))
             (bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params))
             ((unless (and (not (eq bits :invalid))
                           (equal (len (a7-cv-commitments view)) (* 2 (ep-limbs-per-coordinate bits)))))
              :invalid)
             (inputs (ep-read-only-prepare-device sha shake
                       (a7-env-context (a7-req-nonce request) env p)
                       view params (nth p (nth 1 parsed)) bits)))
    (list env view bits inputs)))

(defun ep-check-public-device-operands (device)
  (if (mm-failp device) device
    (let* ((inputs (nth 3 device))
           (checked (ep-device-equations-at-inputs inputs (nth 1 device) (nth 2 device))))
      (if (eq checked :valid) (list (nth 2 inputs)) checked))))

(defthm ep-checked-public-device-operands
  (equal (ep-check-public-device-operands
           (ep-prepare-public-device-operands sha shake issuers request presentation p))
         (ep-public-envelope-device-target sha shake issuers request presentation p))
  :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
            '(ep-check-public-device-operands ep-prepare-public-device-operands
              ep-public-envelope-device-target mm-failp)))))

(defun ep-prepare-public-selected-operands (sha shake issuers request presentation p)
  (if (equal (a7-validate-request request issuers) :valid)
      (list (ep-prepare-public-bbs-operands sha issuers request presentation p)
            (ep-prepare-public-device-operands sha shake issuers request presentation p))
    :invalid))

;; This phase has no access to the request, presentation or oracle tables.
(defun ep-check-public-selected-operands (operands)
  (if (and (not (mm-failp operands)) (ep-check-public-bbs-operands (car operands)))
      (ep-check-public-device-operands (cadr operands))
    :invalid))

(defthm ep-public-selected-prepare-then-check
  (equal (ep-check-public-selected-operands
           (ep-prepare-public-selected-operands sha shake issuers request presentation p))
         (ep-public-envelope-selected-target sha shake issuers request presentation p))
  :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
            '(ep-check-public-selected-operands ep-prepare-public-selected-operands
              ep-public-envelope-selected-target ep-checked-public-bbs-operands
              ep-checked-public-device-operands mm-failp)))))

(defthm ep-checked-public-operands-of-full-acceptance
  (let* ((pes (a7-req-plugins request))
         (parsed (a7-parse-presentation presentation issuers request))
         (inputs (ep-retained-device-inputs issuers request parsed p)))
    (implies (and (not (mm-failp (ep-verify-presentation registry issuers request presentation)))
                  (natp p) (< p (len pes))
                  (equal (a7-pe-plugin-id (nth p pes)) *a7-plugin-id-device-binding*)
                  (ep-credential-map-rows-agree sha 0 issuers (nth 0 parsed) request)
                  (ep-selected-setup-agrees sha issuers request presentation p)
                  (ep-original-socket-bbs-read-agrees sha issuers request presentation p)
                  (ep-original-socket-device-read-agrees sha shake issuers request presentation p))
             (equal (ep-check-public-selected-operands
                      (ep-prepare-public-selected-operands sha shake issuers request presentation p))
                    (list (nth 2 inputs)))))
  :rule-classes nil
  :hints (("Goal" :use (ep-public-envelope-selected-target-of-full-acceptance)
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(ep-public-selected-prepare-then-check)))))
