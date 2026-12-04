; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "socket-device-read-only")

;; Run the four source verifier checks over the supplied public inputs.
(defun ep-device-equations-at-inputs (inputs view bits)
  (if (mm-failp inputs)
      inputs
    (acl2::b* ((pr (nth 0 inputs))
               (decoded (nth 1 inputs))
               (h-point (nth 5 inputs))
               (challenges (nth 7 inputs))
               (c-q (ep-fold-tom-commitments (ep-pr-t pr) bits))
               (c-w (take 2 (ep-pr-link pr)))
               (c-h (ep-commit-point h-point '(0 0)))
               ((unless (eq (ep-pa-verify (append c-q c-h c-w) (nthcdr 2 (ep-pr-link pr))
                                          (nth 2 challenges) (ep-pr-link-z pr))
                            :valid))
                :invalid)
               ((unless (eq (ep-verify-transfer-entries 0 (ep-pr-entries pr) (nth 0 challenges)
                                                        (a7-cv-commitments view) (ep-pr-t pr)
                                                        (nth 2 decoded) bits (nth 3 decoded) (nth 4 decoded))
                            :valid))
                :invalid)
               ((unless (eq (ep-on-curve-verify c-q (ep-pr-oc-first pr) (nth 1 challenges)
                                               (ep-pr-oc-z pr)) :valid))
                :invalid))
      (ep-verify-sm-rounds (ep-pr-k pr) c-w (ep-pr-sm pr) (nth 3 challenges) (nth 4 challenges)))))

(local
 (defthm ep-device-equations-exact
   (equal (ep-device-equations-at-inputs (ep-device-proof-inputs ec view params proof bits) view bits)
          (ep-device-proof-body ec view params proof bits))
   :hints (("Goal"
            :in-theory (union-theories (theory 'minimal-theory)
                                      '(ep-device-equations-at-inputs ep-device-proof-body))))))

;; Use only the selected proof, original device message, and read-only
;; public replies to prepare the inputs consumed by the device equations.
(defun ep-read-only-device-inputs (sha shake msg pr decoded bits)
  (acl2::b* ((obs (ep-read-only-device-observation sha shake (ep-logical-device-address msg pr)))
             ((when (mm-failp obs)) obs)
             (h-msg (nth 1 obs))
             ((when (equal h-msg 0)) :invalid)
             (sig-r (mod (car (ep-pr-k pr)) *ep-p256-n*))
             ((when (equal sig-r 0)) :invalid)
             (h-point (ep-p256-scale *ep-p256-generator*
                                    (mod (* h-msg (pfield::inv sig-r *ep-p256-n*)) *ep-p256-n*)))
             (root (nth 2 obs))
             (count (* 2 (ep-limbs-per-coordinate bits) (nth 2 decoded)))
             (challenges (ep-read-only-ecdsa-pop-challenges sha shake root count (nth 3 decoded) (nth 1 decoded)))
             ((when (mm-failp challenges)) challenges))
    (list pr decoded msg h-msg sig-r h-point root challenges)))

(defun ep-read-only-prepare-device (sha shake ec view params proof bits)
  (acl2::b* ((decoded (ep-decode-params params))
             ((when (eq decoded :invalid)) :invalid)
             ((unless (equal (nth 0 decoded) 1)) :invalid)
             (pr (ep-parse-ecdsa-pop-proof proof bits (nth 2 decoded) (nth 3 decoded) (nth 4 decoded)))
             ((when (eq pr :invalid)) :invalid)
             (msg (ep-device-message-from-proof ec view params pr)))
    (ep-read-only-device-inputs sha shake msg pr decoded bits)))

(defun ep-read-only-device-proof-body (sha shake ec view params proof bits)
  (ep-device-equations-at-inputs (ep-read-only-prepare-device sha shake ec view params proof bits) view bits))

(local
 (defthm ep-device-proof-inputs-complete-tuple
   (let ((inputs (ep-device-proof-inputs ec view params proof bits)))
     (implies (not (mm-failp inputs))
              (equal (list (nth 0 inputs) (nth 1 inputs) (nth 2 inputs) (nth 3 inputs)
                           (nth 4 inputs) (nth 5 inputs) (nth 6 inputs) (nth 7 inputs))
                     inputs)))
   :rule-classes nil
   :hints (("Goal"
            :in-theory (union-theories (theory 'ground-zero)
                                       '(ep-device-proof-inputs mm-failp))))))

(local
 (defthm ep-prepare-original-device-reads
   (let* ((inputs (ep-device-proof-inputs ec view params proof bits))
          (pr (nth 0 inputs))
          (decoded (nth 1 inputs))
          (msg (nth 2 inputs))
          (key (ep-logical-device-address msg pr))
          (root (nth 6 inputs))
          (count (* 2 (ep-limbs-per-coordinate bits) (nth 2 decoded)))
          (profile (nth 1 decoded)))
     (implies (and (not (mm-failp inputs))
                   (ep-read-only-device-agrees sha shake key)
                   (ep-read-only-ecdsa-pop-challenges-agree sha shake root count profile))
              (equal (ep-read-only-prepare-device sha shake ec view params proof bits)
                     inputs)))
   :rule-classes nil
   :hints (("Goal"
            :use (ep-device-proof-inputs-bound-message ep-device-proof-inputs-successful-raw-tuple
                  ep-device-proof-inputs-complete-tuple
                  (:instance ep-read-only-device-observation-agrees
                             (key (ep-logical-device-address
                                    (nth 2 (ep-device-proof-inputs ec view params proof bits))
                                    (nth 0 (ep-device-proof-inputs ec view params proof bits)))))
                  (:instance ep-logical-address-encodes-binding-input
                             (msg (nth 2 (ep-device-proof-inputs ec view params proof bits)))
                             (pr (nth 0 (ep-device-proof-inputs ec view params proof bits))))
                  (:instance ep-binding-digest-as-sha256
                             (msg (nth 2 (ep-device-proof-inputs ec view params proof bits)))
                             (k (ep-pr-k-oct (nth 0 (ep-device-proof-inputs ec view params proof bits))))
                             (tr (ep-pr-tr-ann (nth 0 (ep-device-proof-inputs ec view params proof bits))))
                             (oc (ep-pr-oc-first-oct (nth 0 (ep-device-proof-inputs ec view params proof bits))))
                             (link (ep-pr-link-oct (nth 0 (ep-device-proof-inputs ec view params proof bits))))
                             (sm (ep-pr-sm-first-oct (nth 0 (ep-device-proof-inputs ec view params proof bits)))))
                  (:instance ep-read-only-ecdsa-pop-challenges-correct
                             (root (nth 6 (ep-device-proof-inputs ec view params proof bits)))
                             (count (* 2 (ep-limbs-per-coordinate bits)
                                       (nth 2 (nth 1 (ep-device-proof-inputs ec view params proof bits)))))
                             (b-c (nth 3 (nth 1 (ep-device-proof-inputs ec view params proof bits))))
                             (profile (nth 1 (nth 1 (ep-device-proof-inputs ec view params proof bits))))))
            :in-theory (union-theories
                        (theory 'minimal-theory)
                        '(ep-read-only-prepare-device ep-read-only-device-inputs
                          ep-proof-binding-digest ep-logical-device-address mm-failp
                          nth nth-0-cons nth-add1 car-cons cdr-cons (:executable-counterpart binary-+)))))))

(defthm ep-read-only-device-body-of-acceptance
  (let* ((inputs (ep-device-proof-inputs ec view params proof bits))
         (pr (nth 0 inputs))
         (decoded (nth 1 inputs))
         (key (ep-logical-device-address (nth 2 inputs) pr))
         (root (nth 6 inputs))
         (count (* 2 (ep-limbs-per-coordinate bits) (nth 2 decoded))))
    (implies (and (eq (ep-device-proof-body ec view params proof bits) :valid)
                  (ep-read-only-device-agrees sha shake key)
                  (ep-read-only-ecdsa-pop-challenges-agree sha shake root count (nth 1 decoded)))
             (eq (ep-read-only-device-proof-body sha shake ec view params proof bits) :valid)))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-device-proof-body-checks ep-prepare-original-device-reads)
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(ep-read-only-device-proof-body ep-device-equations-exact)))))

(defun ep-read-only-socket-device-target (sha shake issuers request presentation p)
  (acl2::b* ((pes (a7-req-plugins request))
             ((unless (and (natp p) (< p (len pes)))) :invalid)
             (pe (nth p pes))
             ((unless (equal (a7-pe-plugin-id pe) *a7-plugin-id-device-binding*)) :invalid)
             (parsed (a7-parse-presentation presentation issuers request))
             ((when (eq parsed :invalid)) :invalid)
             (statements (a7-verifier-statements issuers request parsed))
             ((when (mm-failp statements)) statements)
             (ec (a7-env-context (a7-req-nonce request) (nth 0 statements) p))
             (view (nth p (nth 1 statements)))
             (proof (nth p (nth 1 parsed)))
             (params (a7-pe-params pe))
             (bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params))
             ((unless (and (not (eq bits :invalid))
                           (equal (len (a7-cv-commitments view)) (* 2 (ep-limbs-per-coordinate bits)))))
              :invalid)
             (inputs (ep-read-only-prepare-device sha shake ec view params proof bits))
             (checked (ep-device-equations-at-inputs inputs view bits))
             ((unless (eq checked :valid)) checked))
    (list (nth 2 inputs))))

(defun ep-original-socket-device-read-agrees (sha shake issuers request presentation p)
  (let* ((pe (nth p (a7-req-plugins request)))
         (parsed (a7-parse-presentation presentation issuers request))
         (statements (a7-verifier-statements issuers request parsed))
         (view (nth p (nth 1 statements)))
         (bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) (a7-pe-params pe)))
         (inputs (ep-retained-device-inputs issuers request parsed p))
         (decoded (nth 1 inputs))
         (key (ep-logical-device-address (nth 2 inputs) (nth 0 inputs)))
         (count (* 2 (ep-limbs-per-coordinate bits) (nth 2 decoded))))
    (and (ep-read-only-device-agrees sha shake key)
         (ep-read-only-ecdsa-pop-challenges-agree sha shake (nth 6 inputs) count (nth 1 decoded)))))

;; Full acceptance provides the real selected raw proof and the success of
;; its equations. The read-only program independently rechecks those same
;; equations over the replayed inputs and returns the original target.
(defthm ep-read-only-socket-device-target-of-full-acceptance
  (let* ((pes (a7-req-plugins request))
         (inputs (ep-retained-device-inputs issuers request
                                            (a7-parse-presentation presentation issuers request) p)))
    (implies (and (not (mm-failp (ep-verify-presentation registry issuers request presentation)))
                  (natp p) (< p (len pes))
                  (equal (a7-pe-plugin-id (nth p pes)) *a7-plugin-id-device-binding*)
                  (ep-original-socket-device-read-agrees sha shake issuers request presentation p))
             (equal (ep-read-only-socket-device-target sha shake issuers request presentation p)
                    (list (nth 2 inputs)))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-presentation-acceptance ep-presentation-device-output ep-accepted-device-inputs-from-bytes
                 (:instance ep-prepare-original-device-reads
                            (ec (a7-env-context (a7-req-nonce request)
                                  (nth 0 (a7-verifier-statements issuers request
                                            (a7-parse-presentation presentation issuers request))) p))
                            (view (nth p (nth 1 (a7-verifier-statements issuers request
                                            (a7-parse-presentation presentation issuers request)))))
                            (params (a7-pe-params (nth p (a7-req-plugins request))))
                            (proof (nth p (nth 1 (a7-parse-presentation presentation issuers request))))
                            (bits (ep-ecdsa-pop-check-request
                                   (a7-cv-attribute (nth p (nth 1 (a7-verifier-statements issuers request
                                             (a7-parse-presentation presentation issuers request)))))
                                   (a7-pe-params (nth p (a7-req-plugins request)))))))
           :in-theory (union-theories
                       (theory 'minimal-theory)
                       '(ep-read-only-socket-device-target ep-original-socket-device-read-agrees
                         ep-retained-device-inputs ep-proof-body-accepted ep-device-equations-exact)))))

(defun ep-original-socket-bbs-read-agrees (sha issuers request presentation p)
  (let ((calls (ep-socket-bbs-challenge-reads issuers request presentation p)))
    (and (ep-read-only-sha-agrees sha (nth 0 calls))
         (ep-read-only-sha-agrees sha (nth 1 calls))
         (ep-read-only-sha-agrees sha (nth 2 calls)))))

(defun ep-read-only-socket-bbs-check (sha issuers request presentation p)
  (let* ((parsed (a7-parse-presentation presentation issuers request))
         (k (a7-pe-credential (nth p (a7-req-plugins request))))
         (ip (nth k issuers))
         (pk (a7-ip-pk ip))
         (pc (nth k (nth 0 parsed)))
         (schema (a7-ip-schema ip))
         (proof (a7-pc-bbs-proof pc))
         (pr (octets-to-proof proof)))
    (and (cd7-verify-checks pk proof (a7-credential-header ip) (a7-presentation-header request)
                            (a7-pc-disclosed pc) (a7-pc-commitments pc)
                            (a7-schema-message-types schema) (a7-disclosure-states request k schema))
         (cd7-pairing-ok (nth 0 pr) (nth 1 pr) (mm-octets-to-pubkey pk))
         (equal (ep-read-only-socket-bbs-challenge sha issuers request presentation p) (nth 10 pr)))))

(defthm ep-read-only-socket-bbs-check-of-full-acceptance
  (let ((pes (a7-req-plugins request)))
    (implies (and (not (mm-failp (ep-verify-presentation registry issuers request presentation)))
                  (natp p) (< p (len pes))
                  (equal (a7-pe-plugin-id (nth p pes)) *a7-plugin-id-device-binding*)
                  (ep-original-socket-bbs-read-agrees sha issuers request presentation p))
             (ep-read-only-socket-bbs-check sha issuers request presentation p)))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-socket-read-target-of-full-acceptance ep-verify-socket-presentation-of-full-acceptance
                 ep-verified-socket-cd7-challenge-check ep-verified-socket-cd7-pairing-check
                 ep-full-accepted-socket-bbs-read-challenge)
           :in-theory (union-theories
                       (theory 'minimal-theory)
                       '(ep-read-only-socket-bbs-check ep-original-socket-bbs-read-agrees
                         cd7-pairing-ok ep-accepted-device-envelope-data ep-verifier-envelope-data
                         assoc-equal nth nth-0-cons nth-add1 car-cons cdr-cons
                         (:executable-counterpart binary-+))))))

;; Independent selected recheck. The BBS setup and group operations are
;; the source primitives. The selected proof challenge and all device
;; observation inputs use the read-only reply tables.
(defun ep-read-only-socket-selected-target (sha shake issuers request presentation p)
  (if (and (equal (a7-validate-request request issuers) :valid)
           (ep-read-only-socket-bbs-check sha issuers request presentation p))
      (ep-read-only-socket-device-target sha shake issuers request presentation p)
    :invalid))

(defthm ep-read-only-socket-selected-target-of-full-acceptance
  (let* ((pes (a7-req-plugins request))
         (inputs (ep-retained-device-inputs issuers request
                                            (a7-parse-presentation presentation issuers request) p)))
    (implies (and (not (mm-failp (ep-verify-presentation registry issuers request presentation)))
                  (natp p) (< p (len pes))
                  (equal (a7-pe-plugin-id (nth p pes)) *a7-plugin-id-device-binding*)
                  (ep-original-socket-bbs-read-agrees sha issuers request presentation p)
                  (ep-original-socket-device-read-agrees sha shake issuers request presentation p))
             (equal (ep-read-only-socket-selected-target sha shake issuers request presentation p)
                    (list (nth 2 inputs)))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-presentation-acceptance ep-read-only-socket-bbs-check-of-full-acceptance
                 ep-read-only-socket-device-target-of-full-acceptance)
           :in-theory (union-theories (theory 'minimal-theory) '(ep-read-only-socket-selected-target)))))
