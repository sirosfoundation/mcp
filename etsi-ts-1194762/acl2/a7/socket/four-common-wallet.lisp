; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "four-reverse-wallet")
(include-book "../device-binding/socket-common-evidence")

;; Slot 2 and credential 0 are derived from the request, for any issuer
;; and nonce. Keep the public tables and presentation as parameters.
(defthm four-registered-device-slot
  (ep-public-device-slot-registered-p (list (list pk *four-schema*))
                                      (four-request pk nonce) 2)
  :hints (("Goal" :in-theory (disable a7-schema-digest))))

(defun four-original-target (sha shake pk nonce wire)
  (nth 2 (nth 3 (ep-prepare-public-device-operands
                  sha shake (list (list pk *four-schema*)) (four-request pk nonce) wire 2))))

(defun four-public-record (sha shake pk nonce wire)
  (ep-common-evidence sha shake *four-ids* (list (list pk *four-schema*))
                      (four-request pk nonce) wire 2))

(defthm four-original-result
  (let* ((issuers (list (list pk *four-schema*)))
         (req (four-request pk nonce)))
    (equal (ep-public-full-reader sha shake *four-ids* issuers req wire 2)
           (if (ep-public-presentation-accepts sha shake *four-ids* issuers req wire)
               (list (four-original-target sha shake pk nonce wire))
             :invalid)))
  :rule-classes nil
  :hints (("Goal" :use (four-registered-device-slot
                        (:instance ep-public-full-reader-result
                         (issuers (list (list pk *four-schema*)))
                         (registry *four-ids*) (request (four-request pk nonce))
                         (presentation wire) (p 2)))
           :in-theory (union-theories (theory 'minimal-theory) '(four-original-target)))))

(defthm four-record-reject
  (implies (not (ep-public-presentation-accepts sha shake *four-ids*
                 (list (list pk *four-schema*)) (four-request pk nonce) wire))
           (equal (four-public-record sha shake pk nonce wire) :invalid))
  :rule-classes nil
  :hints (("Goal" :use (four-original-result
                        (:instance ep-common-evidence-invalid
                         (issuers (list (list pk *four-schema*)))
                         (registry *four-ids*) (request (four-request pk nonce))
                         (presentation wire) (p 2)))
           :in-theory (union-theories (theory 'minimal-theory)
                       '(four-public-record (:executable-counterpart consp))))))

(defun four-record-links (sha shake pk nonce wire)
  (let* ((out (four-public-record sha shake pk nonce wire))
         (bbs (ep-accepted-field :bbs out))
         (msg (four-original-target sha shake pk nonce wire)))
    (and (consp out)
         (equal (ep-accepted-field :format out) :ocmp-v1)
         (equal (ep-accepted-field :target out) msg)
         (equal (ep-accepted-field :presentation out) wire)
         (equal (ep-accepted-field :nonce out) nonce)
         (equal (ep-accepted-field :context out) (a7-request-context (four-request pk nonce)))
         (equal (ep-accepted-field :credential-index out) 0)
         (equal (ep-accepted-field :plugin-index out) 2)
         (equal (ep-accepted-field :issuer-wire bbs) pk)
         (equal (ep-accepted-field :disclosure-indexes bbs) nil)
         (equal (ep-accepted-field :committed-indexes bbs) '(0 1 2 3 4 5))
         (equal (ep-accepted-field :signed-indexes bbs) '(2 3 4 5))
         (equal (ep-public-full-reader
                  (ep-accepted-field :sha-cells out) (ep-accepted-field :shake-cells out)
                  *four-ids* (list (list pk *four-schema*)) (four-request pk nonce) wire 2)
                (list msg)))))

(defthm four-record-accept
  (implies (ep-public-presentation-accepts sha shake *four-ids*
             (list (list pk *four-schema*)) (four-request pk nonce) wire)
           (four-record-links sha shake pk nonce wire))
  :rule-classes nil
  :hints (("Goal" :use (four-original-result four-registration-indexes
                        (:instance ep-common-evidence-origin
                         (issuers (list (list pk *four-schema*)))
                         (registry *four-ids*) (request (four-request pk nonce))
                         (presentation wire) (p 2)
                         (target (four-original-target sha shake pk nonce wire))))
           :in-theory (union-theories (theory 'ground-zero)
                       '(four-record-links four-public-record four-request
                         a7-req-nonce a7-req-plugins a7-ip-pk a7-ip-schema a7-pe-credential
                         a7-pe-attribute nth (:e a7-pe-attribute) (:e a7-pe-credential)
                         (:e mm-ascii))))))

(defthm four-record-iff
  (iff (four-record-links sha shake pk nonce wire)
       (ep-public-presentation-accepts sha shake *four-ids*
         (list (list pk *four-schema*)) (four-request pk nonce) wire))
  :rule-classes nil
  :hints (("Goal" :use (four-record-accept four-record-reject)
           :in-theory (union-theories (theory 'minimal-theory)
                       '(four-record-links (:executable-counterpart consp))))))

;; At the honest input boundary all verifier vetoes remain active.
(defthm four-wallet-common-evidence
  (let* ((ip (list pk *four-schema*))
         (request (four-request pk nonce))
         (wire (four-wallet-wire bp dp np ep)))
    (implies (and (four-wallet-inputs pk nonce bp dp np ep)
                  (four-pm-callbacks ip request wire *four-audience*)
                  (ep-concrete-full-verifier-reads-agree sha shake *four-ids*
                    (list ip) request wire))
             (four-record-links sha shake pk nonce wire)))
  :rule-classes nil
  :hints (("Goal" :use (four-wallet-reverse
                         (:instance four-record-accept (wire (four-wallet-wire bp dp np ep))))
           :in-theory (theory 'minimal-theory))))
