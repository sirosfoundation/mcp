; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "oracle-keys")
(include-book "../pseudonym/model")
(include-book "../date/plugin")
(include-book "../../cd7/verify")

;; One credential carrying one date-range, one pseudonym and one device proof.
;; These are addresses at the profile hash-to-scalar and binding-hash interfaces.
;; An address contains the primitive, its actual DST (for hash-to-scalar), and
;; the payload. It contains no artificial copy of the slot index.
(defun ep-mixed-address (i payload)
  (case i
    (0 (list :hash-to-scalar (cd7-proof-dst *mm-api-id*) payload))
    (1 (list :hash-to-scalar (rp-inst-dst-challenge-h2s *dr-instance*) payload))
    (2 (list :hash-to-scalar *pm-dst-challenge-h2s* payload))
    (3 (list :sha256 payload))
    (otherwise nil)))

(defun ep-mixed-evaluate (address)
  (case (car address)
    (:hash-to-scalar
     (let ((payload (caddr address)))
       (if (mm-failp payload) payload (mm-hash-to-scalar payload (cadr address)))))
    (:sha256 (a7-sha256 (cadr address)))
    (otherwise :invalid)))

(defthm ep-mixed-addresses-identify-slot
  (implies (and (natp i) (< i 4) (natp j) (< j 4)
                (equal (ep-mixed-address i payload) (ep-mixed-address j other-payload)))
           (equal i j))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable ep-mixed-address))))

;; Each address evaluates to the challenge recomputed by the respective
;; published procedure, including its treatment of an invalid transcript.
(defthm ep-mixed-core-challenge
  (equal (ep-mixed-evaluate
          (ep-mixed-address 0 (proof-challenge-octets init ms idx ds cidx ph)))
         (cd7-proof-challenge-calculate init ms idx ds cidx ph *mm-api-id*))
  :rule-classes nil
  :hints (("Goal" :in-theory (e/d (ep-mixed-evaluate ep-mixed-address cd7-proof-challenge-calculate)
                                  (proof-challenge-octets mm-failp mm-hash-to-scalar)))))

(defthm ep-mixed-date-challenge
  (equal (ep-mixed-evaluate
          (ep-mixed-address 1 (rp-challenge-input *dr-instance* binding ds as bs)))
         (rp-range-challenge *dr-instance* binding ds as bs))
  :rule-classes nil
  :hints (("Goal" :in-theory (e/d (ep-mixed-evaluate ep-mixed-address rp-range-challenge)
                                  (rp-challenge-input mm-failp mm-hash-to-scalar)))))

(defthm ep-mixed-pseudonym-challenge
  (equal (ep-mixed-evaluate
          (ep-mixed-address 2 (pm-challenge-input ec name params ds nym t1 t2)))
         (pm-challenge ec name params ds nym t1 t2))
  :rule-classes nil
  :hints (("Goal" :in-theory (e/d (ep-mixed-evaluate ep-mixed-address pm-challenge)
                                  (pm-challenge-input mm-failp mm-hash-to-scalar)))))

(defthm ep-mixed-device-root
  (equal (ep-mixed-evaluate
          (ep-mixed-address 3 (ep-binding-hash-input msg k tr oc link sm)))
         (ep-binding-digest msg k tr oc link sm))
  :rule-classes nil
  :hints (("Goal" :use (ep-binding-digest-as-sha256)
                  :in-theory (e/d (ep-mixed-evaluate ep-mixed-address)
                                  (ep-binding-digest ep-binding-hash-input a7-sha256)))))
