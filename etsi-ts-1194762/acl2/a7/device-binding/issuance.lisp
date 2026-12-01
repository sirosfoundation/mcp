; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Annex A.7.2.4 IssueDeviceKey. The issuer decides which attestation inputs
; satisfy its policy, as specified by the annex.

(in-package "ETSI-CD")

(include-book "limbs")

(defstub ep-attestation-accepted (* *) => *)

(defun ep-issue-device-key (spec input)
  (let* ((bits (a7-spec-bits spec))
         (k (ep-limbs-per-coordinate bits)))
    (if (or (not (ep-limb-bits-p bits))
            (not (equal (a7-spec-count spec) (* 2 k)))
            (not (mm-octetsp input))
            (< (len input) 33))
        :invalid
      (let* ((key-octets (take 33 input))
             (attestation (nthcdr 33 input))
             (q (ep-p256-decompress key-octets)))
        (if (or (eq q :invalid)
                (not (ep-attestation-accepted key-octets attestation)))
            :invalid
          (ep-device-key-limbs q bits))))))

(defthm ep-issue-device-key-exact
  (let ((bits (a7-spec-bits spec))
        (key-octets (take 33 input))
        (attestation (nthcdr 33 input))
        (q (ep-p256-decompress (take 33 input))))
    (and (iff (not (eq (ep-issue-device-key spec input) :invalid))
              (and (ep-limb-bits-p bits)
                   (equal (a7-spec-count spec) (* 2 (ep-limbs-per-coordinate bits)))
                   (mm-octetsp input)
                   (<= 33 (len input))
                   (not (eq q :invalid))
                   (ep-attestation-accepted key-octets attestation)))
         (implies (not (eq (ep-issue-device-key spec input) :invalid))
                  (equal (ep-issue-device-key spec input) (ep-device-key-limbs q bits)))))
  :rule-classes nil
  :hints (("Goal" :use (:instance ep-device-key-limbs-shape
                         (q (ep-p256-decompress (take 33 input))) (bits (a7-spec-bits spec)))
           :in-theory (disable ep-p256-decompress ep-p256-point-p ep-device-key-limbs
                               ep-limb-bits-p ep-limbs-per-coordinate mm-octetsp
                               ep-limbs-p a7-spec-bits a7-spec-count take nthcdr))))

(defthm ep-issue-device-key-shape
  (let* ((bits (a7-spec-bits spec))
         (limbs (ep-issue-device-key spec input)))
    (implies (not (eq limbs :invalid))
             (and (ep-limb-bits-p bits)
                  (ep-limbs-p limbs bits)
                  (true-listp limbs)
                  (equal (len limbs) (a7-spec-count spec))
                  (equal (len limbs) (* 2 (ep-limbs-per-coordinate bits)))
                  (equal (ep-point-from-limbs limbs bits)
                         (ep-p256-decompress (take 33 input))))))
  :rule-classes nil
  :hints (("Goal" :use (ep-issue-device-key-exact
                         (:instance ep-device-key-limbs-shape
                          (q (ep-p256-decompress (take 33 input))) (bits (a7-spec-bits spec))))
           :in-theory (disable ep-issue-device-key ep-p256-decompress ep-p256-point-p
                               ep-device-key-limbs ep-limb-bits-p ep-limbs-per-coordinate
                               mm-octetsp ep-limbs-p ep-point-from-limbs a7-spec-bits
                               a7-spec-count take nthcdr))))

(defthm ep-issue-device-key-canonical-point
  (let* ((bits (a7-spec-bits spec))
         (limbs (ep-issue-device-key spec input))
         (q (ep-point-from-limbs limbs bits)))
    (implies (not (eq limbs :invalid))
             (and (not (eq q :invalid))
                  (ep-p256-point-p q)
                  (natp (car q)) (< (car q) *ep-p256-p*)
                  (natp (cadr q)) (< (cadr q) *ep-p256-p*))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-issue-device-key-shape ep-issue-device-key-exact
                 (:instance ep-p256-point-coordinate-bounds
                            (q (ep-p256-decompress (take 33 input)))))
           :in-theory (disable ep-issue-device-key ep-limb-bits-p ep-limbs-per-coordinate
                               a7-spec-bits a7-spec-count mm-octetsp take nthcdr))))

(defthm ep-issue-device-key-limb-is-canonical
  (let* ((bits (a7-spec-bits spec))
         (limbs (ep-issue-device-key spec input))
         (limb (nth j limbs)))
    (implies (and (not (eq limbs :invalid)) (natp j) (< j (len limbs)))
             (and (unsigned-byte-p bits limb)
                  (mm-canonical-scalar limb)
                  (a7-scalar-fits limb bits))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-issue-device-key-shape
                 (:instance ep-limb-at-is-bounded
                            (limbs (ep-issue-device-key spec input)) (bits (a7-spec-bits spec))))
           :in-theory (e/d (unsigned-byte-p)
                           (ep-issue-device-key ep-limbs-per-coordinate a7-spec-bits
                            a7-spec-count take)))))

(in-theory (disable ep-issue-device-key))
