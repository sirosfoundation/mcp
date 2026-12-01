; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Annex A.7.2.5 parameter decoding and EcdsaPopCheckRequest.

(in-package "ETSI-CD")

(include-book "limbs")

(defconst *ep-profile-shared* (mm-ascii "draft00-shared-bit"))
(defconst *ep-profile-separate* (mm-ascii "separate-pa"))

(defun ep-decode-params (params)
  (if (not (mm-octetsp params))
      :invalid
    (mv-let (mode rest)
      (a7-read-u8 params)
      (if (not (or (equal mode 1) (equal mode 2)))
          :invalid
        (mv-let (profile rest)
          (a7-read-var8 64 rest)
          (if (not (or (equal profile *ep-profile-shared*)
                       (equal profile *ep-profile-separate*)))
              :invalid
            (mv-let (reps rest)
              (a7-read-u8 rest)
              (mv-let (b-c rest)
                (a7-read-u16 rest)
                (mv-let (b-f rest)
                  (a7-read-u16 rest)
                  (if (or (eq reps :invalid) (eq b-c :invalid) (eq b-f :invalid)
                          (not (a7-at-end rest)))
                      :invalid
                    (list mode profile reps b-c b-f)))))))))))

(defun ep-valid-transfer-config-p (bits reps b-c b-f)
  (and (natp bits) (natp reps) (natp b-c) (natp b-f)
       (<= 1 reps) (<= reps 4)
       (equal (mod b-c 8) 0)
       (<= 64 b-c) (<= b-c 128)
       (<= 8 b-f) (<= b-f 32)
       (<= (+ bits b-c b-f) 254)
       (>= (* reps b-c) 128)))

(defun ep-ecdsa-pop-check-request (attr params)
  (let ((decoded (ep-decode-params params))
        (bits (a7-attr-bits attr)))
    (if (and (not (eq decoded :invalid))
             (equal (nth 0 decoded) 1)
             (eq (a7-attr-kind attr) :scalars)
             (equal (a7-attr-type-id attr) *ep-device-type-id*)
             (ep-limb-bits-p bits)
             (equal (a7-attr-count attr) (* 2 (ep-limbs-per-coordinate bits)))
             (ep-valid-transfer-config-p bits (nth 2 decoded) (nth 3 decoded) (nth 4 decoded)))
        bits
      :invalid)))

(defthm ep-ecdsa-pop-check-request-shape
  (let ((bits (ep-ecdsa-pop-check-request attr params))
        (decoded (ep-decode-params params)))
    (implies (not (equal bits :invalid))
             (and (not (equal decoded :invalid))
                  (equal (nth 0 decoded) 1)
                  (eq (a7-attr-kind attr) :scalars)
                  (equal (a7-attr-type-id attr) *ep-device-type-id*)
                  (equal bits (a7-attr-bits attr))
                  (ep-limb-bits-p bits)
                  (equal (a7-attr-count attr) (* 2 (ep-limbs-per-coordinate bits)))
                  (ep-valid-transfer-config-p bits (nth 2 decoded) (nth 3 decoded)
                                             (nth 4 decoded)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable ep-decode-params ep-limb-bits-p ep-limbs-per-coordinate
                                     ep-valid-transfer-config-p))))
