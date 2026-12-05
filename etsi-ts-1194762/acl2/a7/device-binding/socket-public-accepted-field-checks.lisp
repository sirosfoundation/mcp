; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-public-accepted-fields")
(include-book "socket-public-bbs-numeric")
(include-book "socket-public-bbs-domain-origin")
(include-book "socket-eph-parsed-fields")
(include-book "socket-public-proof-words")

;; Isolate the source acceptance facts before opening any exported field.
(local
 (defthm ep-public-accepted-fields-source-accepts
   (implies (consp (ep-public-accepted-fields sha shake registry issuers request presentation p))
            (and (ep-public-device-slot-registered-p issuers request p)
                 (ep-public-presentation-accepts sha shake registry issuers request presentation)))
   :rule-classes nil
   :hints (("Goal" :use ep-public-full-reader-result
                   :in-theory (union-theories (theory 'minimal-theory)
                                '(ep-public-accepted-fields consp))))))

(local
 (defthm ep-public-accepted-fields-device-equations
   (let* ((device (ep-prepare-public-device-operands sha shake issuers request presentation p))
          (inputs (nth 3 device)))
     (implies (consp (ep-public-accepted-fields sha shake registry issuers request presentation p))
              (equal (ep-device-equations-at-inputs inputs (nth 1 device) (nth 2 device)) :valid)))
   :rule-classes nil
   :hints (("Goal" :use (ep-public-accepted-fields-source-accepts ep-public-accepted-eph-prepared-rows)
                   :in-theory (union-theories (theory 'minimal-theory)
                                '(ep-public-device-slot-registered-p))))))

;; Use a common induction for the two ordered projection lists.
(local
 (defun ep-public-export-index-induct (i j count)
   (if (or (zp j) (zp count)) i
     (ep-public-export-index-induct (+ 1 (nfix i)) (1- j) (1- count)))))

(local
 (defthm ep-public-eph-transfer-fields-length
   (equal (len (ep-public-eph-transfer-fields i count inputs view bits)) (nfix count))
   :hints (("Goal" :induct (ep-public-eph-transfer-fields i count inputs view bits)
                   :in-theory (e/d (ep-public-eph-transfer-fields len)
                                   (ep-public-eph-transfer-comparisons-at))))))

(local
 (defthm ep-public-eph-sm-fields-length
   (equal (len (ep-public-eph-sm-fields i count inputs)) (nfix count))
   :hints (("Goal" :induct (ep-public-eph-sm-fields i count inputs)
                   :in-theory (e/d (ep-public-eph-sm-fields len)
                                   (ep-public-eph-sm-field-at))))))

(local
 (defthm ep-public-eph-transfer-fields-at
   (implies (and (natp i) (natp j) (< j (nfix count)))
            (equal (nth j (ep-public-eph-transfer-fields i count inputs view bits))
                   (ep-public-eph-transfer-comparisons-at inputs view bits (+ i j))))
   :hints (("Goal" :induct (ep-public-export-index-induct i j count)
                   :expand ((ep-public-eph-transfer-fields i count inputs view bits))
                   :in-theory (e/d (ep-public-eph-transfer-fields)
                                   (ep-public-eph-transfer-comparisons-at))))))

(local
 (defthm ep-public-eph-sm-fields-at
   (implies (and (natp i) (natp j) (< j (nfix count)))
            (equal (nth j (ep-public-eph-sm-fields i count inputs))
                   (ep-public-eph-sm-field-at inputs (+ i j))))
   :hints (("Goal" :induct (ep-public-export-index-induct i j count)
                   :expand ((ep-public-eph-sm-fields i count inputs))
                   :in-theory (e/d (ep-public-eph-sm-fields)
                                   (ep-public-eph-sm-field-at))))))

;; No exported verdict is used as an input to any comparison.
(defthm ep-public-accepted-field-eph-link-and-curve
  (let* ((record (ep-public-accepted-fields sha shake registry issuers request presentation p))
         (eph (ep-accepted-field :eph record)))
    (implies (consp record)
             (and (ep-eph-pa-comparisons-hold (ep-accepted-field :link eph))
                  (ep-eph-comparisons-hold (ep-accepted-field :curve eph)))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-public-accepted-fields-device-equations
                 (:instance ep-public-eph-link-and-curve-comparison-results
                   (inputs (nth 3 (ep-prepare-public-device-operands sha shake issuers request presentation p)))
                   (view (nth 1 (ep-prepare-public-device-operands sha shake issuers request presentation p)))
                   (bits (nth 2 (ep-prepare-public-device-operands sha shake issuers request presentation p)))))
           :in-theory (union-theories (theory 'minimal-theory)
                        '(ep-public-accepted-fields ep-public-selected-eph-fields ep-accepted-field
                          (:definition assoc-equal) consp cdr-cons car-cons (:executable-counterpart equal))))))

(defthm ep-public-accepted-field-eph-transfer-at
  (let* ((record (ep-public-accepted-fields sha shake registry issuers request presentation p))
         (eph (ep-accepted-field :eph record))
         (rows (ep-accepted-field :transfer eph)))
    (implies (and (consp record) (natp i) (< i (len rows)))
             (ep-eph-transfer-comparisons-hold (nth i rows))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-public-accepted-fields-device-equations
                 (:instance ep-public-eph-transfer-comparison-result-at
                   (inputs (nth 3 (ep-prepare-public-device-operands sha shake issuers request presentation p)))
                   (view (nth 1 (ep-prepare-public-device-operands sha shake issuers request presentation p)))
                   (bits (nth 2 (ep-prepare-public-device-operands sha shake issuers request presentation p)))))
           :in-theory (union-theories (theory 'ground-zero)
                        '(ep-public-accepted-fields ep-public-selected-eph-fields ep-accepted-field
                          (:definition assoc-equal) ep-public-eph-transfer-fields-length
                          ep-public-eph-transfer-fields-at)))))

(defthm ep-public-accepted-field-eph-sm-at
  (let* ((record (ep-public-accepted-fields sha shake registry issuers request presentation p))
         (eph (ep-accepted-field :eph record))
         (proof (ep-accepted-field :proof eph))
         (rows (ep-accepted-field :sm eph)))
    (implies (and (consp record) (natp i) (< i (len rows)))
             (and (equal (car (nth i rows))
                         (ep-p256-scale (ep-pr-k proof) (nth 1 (nth i (ep-pr-sm proof)))))
                  (ep-eph-sm-comparisons-hold (cadr (nth i rows))))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-public-accepted-fields-device-equations
                 (:instance ep-public-eph-sm-comparison-result-at
                   (inputs (nth 3 (ep-prepare-public-device-operands sha shake issuers request presentation p)))
                   (view (nth 1 (ep-prepare-public-device-operands sha shake issuers request presentation p)))
                   (bits (nth 2 (ep-prepare-public-device-operands sha shake issuers request presentation p)))))
           :in-theory (union-theories (theory 'ground-zero)
                        '(ep-public-accepted-fields ep-public-selected-eph-fields ep-public-eph-sm-field-at
                          ep-accepted-field (:definition assoc-equal) ep-public-eph-sm-fields-length
                          ep-public-eph-sm-fields-at)))))

(defthm ep-public-accepted-field-bbs-pairing-and-challenge
  (let* ((record (ep-public-accepted-fields sha shake registry issuers request presentation p))
         (bbs (ep-accepted-field :bbs record))
         (proof (ep-accepted-field :proof bbs)))
    (implies (consp record)
             (and (cd7-pairing-ok (nth 0 proof) (nth 1 proof) (ep-accepted-field :issuer-point bbs))
                  (equal (ep-accepted-field :challenge bbs) (nth 10 proof)))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-public-accepted-fields-source-accepts ep-public-full-acceptance-selected-operands)
           :in-theory (union-theories (theory 'ground-zero)
                        '(ep-public-device-slot-registered-p ep-public-accepted-fields ep-accepted-field
                          (:definition assoc-equal) ep-public-selected-bbs-fields ep-check-public-bbs-operands
                          ep-prepare-public-bbs-operands)))))

(defthm ep-public-accepted-field-bbs-numeric-challenge
  (let* ((record (ep-public-accepted-fields sha shake registry issuers request presentation p))
         (bbs (ep-accepted-field :bbs record)))
    (implies (and (consp record) (ep-finite-reply-table-p sha 32))
             (equal (ep-accepted-field :challenge bbs)
                    (mod (ep-numeric-fixed-expand sha (ep-accepted-field :challenge-address bbs)
                                                  (cd7-proof-dst *mm-api-id*)) *mm-r*))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-public-accepted-field-bbs-pairing-and-challenge ep-public-accepted-fields-source-accepts
                 ep-accepted-public-bbs-numeric)
           :in-theory (union-theories (theory 'ground-zero)
                        '(ep-public-device-slot-registered-p ep-public-accepted-fields ep-accepted-field
                          (:definition assoc-equal) ep-public-selected-bbs-fields)))))

;; Preserve the parsed proof words and their typed bounds in the same record.
(defthm ep-public-accepted-field-eph-framing
  (let* ((record (ep-public-accepted-fields sha shake registry issuers request presentation p))
         (eph (ep-accepted-field :eph record))
         (pr (ep-accepted-field :proof eph))
         (bits (ep-accepted-field :bits eph))
         (decoded (ep-accepted-field :decoded-params eph))
         (z-bytes (ep-transfer-response-bytes bits (nth 3 decoded) (nth 4 decoded))))
    (implies (consp record)
             (and (equal (ep-frame-parsed-proof pr bits (nth 3 decoded) (nth 4 decoded))
                         (ep-accepted-field :wire eph))
                  (ep-eph-transfer-rows-bounded (ep-pr-entries pr) z-bytes)
                  (equal (ep-eph-frame-transfer-points (ep-pr-entries pr)) (ep-pr-tr-ann pr))
                  (equal (ep-eph-frame-tom-points (ep-pr-t pr)) (ep-pr-t-oct pr))
                  (equal (ep-eph-frame-tom-points (ep-pr-oc-first pr)) (ep-pr-oc-first-oct pr))
                  (ep-eph-bounded-scalars (ep-pr-oc-z pr) *ep-p256-p*)
                  (equal (len (ep-pr-oc-z pr)) 8)
                  (equal (ep-eph-frame-tom-points (ep-pr-link pr)) (ep-pr-link-oct pr))
                  (ep-eph-bounded-scalars (ep-pr-link-z pr) *ep-p256-p*)
                  (equal (len (ep-pr-link-z pr)) 12)
                  (ep-eph-sm-rows-bounded (ep-pr-sm pr))
                  (equal (ep-eph-frame-sm-points (ep-pr-sm pr)) (ep-pr-sm-first-oct pr)))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-public-accepted-fields-source-accepts ep-public-accepted-eph-parsed-row-fields)
           :in-theory (union-theories (theory 'ground-zero)
                        '(ep-public-device-slot-registered-p ep-public-accepted-fields
                          ep-public-selected-eph-fields ep-accepted-field (:definition assoc-equal))))))

(local
 (defthm ep-prepared-device-source-observation-available
   (let ((inputs (ep-read-only-prepare-device sha shake ec view params proof bits)))
     (implies (not (mm-failp inputs))
              (not (mm-failp (ep-read-only-device-observation sha shake
                       (ep-logical-device-address (nth 2 inputs) (nth 0 inputs)))))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance ep-public-eph-device-inputs-rows
                     (decoded (ep-decode-params params))
                     (pr (ep-parse-ecdsa-pop-proof proof bits (nth 2 (ep-decode-params params))
                           (nth 3 (ep-decode-params params)) (nth 4 (ep-decode-params params))))
                     (msg (ep-device-message-from-proof ec view params
                            (ep-parse-ecdsa-pop-proof proof bits (nth 2 (ep-decode-params params))
                              (nth 3 (ep-decode-params params)) (nth 4 (ep-decode-params params)))))))
            :in-theory (union-theories (theory 'ground-zero)
                         '(ep-read-only-prepare-device mm-failp))))))

(local
 (defthm ep-source-observation-inner
   (let ((obs (ep-read-only-device-observation sha shake (ep-logical-device-address target proof))))
     (implies (not (mm-failp obs))
              (equal (nth 0 obs) (ep-read-only-sha256 sha target))))
   :rule-classes nil
   :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
                               '(ep-read-only-device-observation ep-logical-device-address mm-failp))))))

(local
 (defthm ep-accepted-field-device-inputs-available
   (let* ((device (ep-prepare-public-device-operands sha shake issuers request presentation p))
          (inputs (nth 3 device)))
     (implies (consp (ep-public-accepted-fields sha shake registry issuers request presentation p))
              (and (not (mm-failp device)) (not (mm-failp inputs)))))
   :rule-classes nil
   :hints (("Goal" :use (ep-public-accepted-fields-source-accepts ep-public-full-acceptance-selected-operands
                         (:instance ep-public-eph-checked-device-rows
                           (device (ep-prepare-public-device-operands sha shake issuers request presentation p))))
                   :in-theory (union-theories (theory 'minimal-theory) '(ep-public-device-slot-registered-p))))))

(local
 (defthm ep-accepted-field-device-observation-available
   (let* ((device (ep-prepare-public-device-operands sha shake issuers request presentation p))
          (inputs (nth 3 device)))
     (implies (consp (ep-public-accepted-fields sha shake registry issuers request presentation p))
              (not (mm-failp (ep-read-only-device-observation sha shake
                       (ep-logical-device-address (nth 2 inputs) (nth 0 inputs)))))))
   :rule-classes nil
   :hints (("Goal" :use (ep-accepted-field-device-inputs-available
                         (:instance ep-prepared-device-source-observation-available
                           (ec (a7-env-context (a7-req-nonce request)
                                  (nth 0 (ep-public-verifier-statements sha issuers request
                                            (a7-parse-presentation presentation issuers request))) p))
                           (view (nth p (nth 1 (ep-public-verifier-statements sha issuers request
                                            (a7-parse-presentation presentation issuers request)))))
                           (params (a7-pe-params (nth p (a7-req-plugins request))))
                           (proof (nth p (nth 1 (a7-parse-presentation presentation issuers request))))
                           (bits (ep-ecdsa-pop-check-request
                                   (a7-cv-attribute (nth p (nth 1 (ep-public-verifier-statements sha issuers request
                                                         (a7-parse-presentation presentation issuers request)))))
                                   (a7-pe-params (nth p (a7-req-plugins request)))))))
                   :in-theory (union-theories (theory 'ground-zero)
                                '(ep-prepare-public-device-operands mm-failp))))))

(defthm ep-public-accepted-field-eph-public-words
  (let* ((record (ep-public-accepted-fields sha shake registry issuers request presentation p))
         (eph (ep-accepted-field :eph record))
         (pr (ep-accepted-field :proof eph))
         (decoded (ep-accepted-field :decoded-params eph))
         (bits (ep-accepted-field :bits eph))
         (inner (ep-accepted-field :inner-sha eph))
         (root (ep-accepted-field :root eph))
         (target (ep-accepted-field :target record)))
    (implies (consp record)
             (and (ep-p256-point-p (ep-pr-k pr))
                  (equal (ep-pr-k-oct pr) (ep-frame-finite-point (ep-pr-k pr)))
                  (equal (len (ep-pr-sm pr)) *ep-sm-rounds*)
                  (equal inner (ep-read-only-sha256 sha target))
                  (equal (ep-accepted-field :h-msg eph) (mod (mm-os2ip inner) *ep-p256-n*))
                  (equal (ep-accepted-field :sig-r eph) (mod (car (ep-pr-k pr)) *ep-p256-n*))
                  (equal (ep-accepted-field :challenges eph)
                         (ep-read-only-ecdsa-pop-challenges sha shake root
                           (* 2 (ep-limbs-per-coordinate bits) (nth 2 decoded)) (nth 3 decoded) (nth 1 decoded))))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-public-full-reader-result ep-public-accepted-fields-source-accepts
                 ep-public-accepted-eph-prepared-rows ep-accepted-field-device-observation-available
                 (:instance ep-source-observation-inner
                   (target (nth 2 (nth 3 (ep-prepare-public-device-operands sha shake issuers request presentation p))))
                   (proof (nth 0 (nth 3 (ep-prepare-public-device-operands sha shake issuers request presentation p))))))
           :in-theory (union-theories (theory 'ground-zero)
                        '(ep-public-device-slot-registered-p ep-public-accepted-fields ep-public-selected-eph-fields
                          ep-accepted-field (:definition assoc-equal))))))

(defthm ep-public-accepted-field-octet-target
  (let ((record (ep-public-accepted-fields sha shake registry issuers request presentation p)))
    (implies (and (consp record) (ep-public-octet-key-table-p sha))
             (mm-octetsp (ep-accepted-field :target record))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance ep-public-full-reader-octet-target
                    (target (ep-accepted-field :target
                              (ep-public-accepted-fields sha shake registry issuers request presentation p))))
                 (:instance ep-public-accepted-fields-target
                    (target (ep-accepted-field :target
                              (ep-public-accepted-fields sha shake registry issuers request presentation p)))))
           :in-theory (theory 'minimal-theory))))

(local
 (defthm ep-source-observation-root-and-sm-block
   (let* ((key (ep-logical-device-address target proof))
          (obs (ep-read-only-device-observation sha shake key))
          (binding (ep-root-input-with-digest (nth 0 obs) (ep-pr-k-oct proof)
                    (ep-pr-tr-ann proof) (ep-pr-oc-first-oct proof)
                    (ep-pr-link-oct proof) (ep-pr-sm-first-oct proof))))
     (implies (not (mm-failp obs))
              (and (equal (nth 2 obs) (ep-read-only-sha256 sha binding))
                   (equal (nth 3 obs) (ep-read-only-raw-digest sha shake
                                      (ep-derivation-address :sm-bits (nth 2 obs) 0))))))
   :rule-classes nil
   :hints (("Goal"
            :in-theory (union-theories (theory 'ground-zero)
                         '(ep-read-only-device-observation ep-logical-device-address mm-failp))))))

(defthm ep-public-accepted-field-eph-binding-reads
  (let* ((record (ep-public-accepted-fields sha shake registry issuers request presentation p))
         (eph (ep-accepted-field :eph record))
         (pr (ep-accepted-field :proof eph))
         (inner (ep-accepted-field :inner-sha eph))
         (root (ep-accepted-field :root eph))
         (address (ep-root-input-with-digest inner (ep-pr-k-oct pr) (ep-pr-tr-ann pr)
                    (ep-pr-oc-first-oct pr) (ep-pr-link-oct pr) (ep-pr-sm-first-oct pr))))
    (implies (consp record)
             (and (equal root (ep-read-only-sha256 sha address))
                  (equal (ep-accepted-field :sm-raw eph)
                         (ep-read-only-raw-digest sha shake (ep-derivation-address :sm-bits root 0))))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-public-accepted-fields-source-accepts ep-public-accepted-eph-prepared-rows
                 ep-accepted-field-device-observation-available
                 (:instance ep-source-observation-root-and-sm-block
                   (target (nth 2 (nth 3 (ep-prepare-public-device-operands sha shake issuers request presentation p))))
                   (proof (nth 0 (nth 3 (ep-prepare-public-device-operands sha shake issuers request presentation p))))))
           :in-theory (union-theories (theory 'ground-zero)
                        '(ep-public-device-slot-registered-p ep-public-accepted-fields ep-public-selected-eph-fields
                          ep-accepted-field (:definition assoc-equal))))))

(defthm ep-public-accepted-field-eph-comparison-counts
  (let* ((record (ep-public-accepted-fields sha shake registry issuers request presentation p))
         (eph (ep-accepted-field :eph record))
         (pr (ep-accepted-field :proof eph)))
    (implies (consp record)
             (and (equal (len (ep-accepted-field :transfer eph)) (len (ep-pr-entries pr)))
                  (equal (len (ep-accepted-field :sm eph)) *ep-sm-rounds*))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-public-accepted-field-eph-public-words)
           :in-theory (union-theories (theory 'ground-zero)
                        '(ep-public-accepted-fields ep-public-selected-eph-fields ep-accepted-field
                          (:definition assoc-equal) ep-public-eph-transfer-fields-length
                          ep-public-eph-sm-fields-length)))))

(defthm ep-public-accepted-field-eph-sm-scale
  (let* ((record (ep-public-accepted-fields sha shake registry issuers request presentation p))
         (eph (ep-accepted-field :eph record))
         (proof (ep-accepted-field :proof eph))
         (rows (ep-accepted-field :sm eph))
         (alpha (nth 1 (nth i (ep-pr-sm proof)))))
    (implies (and (consp record) (natp i) (< i (len rows)))
             (equal (car (nth i rows))
                    (ep-from-ecurve (ep-p256-source-natural-scale
                      (mod alpha *ep-p256-n*) (ep-to-ecurve (ep-pr-k proof)))))))
  :rule-classes nil
  :hints (("Goal"
           :use ep-public-accepted-field-eph-sm-at
           :in-theory (union-theories (theory 'minimal-theory) '(ep-p256-source-normalized-scale)))))

(local
 (defthm ep-read-only-prepared-h-point-integer
   (let* ((inputs (ep-read-only-prepare-device sha shake ec view params proof bits))
          (sig-r (nth 4 inputs))
          (h-msg (nth 3 inputs)))
     (implies (not (mm-failp inputs))
              (equal (nth 5 inputs)
                     (ep-from-ecurve (ep-p256-source-natural-scale
                      (mod (* h-msg (mod (expt sig-r (- *ep-p256-n* 2)) *ep-p256-n*)) *ep-p256-n*)
                      (ep-to-ecurve *ep-p256-generator*))))))
   :rule-classes nil
   :hints (("Goal"
            :use (ep-public-eph-read-only-prepared-rows
                  (:instance ep-p256-source-prepared-link-scale-integer
                    (decoded (ep-decode-params params))
                    (pr (ep-parse-ecdsa-pop-proof proof bits (nth 2 (ep-decode-params params))
                           (nth 3 (ep-decode-params params)) (nth 4 (ep-decode-params params))))
                    (msg (ep-device-message-from-proof ec view params
                            (ep-parse-ecdsa-pop-proof proof bits (nth 2 (ep-decode-params params))
                              (nth 3 (ep-decode-params params)) (nth 4 (ep-decode-params params)))))))
            :in-theory (union-theories (theory 'ground-zero)
                         '(ep-read-only-prepare-device ep-p256-point-p ep-affine-point-p mm-failp))))))

(local
 (defthm ep-accepted-field-device-h-point-integer
   (let* ((device (ep-prepare-public-device-operands sha shake issuers request presentation p))
          (inputs (nth 3 device))
          (sig-r (nth 4 inputs))
          (h-msg (nth 3 inputs)))
     (implies (consp (ep-public-accepted-fields sha shake registry issuers request presentation p))
              (equal (nth 5 inputs)
                     (ep-from-ecurve (ep-p256-source-natural-scale
                      (mod (* h-msg (mod (expt sig-r (- *ep-p256-n* 2)) *ep-p256-n*)) *ep-p256-n*)
                      (ep-to-ecurve *ep-p256-generator*))))))
   :rule-classes nil
   :hints (("Goal" :use (ep-accepted-field-device-inputs-available
                         (:instance ep-read-only-prepared-h-point-integer
                           (ec (a7-env-context (a7-req-nonce request)
                                  (nth 0 (ep-public-verifier-statements sha issuers request
                                            (a7-parse-presentation presentation issuers request))) p))
                           (view (nth p (nth 1 (ep-public-verifier-statements sha issuers request
                                            (a7-parse-presentation presentation issuers request)))))
                           (params (a7-pe-params (nth p (a7-req-plugins request))))
                           (proof (nth p (nth 1 (a7-parse-presentation presentation issuers request))))
                           (bits (ep-ecdsa-pop-check-request
                                   (a7-cv-attribute (nth p (nth 1 (ep-public-verifier-statements sha issuers request
                                                         (a7-parse-presentation presentation issuers request)))))
                                   (a7-pe-params (nth p (a7-req-plugins request)))))))
                   :in-theory (union-theories (theory 'ground-zero)
                                '(ep-prepare-public-device-operands mm-failp))))))

;; Use the concrete prepared representative and nonce residue for the
;; source integer scale. This is the point consumed by the link check.
(defthm ep-public-accepted-field-eph-h-point-scale
  (let* ((record (ep-public-accepted-fields sha shake registry issuers request presentation p))
         (eph (ep-accepted-field :eph record))
         (h-msg (ep-accepted-field :h-msg eph))
         (sig-r (ep-accepted-field :sig-r eph)))
    (implies (consp record)
             (equal (ep-accepted-field :h-point eph)
                    (ep-from-ecurve (ep-p256-source-natural-scale
                      (mod (* h-msg (mod (expt sig-r (- *ep-p256-n* 2)) *ep-p256-n*)) *ep-p256-n*)
                      (ep-to-ecurve *ep-p256-generator*))))))
  :rule-classes nil
  :hints (("Goal" :use ep-accepted-field-device-h-point-integer
                  :in-theory (union-theories (theory 'ground-zero)
                               '(ep-public-accepted-fields ep-public-selected-eph-fields
                                 ep-accepted-field (:definition assoc-equal))))))

(defthm ep-public-accepted-field-bbs-cd5
  (let* ((record (ep-public-accepted-fields sha shake registry issuers request presentation p))
         (bbs (ep-accepted-field :bbs record))
         (proof (ep-accepted-field :proof bbs)))
    (implies (and (consp record) (mm-octetsp presentation))
             (and (equal (ep-cd5-source-frame proof) (ep-accepted-field :proof-wire bbs))
                  (in-g1 (ep-cd5-source-first proof)) (nonidentity (ep-cd5-source-first proof))
                  (in-g1 (nth 8 proof)) (nonidentity (nth 8 proof))
                  (ep-cd5-positive-scalars-p (ep-cd5-source-responses proof))
                  (ep-cd5-positive-scalars-p (ep-cd5-source-openings proof)))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-public-accepted-fields-source-accepts
                 (:instance ep-public-accepted-cd5-source-words (k (ep-bbs-wire-at-selected k))))
           :in-theory (union-theories (theory 'ground-zero)
                        '(ep-public-device-slot-registered-p ep-public-accepted-fields ep-public-selected-bbs-fields
                          ep-accepted-field (:definition assoc-equal))))))

(defthm ep-public-accepted-field-bbs-issuer-wire
  (let* ((record (ep-public-accepted-fields sha shake registry issuers request presentation p))
         (bbs (ep-accepted-field :bbs record))
         (point (ep-accepted-field :issuer-point bbs))
         (wire (ep-accepted-field :issuer-wire bbs)))
    (implies (consp record)
             (and (equal (len wire) 96)
                  (equal point (mm-octets-to-point-e2 wire))
                  (equal (mm-subgroup-check-g2 point) :valid)
                  (not (equal point (mm-g2-identity)))
                  (equal (mm-point-to-octets-e2 point) wire))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-public-accepted-fields-source-accepts
                 (:instance ep-public-accepted-bbs-issuer-and-generators (k (ep-bbs-wire-at-selected k))))
           :in-theory (union-theories (theory 'ground-zero)
                        '(ep-public-device-slot-registered-p ep-public-accepted-fields ep-public-selected-bbs-fields
                          ep-prepare-public-bbs-operands ep-accepted-field (:definition assoc-equal))))))

(defthm ep-accepted-observation-at-original-device-key
   (let* ((device (ep-prepare-public-device-operands sha shake issuers request presentation p))
          (inputs (nth 3 device)))
     (implies (consp (ep-public-accepted-fields sha shake registry issuers request presentation p))
              (not (mm-failp (ep-read-only-device-observation sha shake
                       (ep-logical-device-address (nth 2 inputs) (nth 0 inputs)))))))
   :rule-classes nil
   :hints (("Goal" :use ep-accepted-field-device-observation-available :in-theory (theory 'minimal-theory))))

(local
 (defthm ep-read-only-prepared-link-nonzero
   (let ((inputs (ep-read-only-prepare-device sha shake ec view params proof bits)))
     (implies (not (mm-failp inputs))
              (and (not (equal (nth 3 inputs) 0)) (not (equal (nth 4 inputs) 0)))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance ep-p256-source-prepared-link-scale
                    (decoded (ep-decode-params params))
                    (pr (ep-parse-ecdsa-pop-proof proof bits (nth 2 (ep-decode-params params))
                           (nth 3 (ep-decode-params params)) (nth 4 (ep-decode-params params))))
                    (msg (ep-device-message-from-proof ec view params
                            (ep-parse-ecdsa-pop-proof proof bits (nth 2 (ep-decode-params params))
                              (nth 3 (ep-decode-params params)) (nth 4 (ep-decode-params params)))))))
            :in-theory (union-theories (theory 'ground-zero)
                         '(ep-read-only-prepare-device mm-failp))))))

(local
 (defthm ep-accepted-field-device-link-nonzero
   (let ((inputs (nth 3 (ep-prepare-public-device-operands sha shake issuers request presentation p))))
     (implies (consp (ep-public-accepted-fields sha shake registry issuers request presentation p))
              (and (not (equal (nth 3 inputs) 0)) (not (equal (nth 4 inputs) 0)))))
   :rule-classes nil
   :hints (("Goal" :use (ep-accepted-field-device-inputs-available
                         (:instance ep-read-only-prepared-link-nonzero
                           (ec (a7-env-context (a7-req-nonce request)
                                  (nth 0 (ep-public-verifier-statements sha issuers request
                                            (a7-parse-presentation presentation issuers request))) p))
                           (view (nth p (nth 1 (ep-public-verifier-statements sha issuers request
                                            (a7-parse-presentation presentation issuers request)))))
                           (params (a7-pe-params (nth p (a7-req-plugins request))))
                           (proof (nth p (nth 1 (a7-parse-presentation presentation issuers request))))
                           (bits (ep-ecdsa-pop-check-request
                                   (a7-cv-attribute (nth p (nth 1 (ep-public-verifier-statements sha issuers request
                                                         (a7-parse-presentation presentation issuers request)))))
                                   (a7-pe-params (nth p (a7-req-plugins request)))))))
                   :in-theory (union-theories (theory 'ground-zero)
                                '(ep-prepare-public-device-operands mm-failp))))))

;; Record the actual scalar guards used in preparing H. In the native
;; field interpretation these guards force a nonidentity generator scale.
(defthm ep-public-accepted-field-eph-link-nonzero
  (let* ((record (ep-public-accepted-fields sha shake registry issuers request presentation p))
         (eph (ep-accepted-field :eph record)))
    (implies (consp record)
             (and (not (equal (ep-accepted-field :h-msg eph) 0))
                  (not (equal (ep-accepted-field :sig-r eph) 0)))))
  :rule-classes nil
  :hints (("Goal" :use ep-accepted-field-device-link-nonzero
                  :in-theory (union-theories (theory 'ground-zero)
                               '(ep-public-accepted-fields ep-public-selected-eph-fields
                                 ep-accepted-field (:definition assoc-equal))))))
