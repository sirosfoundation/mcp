; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-public-full-read-support")
(include-book "socket-public-bbs-address")
(include-book "socket-public-eph-equation-calls")

;; The exported record uses keyword alists. Point values are the original
;; source representation, including its identity cases. The public tables
;; retain their original first-matching (octet-key . octet-reply) entries.
(defun ep-accepted-field (field record)
  (cdr (assoc-equal field record)))

(defun ep-public-selected-bbs-fields (sha issuers request presentation p)
  (ep-bbs-wire-at-selected
   (ep-bbs-wire-terms
    (let ((bbs (ep-prepare-public-bbs-operands sha issuers request presentation p)))
      (list (cons :issuer-wire pk)
            (cons :issuer-point (nth 2 bbs))
            (cons :header header)
            (cons :presentation-header ph)
            (cons :proof-wire proof)
            (cons :proof pr)
            (cons :signature-p1 (mm-g1-p1))
            (cons :signature-q1 q1)
            (cons :signature-h hs)
            (cons :commitment-generators (mm-commitment-generators *mm-api-id*))
            (cons :disclosure-indexes di)
            (cons :committed-indexes ci)
            (cons :disclosures ms)
            (cons :outer-commitments commitments)
            (cons :domain domain)
            (cons :domain-address (car (ep-domain-preimage pk q1 hs header)))
            (cons :challenge-address (nth 3 bbs))
            (cons :challenge (nth 4 bbs))
            (cons :recomputed rec))))))

(defun ep-public-eph-transfer-fields (i count inputs view bits)
  (if (zp count)
      nil
    (cons (ep-public-eph-transfer-comparisons-at inputs view bits i)
          (ep-public-eph-transfer-fields (1+ (nfix i)) (1- count) inputs view bits))))

(defun ep-public-eph-sm-field-at (inputs i)
  (let* ((proof (nth 0 inputs))
         (round (nth i (ep-pr-sm proof))))
    (list (ep-p256-scale (ep-pr-k proof) (nth 1 round))
          (ep-public-eph-sm-comparisons-at inputs i))))

(defun ep-public-eph-sm-fields (i count inputs)
  (if (zp count)
      nil
    (cons (ep-public-eph-sm-field-at inputs i)
          (ep-public-eph-sm-fields (1+ (nfix i)) (1- count) inputs))))

(defun ep-public-selected-eph-fields (sha shake request p parsed device)
  (let* ((entry (nth p (a7-req-plugins request)))
         (inputs (nth 3 device))
         (proof (nth 0 inputs))
         (view (nth 1 device))
         (bits (nth 2 device))
         (obs (ep-read-only-device-observation
               sha shake (ep-logical-device-address (nth 2 inputs) proof))))
    (list (cons :wire (nth p (nth 1 parsed)))
          (cons :params (a7-pe-params entry))
          (cons :decoded-params (nth 1 inputs))
          (cons :bits bits)
          (cons :view view)
          (cons :proof proof)
          (cons :h-msg (nth 3 inputs))
          (cons :sig-r (nth 4 inputs))
          (cons :h-point (nth 5 inputs))
          (cons :root (nth 6 inputs))
          (cons :challenges (nth 7 inputs))
          (cons :inner-sha (nth 0 obs))
          (cons :sm-raw (nth 3 obs))
          (cons :transfer (ep-public-eph-transfer-fields 0 (len (ep-pr-entries proof)) inputs view bits))
          (cons :curve (ep-public-eph-curve-comparisons inputs bits))
          (cons :link (ep-public-eph-link-comparisons inputs bits))
          (cons :sm (ep-public-eph-sm-fields 0 (len (ep-pr-sm proof)) inputs)))))

;; Project the accepted execution on the same pair of source tables.
;; All original request, credential and plugin vetoes control this result.
(defun ep-public-accepted-fields (sha shake registry issuers request presentation p)
  (let ((result (ep-public-full-reader sha shake registry issuers request presentation p)))
    (if (not (consp result))
        :invalid
      (let* ((parsed (a7-parse-presentation presentation issuers request))
             (entry (nth p (a7-req-plugins request)))
             (device (ep-prepare-public-device-operands sha shake issuers request presentation p))
             (support (ep-public-full-reader-support sha shake issuers request presentation p)))
        (list (cons :target (car result))
              (cons :presentation presentation)
              (cons :nonce (a7-req-nonce request))
              (cons :context (a7-request-context request))
              (cons :credential-index (a7-pe-credential entry))
              (cons :plugin-index p)
              (cons :credentials (nth 0 parsed))
              (cons :plugin-proofs (nth 1 parsed))
              (cons :envelope (nth 0 device))
              (cons :bbs (ep-public-selected-bbs-fields sha issuers request presentation p))
              (cons :eph (ep-public-selected-eph-fields sha shake request p parsed device))
              (cons :sha-cells (ep-retain-read-cells (car support) sha))
              (cons :shake-cells (ep-retain-read-cells (cadr support) shake)))))))

(defun ep-accepted-fields-result (record)
  (if (consp record) (list (ep-accepted-field :target record)) :invalid))

(defthm ep-public-accepted-fields-result
  (equal (ep-accepted-fields-result (ep-public-accepted-fields sha shake registry issuers request presentation p))
         (ep-public-full-reader sha shake registry issuers request presentation p))
  :rule-classes nil
  :hints (("Goal" :use ep-public-full-reader-result
                  :in-theory (union-theories (theory 'minimal-theory)
                             '(ep-public-accepted-fields ep-accepted-fields-result ep-accepted-field
                               (:executable-counterpart equal) (:definition assoc-equal)
                               consp car-cons cdr-cons)))))

(defthm ep-public-accepted-fields-target
  (let ((record (ep-public-accepted-fields sha shake registry issuers request presentation p)))
    (iff (and (consp record) (equal (ep-accepted-field :target record) target))
         (equal (ep-public-full-reader sha shake registry issuers request presentation p) (list target))))
  :rule-classes nil
  :hints (("Goal" :use ep-public-accepted-fields-result
                  :in-theory (union-theories (theory 'minimal-theory)
                             '(ep-accepted-fields-result car-cons (:executable-counterpart equal))))))

(defthm ep-public-reader-on-accepted-fields-cells
  (let ((record (ep-public-accepted-fields sha shake registry issuers request presentation p)))
    (implies (consp record)
             (equal (ep-public-full-reader (ep-accepted-field :sha-cells record)
                      (ep-accepted-field :shake-cells record) registry issuers request presentation p)
                    (list (ep-accepted-field :target record)))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-public-full-reader-on-retained-cells ep-public-full-reader-result)
           :in-theory (union-theories (theory 'minimal-theory)
                        '(ep-public-accepted-fields ep-accepted-field (:definition assoc-equal)
                          consp cdr-cons car-cons (:executable-counterpart equal))))))
