; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "socket-public-verifier-loop")
(include-book "socket-p256-scale-normalized")
(include-book "proof-framing")
(include-book "point-framing")

;; The successful read-only preparation returns the exact original parse and
;; observation values. None of the four equations is evaluated here.
(defthm ep-public-eph-device-inputs-rows
  (let* ((inputs (ep-read-only-device-inputs sha shake msg pr decoded bits))
         (key (ep-logical-device-address msg pr))
         (obs (ep-read-only-device-observation sha shake key)))
    (implies (not (mm-failp inputs))
             (and (not (mm-failp obs))
                  (equal (nth 0 inputs) pr)
                  (equal (nth 1 inputs) decoded)
                  (equal (nth 2 inputs) msg)
                  (equal (nth 3 inputs) (nth 1 obs))
                  (equal (nth 4 inputs) (mod (car (ep-pr-k pr)) *ep-p256-n*))
                  (equal (nth 6 inputs) (nth 2 obs))
                  (equal (nth 7 inputs) (ep-read-only-ecdsa-pop-challenges
                              sha shake (nth 2 obs) (* 2 (ep-limbs-per-coordinate bits) (nth 2 decoded))
                              (nth 3 decoded) (nth 1 decoded))))))
  :rule-classes nil
  :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
     '(ep-read-only-device-inputs mm-failp)))))

(defthm ep-public-eph-prepare-device-rows
  (let* ((decoded (ep-decode-params params))
         (pr (ep-parse-ecdsa-pop-proof proof bits (nth 2 decoded) (nth 3 decoded) (nth 4 decoded)))
         (msg (ep-device-message-from-proof ec view params pr))
         (prepared (ep-read-only-prepare-device sha shake ec view params proof bits)))
    (implies (not (mm-failp prepared))
             (and (not (eq pr :invalid))
                  (equal (nth 0 decoded) 1)
                  (equal prepared (ep-read-only-device-inputs sha shake msg pr decoded bits)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
     '(ep-read-only-prepare-device mm-failp)))))

(local
 (defthm ep-eph-sm-rounds-result-symbol
   (symbolp (ep-verify-sm-rounds k-point c-w rounds bits es))
   :rule-classes :type-prescription
   :hints (("Goal" :induct (ep-verify-sm-rounds k-point c-w rounds bits es)
                    :in-theory (union-theories (theory 'ground-zero) '(ep-verify-sm-rounds))))))

;; A returned message comes from the actual checked device equations. This
;; also rules out preparation failure at either level of the retained tuple.
(defthm ep-public-eph-checked-device-rows
  (let ((inputs (nth 3 device)))
    (implies (equal (ep-check-public-device-operands device) (list (nth 2 inputs)))
             (and (not (mm-failp device))
                  (not (mm-failp inputs))
                  (eq (ep-device-equations-at-inputs inputs (nth 1 device) (nth 2 device)) :valid))))
  :rule-classes nil
  :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
     '(ep-check-public-device-operands ep-device-equations-at-inputs mm-failp (:type-prescription ep-eph-sm-rounds-result-symbol))))))

;; The projections retain the full envelope built by public-table verification,
;; the selected registered view and the original plugin proof bytes.
(defthm ep-public-eph-selected-device-rows
  (let* ((pe (nth p (a7-req-plugins request)))
         (parsed (a7-parse-presentation presentation issuers request))
         (statements (ep-public-verifier-statements sha issuers request parsed))
         (env (nth 0 statements))
         (view (nth p (nth 1 statements)))
         (proof (nth p (nth 1 parsed)))
         (params (a7-pe-params pe))
         (bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params))
         (device (ep-prepare-public-device-operands sha shake issuers request presentation p)))
    (implies (not (mm-failp device))
             (equal device (list env view bits
              (ep-read-only-prepare-device sha shake (a7-env-context (a7-req-nonce request) env p)
               view params proof bits)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
     '(ep-prepare-public-device-operands mm-failp)))))

(local
 (defthm ep-public-eph-parsed-nonce-decode
   (let ((pr (ep-parse-ecdsa-pop-proof proof bits reps b-c b-f)))
     (implies (not (eq pr :invalid))
              (equal (ep-p256-decompress (ep-pr-k-oct pr)) (ep-pr-k pr))))
   :rule-classes nil
   :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
      '(ep-parse-ecdsa-pop-proof ep-pr-k-oct ep-pr-k))))))

(defthm ep-public-eph-read-only-prepared-rows
  (let* ((d (ep-decode-params params))
         (pr (ep-parse-ecdsa-pop-proof proof bits (nth 2 d) (nth 3 d) (nth 4 d)))
         (msg (ep-device-message-from-proof ec view params pr))
         (obs (ep-read-only-device-observation sha shake (ep-logical-device-address msg pr)))
         (inputs (ep-read-only-prepare-device sha shake ec view params proof bits)))
    (implies (not (mm-failp inputs))
             (and (equal (nth 0 inputs) pr)
                  (equal (nth 1 inputs) d)
                  (equal (nth 2 inputs) msg)
                  (equal (nth 0 d) 1)
                  (equal (ep-frame-parsed-proof pr bits (nth 3 d) (nth 4 d)) proof)
                  (ep-p256-point-p (ep-pr-k pr))
                  (equal (ep-pr-k-oct pr) (ep-frame-finite-point (ep-pr-k pr)))
                  (equal (len (ep-pr-sm pr)) *ep-sm-rounds*)
                  (equal (nth 3 inputs) (mod (mm-os2ip (ep-read-only-sha256 sha msg)) *ep-p256-n*))
                  (equal (nth 4 inputs) (mod (car (ep-pr-k pr)) *ep-p256-n*))
                  (equal (nth 6 inputs) (nth 2 obs))
                  (equal (nth 7 inputs) (ep-read-only-ecdsa-pop-challenges
                         sha shake (nth 2 obs) (* 2 (ep-limbs-per-coordinate bits) (nth 2 d))
                         (nth 3 d) (nth 1 d))))))
  :rule-classes nil
  :hints (("Goal" :use
           (ep-public-eph-prepare-device-rows
            (:instance ep-public-eph-device-inputs-rows
              (pr (ep-parse-ecdsa-pop-proof proof bits (nth 2 (ep-decode-params params))
                    (nth 3 (ep-decode-params params)) (nth 4 (ep-decode-params params))))
              (decoded (ep-decode-params params))
              (msg (ep-device-message-from-proof ec view params
                    (ep-parse-ecdsa-pop-proof proof bits (nth 2 (ep-decode-params params))
                     (nth 3 (ep-decode-params params)) (nth 4 (ep-decode-params params))))))
            (:instance ep-parse-ecdsa-pop-proof-reframe
              (reps (nth 2 (ep-decode-params params))) (b-c (nth 3 (ep-decode-params params)))
              (b-f (nth 4 (ep-decode-params params))))
            (:instance ep-parse-proof-shape
              (reps (nth 2 (ep-decode-params params))) (b-c (nth 3 (ep-decode-params params)))
              (b-f (nth 4 (ep-decode-params params))))
            (:instance ep-public-eph-parsed-nonce-decode
              (reps (nth 2 (ep-decode-params params))) (b-c (nth 3 (ep-decode-params params)))
              (b-f (nth 4 (ep-decode-params params))))
            (:instance ep-p256-decompress-reframe
              (octets (ep-pr-k-oct (ep-parse-ecdsa-pop-proof proof bits (nth 2 (ep-decode-params params))
                        (nth 3 (ep-decode-params params)) (nth 4 (ep-decode-params params))))))
            (:instance ep-p256-source-signing-representative
              (pr (ep-parse-ecdsa-pop-proof proof bits (nth 2 (ep-decode-params params))
                    (nth 3 (ep-decode-params params)) (nth 4 (ep-decode-params params))))
              (msg (ep-device-message-from-proof ec view params
                    (ep-parse-ecdsa-pop-proof proof bits (nth 2 (ep-decode-params params))
                     (nth 3 (ep-decode-params params)) (nth 4 (ep-decode-params params)))))))
           :in-theory (union-theories (theory 'ground-zero) '(ep-p256-point-p ep-affine-point-p)))))


(local
 (defthm ep-public-eph-sm-round-alpha
   (let ((round (mv-nth 0 (ep-read-sm-round input))))
     (implies (not (eq round :invalid))
              (and (natp (nth 1 round))
                   (< (nth 1 round) *ep-p256-n*))))
   :hints (("Goal" :in-theory (e/d (ep-read-sm-round a7-read-uint)
              (a7-read ep-parse-tom-points ep-parse-scalars mm-os2ip))))))

(local
 (defun ep-public-eph-sm-alpha-induct (i count input)
   (declare (xargs :measure (nfix count)))
   (if (or (zp i) (zp count))
       input
     (mv-let (round first rest) (ep-read-sm-round input)
       (declare (ignore round first))
       (ep-public-eph-sm-alpha-induct (1- i) (1- count) rest)))))

(local
 (defthm ep-public-eph-sm-rows-alpha
   (let ((rounds (mv-nth 0 (ep-read-sm-rounds count input))))
     (implies (and (not (eq rounds :invalid)) (natp i) (< i (len rounds)))
              (and (natp (nth 1 (nth i rounds)))
                   (< (nth 1 (nth i rounds)) *ep-p256-n*))))
   :hints (("Goal" :induct (ep-public-eph-sm-alpha-induct i count input)
                    :expand ((ep-read-sm-rounds count input))
                    :in-theory (e/d (ep-read-sm-rounds) (ep-read-sm-round))))))

;; This is the range of the actual original integer used in each retained
;; round. `ep-frame-parsed-proof` places that same integer in its 32-byte slot.
(defthm ep-public-eph-parsed-sm-alpha
  (let* ((pr (ep-parse-ecdsa-pop-proof proof bits reps b-c b-f))
         (rounds (ep-pr-sm pr)))
    (implies (and (not (eq pr :invalid)) (natp i) (< i (len rounds)))
             (and (natp (nth 1 (nth i rounds)))
                  (< (nth 1 (nth i rounds)) *ep-p256-n*))))
  :rule-classes nil
  :hints (("Goal" :in-theory (e/d (ep-parse-ecdsa-pop-proof ep-pr-sm)
     (a7-read a7-read-uint a7-read-u16 a7-at-end mm-octetsp ep-p256-decompress
      ep-parse-tom-points ep-read-transfer-entries ep-read-point-scalar-block ep-read-sm-rounds)))))

;; Exact tuple obtained on the actual full public-table acceptance event.
;; The proof parser reconstructs precisely the original selected EPH word.
(defthm ep-public-accepted-eph-prepared-rows
  (let* ((pe (nth p (a7-req-plugins request)))
         (k (a7-pe-credential pe))
         (parsed (a7-parse-presentation presentation issuers request))
         (proof (nth p (nth 1 parsed)))
         (params (a7-pe-params pe))
         (device (ep-prepare-public-device-operands sha shake issuers request presentation p))
         (env (nth 0 device))
         (view (nth 1 device))
         (bits (nth 2 device))
         (inputs (nth 3 device))
         (pr (nth 0 inputs))
         (decoded (nth 1 inputs))
         (msg (nth 2 inputs))
         (ec (a7-env-context (a7-req-nonce request) env p))
         (obs (ep-read-only-device-observation sha shake (ep-logical-device-address msg pr))))
    (implies (and (ep-public-presentation-accepts sha shake registry issuers request presentation)
                  (natp p) (< p (len (a7-req-plugins request)))
                  (natp k) (< k (len issuers))
                  (equal (a7-pe-plugin-id pe) *a7-plugin-id-device-binding*))
             (and (eq (ep-device-equations-at-inputs inputs view bits) :valid)
                  (equal (nth 0 decoded) 1)
                  (equal decoded (ep-decode-params params))
                  (equal pr (ep-parse-ecdsa-pop-proof proof bits (nth 2 decoded) (nth 3 decoded) (nth 4 decoded)))
                  (equal (ep-frame-parsed-proof pr bits (nth 3 decoded) (nth 4 decoded)) proof)
                  (ep-p256-point-p (ep-pr-k pr))
                  (equal (ep-pr-k-oct pr) (ep-frame-finite-point (ep-pr-k pr)))
                  (equal (len (ep-pr-sm pr)) *ep-sm-rounds*)
                  (equal msg (ep-device-message-from-proof ec view params pr))
                  (equal (nth 3 inputs) (mod (mm-os2ip (ep-read-only-sha256 sha msg)) *ep-p256-n*))
                  (equal (nth 4 inputs) (mod (car (ep-pr-k pr)) *ep-p256-n*))
                  (equal (nth 6 inputs) (nth 2 obs))
                  (equal (nth 7 inputs) (ep-read-only-ecdsa-pop-challenges
                         sha shake (nth 2 obs) (* 2 (ep-limbs-per-coordinate bits) (nth 2 decoded))
                         (nth 3 decoded) (nth 1 decoded))))))
  :rule-classes nil
  :hints (("Goal" :use
           (ep-public-full-acceptance-selected-operands
            (:instance ep-public-eph-checked-device-rows
              (device (ep-prepare-public-device-operands sha shake issuers request presentation p)))
            ep-public-eph-selected-device-rows
            (:instance ep-public-eph-read-only-prepared-rows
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
           :in-theory (theory 'ground-zero))))
