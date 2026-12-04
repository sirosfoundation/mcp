; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-public-envelope-rows")
(include-book "../envelope/read-framing")
(local (include-book "kestrel/lists-light/append" :dir :system))
(local (include-book "kestrel/lists-light/true-list-fix" :dir :system))

;; The wire shape used by the native presentation parser. These frames
;; preserve raw proof and disclosure bytes without evaluating the points.
(defun ep-frame-wire-var (width value)
  (append (mm-i2osp (len value) width) value))

(local
 (defthm ep-read-var-success-framing
   (let ((value (mv-nth 0 (a7-read-var width bound input)))
         (suffix (mv-nth 1 (a7-read-var width bound input))))
     (implies (and (mm-octetsp input) (not (equal value :invalid)))
              (and (mm-octetsp value) (mm-octetsp suffix) (<= (len value) bound)
                   (equal (append (ep-frame-wire-var width value) suffix) input))))
   :rule-classes nil
   :hints (("Goal" :use ((:instance a7-read-uint-framing)
                         (:instance a7-read-octets-framing
                                    (width (mv-nth 0 (a7-read-uint width input)))
                                    (input (mv-nth 1 (a7-read-uint width input)))))
            :in-theory (union-theories (theory 'ground-zero)
                        '(a7-read-var ep-frame-wire-var acl2::append-associative))))))

(defun ep-frame-wire-disclosures (values)
  (if (endp values) nil
    (append (ep-frame-wire-var 4 (car values)) (ep-frame-wire-disclosures (cdr values)))))

(defun ep-wire-disclosures-fit-p (values)
  (if (endp values) (null values)
    (and (mm-octetsp (car values)) (<= (len (car values)) *a7-max-attr-len*)
         (ep-wire-disclosures-fit-p (cdr values)))))

(local
 (defthm ep-parse-disclosed-wire-framing
   (let* ((result (a7-parse-disclosed count input))
          (values (car result))
          (suffix (cadr result)))
     (implies (and (mm-octetsp input) (natp count) (not (equal result :invalid)))
              (and (equal (len values) count)
                   (ep-wire-disclosures-fit-p values) (mm-octetsp suffix)
                   (equal (append (ep-frame-wire-disclosures values) suffix) input))))
   :rule-classes nil
   :hints (("Goal" :induct (a7-parse-disclosed count input)
            :in-theory (union-theories (theory 'ground-zero)
                        '(a7-parse-disclosed ep-frame-wire-disclosures ep-wire-disclosures-fit-p
                          acl2::append-associative a7-read-var32 natp len)))
           ("Subgoal *1/4" :use (:instance ep-read-var-success-framing
                                         (width 4) (bound *a7-max-attr-len*))))))

(defun ep-frame-wire-credentials (pcs)
  (if (endp pcs) nil
    (let* ((pc (car pcs))
           (values (a7-pc-disclosed pc))
           (proof (a7-pc-bbs-proof pc)))
      (append (mm-i2osp (len values) 2)
              (ep-frame-wire-disclosures values)
              (ep-frame-wire-var 4 proof)
              (ep-frame-wire-credentials (cdr pcs))))))

(defun ep-wire-credentials-fit-p (pcs)
  (if (endp pcs) (null pcs)
    (let* ((pc (car pcs))
           (values (a7-pc-disclosed pc))
           (proof (a7-pc-bbs-proof pc)))
      (and (< (len values) 65536) (ep-wire-disclosures-fit-p values)
           (mm-octetsp proof) (<= (len proof) *a7-max-bbs-proof*)
           (ep-wire-credentials-fit-p (cdr pcs))))))

(local
 (defthm ep-parse-credentials-wire-framing
   (let* ((result (a7-parse-credentials k issuers request input))
          (pcs (car result))
          (suffix (cadr result)))
     (implies (and (mm-octetsp input) (not (equal result :invalid)))
              (and (equal (len pcs) (len issuers))
                   (ep-wire-credentials-fit-p pcs) (mm-octetsp suffix)
                   (equal (append (ep-frame-wire-credentials pcs) suffix) input))))
   :rule-classes nil
   :hints (("Goal" :induct (a7-parse-credentials k issuers request input)
            :in-theory (union-theories (theory 'ground-zero)
                        '(a7-parse-credentials ep-frame-wire-credentials ep-wire-credentials-fit-p
                          a7-pc-disclosed a7-pc-bbs-proof a7-read-u16 a7-read-var32
                          acl2::append-associative natp len)))
           ("Subgoal *1/7" :use
            ((:instance a7-read-uint-framing (width 2))
             (:instance ep-parse-disclosed-wire-framing
                        (count (mv-nth 0 (a7-read-u16 input)))
                        (input (mv-nth 1 (a7-read-u16 input))))
             (:instance ep-read-var-success-framing
                        (width 4) (bound *a7-max-bbs-proof*)
                        (input (cadr (a7-parse-disclosed (mv-nth 0 (a7-read-u16 input))
                                                        (mv-nth 1 (a7-read-u16 input)))))))))))

(defun ep-frame-wire-plugins (entries proofs)
  (if (endp entries) nil
    (append (ep-frame-wire-var 1 (a7-pe-plugin-id (car entries)))
            (ep-frame-wire-var 4 (car proofs))
            (ep-frame-wire-plugins (cdr entries) (cdr proofs)))))

(defun ep-wire-plugins-fit-p (entries proofs)
  (if (endp entries) (null proofs)
    (let ((id (a7-pe-plugin-id (car entries))) (proof (car proofs)))
      (and (consp proofs) (mm-octetsp id) (<= (len id) *a7-max-plugin-id-len*)
           (mm-octetsp proof) (<= (len proof) *a7-max-plugin-proof*)
           (ep-wire-plugins-fit-p (cdr entries) (cdr proofs))))))

(local
 (defun ep-wire-plugins-not-invalid-p (entries)
   (if (endp entries) t
     (and (not (equal (a7-pe-plugin-id (car entries)) :invalid))
          (ep-wire-plugins-not-invalid-p (cdr entries))))))

(local
 (defthm ep-wire-plugins-not-invalid-p-of-request
   (implies (a7-plugins-ok entries prev issuers)
            (ep-wire-plugins-not-invalid-p entries))
   :hints (("Goal" :induct (a7-plugins-ok entries prev issuers)
            :in-theory (union-theories (theory 'ground-zero)
                        '(a7-plugins-ok ep-wire-plugins-not-invalid-p len))))))

(local
 (defthm ep-parse-plugins-wire-framing
   (let* ((result (a7-parse-plugin-proofs entries input))
          (proofs (car result))
          (suffix (cadr result)))
     (implies (and (mm-octetsp input) (ep-wire-plugins-not-invalid-p entries)
                   (not (equal result :invalid)))
              (and (equal (len proofs) (len entries))
                   (ep-wire-plugins-fit-p entries proofs) (mm-octetsp suffix)
                   (equal (append (ep-frame-wire-plugins entries proofs) suffix) input))))
   :rule-classes nil
   :hints (("Goal" :induct (a7-parse-plugin-proofs entries input)
            :in-theory (union-theories (theory 'ground-zero)
                        '(a7-parse-plugin-proofs ep-wire-plugins-not-invalid-p
                          ep-frame-wire-plugins ep-wire-plugins-fit-p a7-read-var8 a7-read-var32
                          acl2::append-associative len)))
           ("Subgoal *1/5" :use
            ((:instance ep-read-var-success-framing (width 1) (bound *a7-max-plugin-id-len*))
             (:instance ep-read-var-success-framing
                        (width 4) (bound *a7-max-plugin-proof*)
                        (input (mv-nth 1 (a7-read-var8 *a7-max-plugin-id-len* input)))))))))

(defun ep-frame-wire-presentation (request parsed)
  (let ((pcs (nth 0 parsed)) (proofs (nth 1 parsed)))
    (append *a7-magic*
            (mm-i2osp (len pcs) 1) (ep-frame-wire-credentials pcs)
            (mm-i2osp (len proofs) 1) (ep-frame-wire-plugins (a7-req-plugins request) proofs))))

(local
 (defthm ep-wire-at-end-empty
   (implies (mm-octetsp input) (equal (a7-at-end input) (equal input nil)))
   :hints (("Goal" :in-theory (union-theories (theory 'ground-zero) '(mm-octetsp a7-at-end acl2::unsigned-byte-listp))))))

(local
 (defthm ep-parse-presentation-wire-framing
   (let* ((parsed (a7-parse-presentation input issuers request))
          (pcs (nth 0 parsed))
          (proofs (nth 1 parsed))
          (entries (a7-req-plugins request)))
     (implies (and (mm-octetsp input) (ep-wire-plugins-not-invalid-p entries)
                   (not (equal parsed :invalid)))
              (and (<= (len input) *a7-max-presentation*)
                   (equal (len pcs) (len issuers))
                   (equal (len proofs) (len entries))
                   (ep-wire-credentials-fit-p pcs)
                   (ep-wire-plugins-fit-p entries proofs)
                   (equal (ep-frame-wire-presentation request parsed) input))))
   :rule-classes nil
   :hints
   (("Goal" :use
     ((:instance a7-read-octets-framing (width 5))
      (:instance a7-read-uint-framing (width 1) (input (mv-nth 1 (a7-read 5 input))))
      (:instance ep-parse-credentials-wire-framing (k 0)
                 (input (mv-nth 1 (a7-read-u8 (mv-nth 1 (a7-read 5 input))))))
      (:instance a7-read-uint-framing (width 1)
                 (input (cadr (a7-parse-credentials 0 issuers request
                                                    (mv-nth 1 (a7-read-u8 (mv-nth 1 (a7-read 5 input))))))))
      (:instance ep-parse-plugins-wire-framing (entries (a7-req-plugins request))
                 (input (mv-nth 1 (a7-read-u8 (cadr (a7-parse-credentials 0 issuers request
                                                (mv-nth 1 (a7-read-u8 (mv-nth 1 (a7-read 5 input)))))))))))
     :in-theory (union-theories (theory 'ground-zero)
                  '(a7-parse-presentation a7-read-u8 ep-frame-wire-presentation
                    ep-wire-at-end-empty acl2::append-associative acl2::append-of-nil-arg2
                    acl2::true-list-fix-when-true-listp (:type-prescription ep-frame-wire-plugins)))))))

;; On public full acceptance, the raw source rows and request plugin IDs
;; suffice to reconstruct the untouched presentation, with the exact bounds
;; of the native pure framing reader. No point equality is needed here.
(defthm ep-public-accepted-presentation-wire-framing
  (let* ((parsed (a7-parse-presentation presentation issuers request))
         (pcs (nth 0 parsed))
         (proofs (nth 1 parsed))
         (entries (a7-req-plugins request)))
    (implies (and (mm-octetsp presentation)
                  (ep-public-presentation-accepts sha shake registry issuers request presentation))
             (and (<= (len presentation) *a7-max-presentation*)
                  (<= 1 (len pcs)) (<= (len pcs) *a7-max-credentials*)
                  (equal (len pcs) (len issuers))
                  (equal (len proofs) (len entries)) (<= (len entries) *a7-max-plugins*)
                  (ep-wire-credentials-fit-p pcs) (ep-wire-plugins-fit-p entries proofs)
                  (equal (ep-frame-wire-presentation request parsed) presentation))))
  :rule-classes nil
  :hints (("Goal" :use (:instance ep-parse-presentation-wire-framing (input presentation))
           :in-theory (union-theories (theory 'ground-zero)
                        '(ep-public-presentation-accepts ep-public-validate-request
                          ep-wire-plugins-not-invalid-p-of-request)))))

;; A successful device registration reads the complete parameter string.
;; These are the exact octets consumed by the native mode-1 registration.
(defun ep-frame-device-params (decoded)
  (append (mm-i2osp (nth 0 decoded) 1)
          (ep-frame-wire-var 1 (nth 1 decoded))
          (mm-i2osp (nth 2 decoded) 1)
          (mm-i2osp (nth 3 decoded) 2)
          (mm-i2osp (nth 4 decoded) 2)))

(defthm ep-accepted-device-params-canonical
  (let ((decoded (ep-decode-params params)))
    (implies (not (equal decoded :invalid))
             (and (mm-octetsp params)
                  (or (equal (nth 0 decoded) 1) (equal (nth 0 decoded) 2))
                  (or (equal (nth 1 decoded) *ep-profile-shared*)
                      (equal (nth 1 decoded) *ep-profile-separate*))
                  (equal (ep-frame-device-params decoded) params))))
  :rule-classes nil
  :hints (("Goal" :use
           ((:instance a7-read-uint-framing (width 1) (input params))
            (:instance ep-read-var-success-framing (width 1) (bound 64)
                       (input (mv-nth 1 (a7-read-u8 params))))
            (:instance a7-read-uint-framing (width 1)
                       (input (mv-nth 1 (a7-read-var8 64 (mv-nth 1 (a7-read-u8 params))))))
            (:instance a7-read-uint-framing (width 2)
                       (input (mv-nth 1 (a7-read-u8 (mv-nth 1 (a7-read-var8 64
                                 (mv-nth 1 (a7-read-u8 params))))))))
            (:instance a7-read-uint-framing (width 2)
                       (input (mv-nth 1 (a7-read-u16 (mv-nth 1 (a7-read-u8
                               (mv-nth 1 (a7-read-var8 64 (mv-nth 1 (a7-read-u8 params)))))))))))
           :in-theory (union-theories (theory 'ground-zero)
                  '(ep-decode-params ep-frame-device-params a7-read-u8 a7-read-u16 a7-read-var8
                    ep-wire-at-end-empty acl2::append-associative acl2::append-of-nil-arg2
                    acl2::true-list-fix-when-true-listp mm-true-listp-of-i2osp nth-0-cons nth-add1 car-cons cdr-cons
                    (:executable-counterpart binary-+) (:executable-counterpart nth))))))

;; A selected source acceptance fixes the native mode-1 registration
;; bytes, the signed limb count, and the actual transfer parameters.
(defthm ep-public-accepted-device-registration-bytes
  (let* ((plugins (a7-req-plugins request)) (entry (nth p plugins))
         (parsed (a7-parse-presentation presentation issuers request))
         (stmts (ep-public-verifier-statements sha issuers request parsed))
         (view (nth p (nth 1 stmts))) (attribute (a7-cv-attribute view))
         (params (a7-pe-params entry)) (decoded (ep-decode-params params))
         (width (a7-attr-bits attribute)))
    (implies (and (ep-public-presentation-accepts sha shake registry issuers request presentation)
                  (natp p) (< p (len plugins)) (equal (a7-pe-plugin-id entry) *a7-plugin-id-device-binding*))
             (and (equal (nth 0 decoded) 1)
                  (or (equal (nth 1 decoded) *ep-profile-shared*) (equal (nth 1 decoded) *ep-profile-separate*))
                  (equal (ep-frame-device-params decoded) params)
                  (ep-limb-bits-p width)
                  (equal (len (a7-cv-commitments view)) (* 2 (ep-limbs-per-coordinate width)))
                  (ep-valid-transfer-config-p width (nth 2 decoded) (nth 3 decoded) (nth 4 decoded)))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance ep-public-all-plugins-at (n (len (a7-req-plugins request)))
                        (parsed (a7-parse-presentation presentation issuers request))
                        (statements (ep-public-verifier-statements sha issuers request
                                        (a7-parse-presentation presentation issuers request))))
                 (:instance ep-ecdsa-pop-check-request-shape
                        (attr (a7-cv-attribute (nth p (nth 1 (ep-public-verifier-statements sha issuers request
                               (a7-parse-presentation presentation issuers request))))))
                        (params (a7-pe-params (nth p (a7-req-plugins request)))))
                 (:instance ep-accepted-device-params-canonical
                        (params (a7-pe-params (nth p (a7-req-plugins request))))))
           :in-theory (union-theories (theory 'ground-zero)
                           '(ep-public-presentation-accepts ep-public-plugin-at (:type-prescription len))))))
