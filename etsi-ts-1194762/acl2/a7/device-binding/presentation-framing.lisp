; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "verifier")
(include-book "../envelope/present-parse")
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/len" :dir :system))

(local
 (in-theory (disable a7-read a7-read-uint a7-read-var a7-parse-disclosed
                     a7-parse-credentials a7-parse-plugin-proofs a7-parse-presentation
                     a7-validate-request ep-verify-presentation a7-message-indexes
                     a7-plugins-ok a7-credentials-ok a7-pe-plugin-id a7-ip-schema
                     mm-octetsp mm-i2osp mm-os2ip octets-to-proof)))

(local
 (defthm ep-read-octets-framing
   (let ((value (mv-nth 0 (a7-read width input)))
         (rest (mv-nth 1 (a7-read width input))))
     (implies (and (mm-octetsp input) (not (eq value :invalid)))
              (and (equal (len value) width)
                   (mm-octetsp value)
                   (mm-octetsp rest)
                   (equal (append value rest) input))))
   :rule-classes nil
   :hints (("Goal" :in-theory (enable a7-read mm-octetsp)))))

(local
 (defthm ep-mm-os2ip-cd5
   (equal (mm-os2ip input) (os2ip input))
   :hints (("Goal" :in-theory (enable mm-os2ip os2ip)))))

(local
 (defthm ep-mm-i2osp-cd5
   (equal (mm-i2osp value width) (i2osp value width))
   :hints (("Goal" :in-theory (enable mm-i2osp i2osp)))))

(local (in-theory (disable ep-mm-os2ip-cd5 ep-mm-i2osp-cd5)))

(local
 (defthm ep-read-uint-framing
   (let ((value (mv-nth 0 (a7-read-uint width input)))
         (rest (mv-nth 1 (a7-read-uint width input))))
     (implies (and (mm-octetsp input) (not (eq value :invalid)))
              (and (natp value)
                   (< value (expt 2 (* 8 width)))
                   (mm-octetsp rest)
                   (equal (append (mm-i2osp value width) rest) input))))
   :rule-classes nil
   :hints (("Goal" :use (ep-read-octets-framing
                          (:instance i2osp-of-os2ip (n width) (octets (mv-nth 0 (a7-read width input))))
                          (:instance os2ip-upper-bound (octets (mv-nth 0 (a7-read width input)))))
            :in-theory (e/d (a7-read-uint mm-octetsp ep-mm-os2ip-cd5 ep-mm-i2osp-cd5)
                            (i2osp-of-os2ip (:linear os2ip-upper-bound)))))))

(local
 (defthm ep-read-var-framing
   (let ((value (mv-nth 0 (a7-read-var width maximum input)))
         (rest (mv-nth 1 (a7-read-var width maximum input))))
     (implies (and (mm-octetsp input) (not (eq value :invalid)))
              (and (mm-octetsp value)
                   (mm-octetsp rest)
                   (<= (len value) maximum)
                   (equal (append (mm-i2osp (len value) width) value rest) input))))
   :rule-classes nil
   :hints (("Goal" :use (ep-read-uint-framing
                          (:instance ep-read-octets-framing
                                     (width (mv-nth 0 (a7-read-uint width input)))
                                     (input (mv-nth 1 (a7-read-uint width input)))))
            :in-theory (enable a7-read-var)))))

;; These pure frame functions retain the exact raw sections of the existing
;; ACL2 parse result. The layout is the one read by Lean's
;; DeviceBinding.AcceptedTranscript.readAnnexPresentation.
(defun ep-frame-disclosed-values (values)
  (if (endp values)
      nil
    (append (mm-i2osp (len (car values)) 4)
            (car values)
            (ep-frame-disclosed-values (cdr values)))))

(defun ep-frame-parsed-credentials (credentials)
  (if (endp credentials)
      nil
    (let ((values (a7-pc-disclosed (car credentials)))
          (proof (a7-pc-bbs-proof (car credentials))))
      (append (mm-i2osp (len values) 2)
              (ep-frame-disclosed-values values)
              (mm-i2osp (len proof) 4)
              proof
              (ep-frame-parsed-credentials (cdr credentials))))))

(defun ep-frame-parsed-plugins (entries proofs)
  (if (endp proofs)
      nil
    (append (mm-i2osp (len (a7-pe-plugin-id (car entries))) 1)
            (a7-pe-plugin-id (car entries))
            (mm-i2osp (len (car proofs)) 4)
            (car proofs)
            (ep-frame-parsed-plugins (cdr entries) (cdr proofs)))))

(defun ep-frame-parsed-presentation (parsed request)
  (let ((credentials (nth 0 parsed))
        (proofs (nth 1 parsed)))
    (append *a7-magic*
            (mm-i2osp (len credentials) 1)
            (ep-frame-parsed-credentials credentials)
            (mm-i2osp (len proofs) 1)
            (ep-frame-parsed-plugins (a7-req-plugins request) proofs))))

(defun ep-parsed-credentials-fit-frame (credentials)
  (if (endp credentials)
      t
    (let ((values (a7-pc-disclosed (car credentials)))
          (proof (a7-pc-bbs-proof (car credentials))))
      (and (< (len values) 65536)
           (ev-values-ok values)
           (mm-octetsp proof)
           (<= (len proof) *a7-max-bbs-proof*)
           (ep-parsed-credentials-fit-frame (cdr credentials))))))

(defun ep-request-disclosure-counts (k issuers request)
  (if (endp issuers)
      nil
    (cons (len (nth 1 (a7-message-indexes request k (a7-ip-schema (car issuers)))))
          (ep-request-disclosure-counts (+ 1 k) (cdr issuers) request))))

(defun ep-parsed-disclosure-counts (credentials)
  (if (endp credentials)
      nil
    (cons (len (a7-pc-disclosed (car credentials)))
          (ep-parsed-disclosure-counts (cdr credentials)))))

(defun ep-parsed-plugins-fit-frame (entries proofs)
  (if (endp entries)
      (endp proofs)
    (and (consp proofs)
         (mm-octetsp (a7-pe-plugin-id (car entries)))
         (<= (len (a7-pe-plugin-id (car entries))) *a7-max-plugin-id-len*)
         (mm-octetsp (car proofs))
         (<= (len (car proofs)) *a7-max-plugin-proof*)
         (ep-parsed-plugins-fit-frame (cdr entries) (cdr proofs)))))

(local
 (defun ep-nonempty-plugin-ids (entries)
   (if (endp entries)
       t
     (and (consp (a7-pe-plugin-id (car entries)))
          (ep-nonempty-plugin-ids (cdr entries))))))

(local
 (defthm ep-nonempty-plugin-ids-of-validation
   (implies (a7-plugins-ok entries previous issuers)
            (ep-nonempty-plugin-ids entries))
   :rule-classes nil
   :hints (("Goal" :induct (a7-plugins-ok entries previous issuers)
            :in-theory (e/d (a7-plugins-ok) (a7-find-attribute a7-entry-repeated
                                              a7-found-attr a7-attr-kind))))))

(local
 (defthm ep-parse-disclosed-framing
   (let* ((result (a7-parse-disclosed n input))
          (values (car result))
          (rest (cadr result)))
     (implies (and (mm-octetsp input) (natp n) (not (eq result :invalid)))
              (and (equal (len values) n)
                   (ev-values-ok values)
                   (mm-octetsp rest)
                   (equal (append (ep-frame-disclosed-values values) rest) input))))
   :rule-classes nil
   :hints (("Goal" :induct (a7-parse-disclosed n input)
            :in-theory (e/d (a7-parse-disclosed a7-read-var32)
                            (mm-octetsp a7-read-var)))
           ("Subgoal *1/2" :use (:instance ep-read-var-framing (width 4) (maximum *a7-max-attr-len*)))
           ("Subgoal *1/4" :use (:instance ep-read-var-framing (width 4) (maximum *a7-max-attr-len*))))))

(local
 (defthm ep-parse-credentials-framing
   (let* ((result (a7-parse-credentials k issuers request input))
          (credentials (car result))
          (rest (cadr result)))
     (implies (and (mm-octetsp input) (not (eq result :invalid)))
              (and (equal (len credentials) (len issuers))
                   (equal (ep-parsed-disclosure-counts credentials)
                          (ep-request-disclosure-counts k issuers request))
                   (ep-parsed-credentials-fit-frame credentials)
                   (mm-octetsp rest)
                   (equal (append (ep-frame-parsed-credentials credentials) rest) input))))
   :rule-classes nil
   :hints (("Goal" :induct (a7-parse-credentials k issuers request input)
            :in-theory (e/d (a7-parse-credentials a7-read-u16 a7-read-var32)
                            (a7-read-var a7-read-uint)))
           ("Subgoal *1/7" :use ((:instance ep-read-uint-framing (width 2))
                                  (:instance ep-parse-disclosed-framing
                                             (n (mv-nth 0 (a7-read-uint 2 input)))
                                             (input (mv-nth 1 (a7-read-uint 2 input))))
                                  (:instance ep-read-var-framing (width 4) (maximum *a7-max-bbs-proof*)
                                             (input (cadr (a7-parse-disclosed
                                                           (mv-nth 0 (a7-read-uint 2 input))
                                                           (mv-nth 1 (a7-read-uint 2 input)))))))))))

(local
 (defthm ep-parse-plugins-framing
   (let* ((result (a7-parse-plugin-proofs entries input))
          (proofs (car result))
          (rest (cadr result)))
     (implies (and (mm-octetsp input) (ep-nonempty-plugin-ids entries)
                   (not (eq result :invalid)))
              (and (equal (len proofs) (len entries))
                   (ep-parsed-plugins-fit-frame entries proofs)
                   (mm-octetsp rest)
                   (equal (append (ep-frame-parsed-plugins entries proofs) rest) input))))
   :rule-classes nil
   :hints (("Goal" :induct (a7-parse-plugin-proofs entries input)
            :in-theory (e/d (a7-parse-plugin-proofs a7-read-var8 a7-read-var32)
                            (a7-read-var)))
           ("Subgoal *1/5" :use ((:instance ep-read-var-framing (width 1) (maximum *a7-max-plugin-id-len*))
                                  (:instance ep-read-var-framing (width 4) (maximum *a7-max-plugin-proof*)
                                             (input (mv-nth 1 (a7-read-var 1 *a7-max-plugin-id-len* input)))))))))

(local
 (defthm ep-validated-presentation-shape
   (implies (equal (a7-validate-request request issuers) :valid)
            (and (<= 1 (len issuers))
                 (<= (len issuers) *a7-max-credentials*)
                 (<= (len (a7-req-plugins request)) *a7-max-plugins*)
                 (ep-nonempty-plugin-ids (a7-req-plugins request))))
   :rule-classes nil
   :hints (("Goal" :use (:instance ep-nonempty-plugin-ids-of-validation
                                   (entries (a7-req-plugins request)) (previous nil))
            :in-theory (enable a7-validate-request)))))

(local
 (defun ep-presentation-after-magic (input)
   (mv-let (magic rest) (a7-read 5 input)
     (declare (ignore magic))
     rest)))

(local
 (defun ep-presentation-read-credentials (input issuers request)
   (mv-let (count rest) (a7-read-u8 (ep-presentation-after-magic input))
     (declare (ignore count))
     (a7-parse-credentials 0 issuers request rest))))

(local
 (defthm ep-parse-presentation-framing
   (let* ((parsed (a7-parse-presentation presentation issuers request))
          (credentials (nth 0 parsed))
          (proofs (nth 1 parsed)))
     (implies (and (mm-octetsp presentation)
                   (ep-nonempty-plugin-ids (a7-req-plugins request))
                   (not (eq parsed :invalid)))
              (and (equal (ep-frame-parsed-presentation parsed request) presentation)
                   (<= (len presentation) *a7-max-presentation*)
                   (equal (len credentials) (len issuers))
                   (equal (len proofs) (len (a7-req-plugins request)))
                   (equal (ep-parsed-disclosure-counts credentials)
                          (ep-request-disclosure-counts 0 issuers request))
                   (ep-parsed-credentials-fit-frame credentials)
                   (ep-parsed-plugins-fit-frame (a7-req-plugins request) proofs))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance ep-read-octets-framing (width 5) (input presentation))
                  (:instance ep-read-uint-framing (width 1)
                             (input (ep-presentation-after-magic presentation)))
                  (:instance ep-parse-credentials-framing (k 0)
                             (input (mv-nth 1 (a7-read-u8
                                               (ep-presentation-after-magic presentation)))))
                  (:instance ep-read-uint-framing (width 1)
                             (input (cadr (ep-presentation-read-credentials presentation issuers request))))
                  (:instance ep-parse-plugins-framing (entries (a7-req-plugins request))
                             (input (mv-nth 1 (a7-read-u8 (cadr (ep-presentation-read-credentials
                                                               presentation issuers request)))))))
            :in-theory (e/d (a7-parse-presentation a7-read-u8 a7-at-end mm-octetsp)
                            (a7-req-plugins a7-req-credentials ep-nonempty-plugin-ids
                             ep-parsed-credentials-fit-frame ep-parsed-plugins-fit-frame
                             ep-request-disclosure-counts ep-parsed-disclosure-counts))))))

;; The source half of the raw presentation reader correspondence. ACL2
;; acceptance fixes the frame and the request-derived counts before the Lean
;; reader has to decode either cryptographic proof.
(defthm ep-accepted-presentation-raw-framing
  (let* ((parsed (a7-parse-presentation presentation issuers request))
         (credentials (nth 0 parsed))
         (proofs (nth 1 parsed)))
    (implies (and (mm-octetsp presentation)
                  (not (mm-failp (ep-verify-presentation registry issuers request presentation))))
             (and (equal (ep-frame-parsed-presentation parsed request) presentation)
                  (<= (len presentation) *a7-max-presentation*)
                  (<= 1 (len credentials))
                  (<= (len credentials) *a7-max-credentials*)
                  (<= (len proofs) *a7-max-plugins*)
                  (equal (len credentials) (len issuers))
                  (equal (len proofs) (len (a7-req-plugins request)))
                  (equal (ep-parsed-disclosure-counts credentials)
                         (ep-request-disclosure-counts 0 issuers request))
                  (ep-parsed-credentials-fit-frame credentials)
                  (ep-parsed-plugins-fit-frame (a7-req-plugins request) proofs))))
  :rule-classes nil
  :hints (("Goal" :use (ep-presentation-acceptance ep-validated-presentation-shape
                         ep-parse-presentation-framing)
           :in-theory (theory 'minimal-theory))))
