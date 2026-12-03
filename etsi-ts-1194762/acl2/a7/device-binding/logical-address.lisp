; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "oracle-scope")
(include-book "../envelope/binding")

;; The logical root source retains the unhashed device message.  T is in the
;; message's nested statement; the rest of the first message is in the tail.
(defun ep-logical-device-address (msg pr)
  (list msg (ep-pr-k-oct pr) (ep-pr-tr-ann pr) (ep-pr-oc-first-oct pr)
        (ep-pr-link-oct pr) (ep-pr-sm-first-oct pr)))

(defun ep-binding-input-from-logical-address (a)
  (ep-binding-hash-input (nth 0 a) (nth 1 a) (nth 2 a) (nth 3 a) (nth 4 a) (nth 5 a)))

(defthm ep-logical-address-encodes-binding-input
  (equal (ep-binding-input-from-logical-address (ep-logical-device-address msg pr))
         (ep-binding-hash-input msg (ep-pr-k-oct pr) (ep-pr-tr-ann pr)
                               (ep-pr-oc-first-oct pr) (ep-pr-link-oct pr)
                               (ep-pr-sm-first-oct pr)))
  :rule-classes nil
  :hints (("Goal" :in-theory (disable ep-binding-hash-input))))

;; Decode canonical messages for the mathematical hash input.  The outer and
;; inner field labels are part of the framing check.  The plugin index is
;; retained as its two original octets here; the consumer checks the fixed
;; request index against u16(index).
(defun ep-decode-logical-statement (statement)
  (let* ((d (ev-parse-tr statement))
         (fields (cadr d)))
    (if (and (equal (car d) *ep-dst-statement*)
             (equal (strip-cars fields)
                    (list (mm-ascii "plugin") (mm-ascii "plugin_index") (mm-ascii "attribute")
                          (mm-ascii "params") (mm-ascii "env") (mm-ascii "T")))
             (equal (cadar fields) *a7-plugin-id-device-binding*)
             (equal (len (cadr (nth 1 fields))) 2))
        (a7-field-values fields)
      :invalid)))

(defun ep-decode-logical-message (msg)
  (let* ((d (ev-parse-tr msg))
         (fields (cadr d)))
    (if (and (equal (car d) *ep-dst-device-message*)
             (equal (strip-cars fields)
                    (list (mm-ascii "statement") (mm-ascii "nv") (mm-ascii "nh"))))
        (let ((scope (ep-decode-logical-statement (cadar fields))))
          (if (eq scope :invalid)
              :invalid
            (append scope (cdr (a7-field-values fields)))))
      :invalid)))

(local
 (defun ep-logical-statement-fields (ec name params t-oct)
   (list (list (mm-ascii "plugin") *a7-plugin-id-device-binding*)
         (list (mm-ascii "plugin_index") (a7-u16 (a7-ec-plugin-index ec)))
         (list (mm-ascii "attribute") name)
         (list (mm-ascii "params") params)
         (list (mm-ascii "env") (a7-ec-env ec))
         (list (mm-ascii "T") t-oct))))

(local
 (defthm ep-plugin-statement-requires-index-encoding
   (implies (not (mm-failp (ep-plugin-statement ec name params t-oct)))
            (not (mm-failp (a7-u16 (a7-ec-plugin-index ec)))))
   :rule-classes nil
   :hints (("Goal"
            :use (:instance ev-fail-in-when-tr-not-fail
                            (dst *ep-dst-statement*)
                            (fields (ep-logical-statement-fields ec name params t-oct)))
            :in-theory (union-theories
                        (theory 'ground-zero)
                        '(ep-plugin-statement ep-logical-statement-fields a7-field-values
                          a7-fail-in mm-failp member-equal (:executable-counterpart mm-ascii)))))))

(local
 (defthm ep-successful-u16-shape
   (implies (not (mm-failp (a7-u16 n)))
            (and (true-listp (a7-u16 n)) (equal (len (a7-u16 n)) 2)))
   :rule-classes nil
   :hints (("Goal" :in-theory (enable a7-u16 a7-uint mm-failp)))))

(local
 (defthm ep-decode-logical-statement-normal-fields
   (implies (not (mm-failp (ep-plugin-statement ec name params t-oct)))
            (equal (ep-decode-logical-statement (ep-plugin-statement ec name params t-oct))
                   (list *a7-plugin-id-device-binding* (a7-u16 (a7-ec-plugin-index ec))
                         (true-list-fix name) (true-list-fix params)
                         (true-list-fix (a7-ec-env ec)) (true-list-fix t-oct))))
   :rule-classes nil
   :hints (("Goal"
            :use (ep-plugin-statement-requires-index-encoding
                  (:instance ep-successful-u16-shape (n (a7-ec-plugin-index ec)))
                  (:instance ev-parse-tr-of-tr (dst *ep-dst-statement*)
                             (fields (ep-logical-statement-fields ec name params t-oct))))
            :in-theory (union-theories
                        (theory 'ground-zero)
                        '(ep-decode-logical-statement ep-plugin-statement ep-logical-statement-fields
                          ev-normal-fields a7-field-values strip-cars nth
                          ev-true-list-fix-when-true-listp
                          (:executable-counterpart mm-ascii)
                          (:executable-counterpart true-list-fix)))))))

(local
 (defthm ep-decode-logical-statement-of-plugin-statement
   (implies (and (not (mm-failp (ep-plugin-statement ec name params t-oct)))
                 (true-listp name) (true-listp params) (true-listp (a7-ec-env ec)) (true-listp t-oct)
                 (true-listp (a7-u16 (a7-ec-plugin-index ec)))
                 (equal (len (a7-u16 (a7-ec-plugin-index ec))) 2))
            (equal (ep-decode-logical-statement (ep-plugin-statement ec name params t-oct))
                   (list *a7-plugin-id-device-binding* (a7-u16 (a7-ec-plugin-index ec))
                         name params (a7-ec-env ec) t-oct)))
   :hints (("Goal"
            :use ep-decode-logical-statement-normal-fields
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(ev-true-list-fix-when-true-listp))))))

(local
 (defthm ep-decode-logical-message-normal-fields
   (implies (and (not (mm-failp (ep-device-message stmt nonce nh)))
                 (true-listp stmt)
                 (not (eq (ep-decode-logical-statement stmt) :invalid)))
            (equal (ep-decode-logical-message (ep-device-message stmt nonce nh))
                   (append (ep-decode-logical-statement stmt)
                           (list (true-list-fix nonce) (true-list-fix nh)))))
   :rule-classes nil
   :hints (("Goal"
            :use (:instance ev-parse-tr-of-tr (dst *ep-dst-device-message*)
                            (fields (list (list (mm-ascii "statement") stmt)
                                          (list (mm-ascii "nv") nonce)
                                          (list (mm-ascii "nh") nh))))
            :in-theory (union-theories (theory 'ground-zero)
                                       '(ep-decode-logical-message ep-device-message ev-normal-fields
                                         a7-field-values strip-cars ev-true-list-fix-when-true-listp
                                         (:executable-counterpart mm-ascii)
                                         (:executable-counterpart true-list-fix)))))))

(defthm ep-decode-logical-message-of-device-message
  (implies (and (not (mm-failp (ep-device-message stmt nonce nh)))
                (true-listp stmt) (true-listp nonce) (true-listp nh)
                (not (eq (ep-decode-logical-statement stmt) :invalid)))
           (equal (ep-decode-logical-message (ep-device-message stmt nonce nh))
                  (append (ep-decode-logical-statement stmt) (list nonce nh))))
  :hints (("Goal"
           :use ep-decode-logical-message-normal-fields
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(ev-true-list-fix-when-true-listp)))))

(local
 (defthm ep-good-u16-shape
   (implies (and (natp n) (< n 65536))
            (and (true-listp (a7-u16 n)) (equal (len (a7-u16 n)) 2)))
   :hints (("Goal" :in-theory (enable a7-u16 a7-uint)))))

(local
 (defthm ep-good-plugin-statement-true-listp
   (implies (not (mm-failp (ep-plugin-statement ec name params t-oct)))
            (true-listp (ep-plugin-statement ec name params t-oct)))
   :hints (("Goal" :in-theory (e/d (ep-plugin-statement) (a7-tr mm-failp))))))

;; Recover the exact scope fields and T from actual verifier message bytes.
(defthm ep-decode-logical-message-of-verifier-message
  (let* ((name (a7-attr-name (a7-cv-attribute view)))
         (nonce (a7-ec-nonce ec))
         (nh (ep-pr-nh pr))
         (t-oct (ep-pr-t-oct pr))
         (stmt (ep-plugin-statement ec name params t-oct))
         (msg (ep-device-message-from-proof ec view params pr)))
    (implies (and (natp (a7-ec-plugin-index ec)) (< (a7-ec-plugin-index ec) 65536)
                  (true-listp name) (true-listp params) (true-listp (a7-ec-env ec))
                  (true-listp t-oct) (true-listp nonce) (true-listp nh)
                  (not (mm-failp stmt)) (not (mm-failp msg)))
             (equal (ep-decode-logical-message msg)
                    (list *a7-plugin-id-device-binding* (a7-u16 (a7-ec-plugin-index ec))
                          name params (a7-ec-env ec) t-oct nonce nh))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance ep-good-plugin-statement-true-listp
                            (name (a7-attr-name (a7-cv-attribute view))) (t-oct (ep-pr-t-oct pr)))
                 (:instance ep-good-u16-shape (n (a7-ec-plugin-index ec)))
                 (:instance ep-decode-logical-statement-of-plugin-statement
                            (name (a7-attr-name (a7-cv-attribute view))) (t-oct (ep-pr-t-oct pr)))
                 (:instance ep-decode-logical-message-of-device-message
                            (stmt (ep-plugin-statement ec (a7-attr-name (a7-cv-attribute view))
                                                       params (ep-pr-t-oct pr)))
                            (nonce (a7-ec-nonce ec)) (nh (ep-pr-nh pr))))
           :in-theory (e/d (ep-device-message-from-proof)
                           (ep-device-message ep-plugin-statement ep-decode-logical-statement
                            ep-decode-logical-message a7-u16 a7-ec-env a7-ec-nonce a7-ec-plugin-index
                            mm-failp a7-attr-name a7-cv-attribute ep-pr-nh ep-pr-t-oct
                            ep-good-plugin-statement-true-listp ep-good-u16-shape
                            ep-decode-logical-statement-of-plugin-statement
                            ep-decode-logical-message-of-device-message)))))

;; The byte preconditions of the scoped logical message decoder.
(defun ep-readable-scope-p (ec view params pr)
   (let ((name (a7-attr-name (a7-cv-attribute view))))
     (and (natp (a7-ec-plugin-index ec)) (< (a7-ec-plugin-index ec) 65536)
          (true-listp name) (true-listp params) (true-listp (a7-ec-env ec))
          (true-listp (ep-pr-t-oct pr)) (true-listp (a7-ec-nonce ec)) (true-listp (ep-pr-nh pr))
          (not (mm-failp (ep-plugin-statement ec name params (ep-pr-t-oct pr))))
          (not (mm-failp (ep-device-message-from-proof ec view params pr))))))

(local
 (defthm ep-readable-scope-binds-env
   (implies (and (ep-readable-scope-p ec1 view1 params pr1)
                 (ep-readable-scope-p ec2 view2 params pr2)
                 (equal (ep-device-message-from-proof ec1 view1 params pr1)
                        (ep-device-message-from-proof ec2 view2 params pr2)))
            (equal (a7-ec-env ec1) (a7-ec-env ec2)))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance ep-device-message-from-proof-determines-scope
                             (params1 params) (params2 params)))
            :in-theory (union-theories (theory 'minimal-theory) '(ep-readable-scope-p))))))

;; Fixed request and issuer/schema: the view is determined even though the
;; presentation and the proof responses can vary. EV-2 binds the underlying
;; core commitment list and the ordered selected positions. EV-3 gives the
;; concrete position selector (see ep-device-presentation-view).
(defthm ep-logical-address-determines-verifier-view
  (let* ((st1 (a7-verifier-statements issuers request parsed1))
         (st2 (a7-verifier-statements issuers request parsed2))
         (entry (nth p (a7-req-plugins request)))
         (params (a7-pe-params entry))
         (v1 (nth p (nth 1 st1)))
         (v2 (nth p (nth 1 st2)))
         (ec1 (a7-env-context (a7-req-nonce request) (nth 0 st1) p))
         (ec2 (a7-env-context (a7-req-nonce request) (nth 0 st2) p))
         (msg1 (ep-device-message-from-proof ec1 v1 params pr1))
         (msg2 (ep-device-message-from-proof ec2 v2 params pr2)))
    (implies (and (ev-run-ok issuers request parsed1) (ev-run-ok issuers request parsed2)
                  (a7-request-typed-p request)
                  (a7-parsed-points-p parsed1) (a7-parsed-points-p parsed2)
                  (natp p) (< p (len (a7-req-plugins request)))
                  (equal (a7-pe-plugin-id entry) *a7-plugin-id-device-binding*)
                  (ep-readable-scope-p ec1 v1 params pr1)
                  (ep-readable-scope-p ec2 v2 params pr2)
                  (equal (ep-logical-device-address msg1 pr1)
                         (ep-logical-device-address msg2 pr2)))
             (and (equal msg1 msg2)
                  (equal (nth 0 st1) (nth 0 st2))
                  (equal (a7-cv-credential v1) (a7-cv-credential v2))
                  (equal (a7-attr-essence (a7-cv-attribute v1))
                         (a7-attr-essence (a7-cv-attribute v2)))
                  (equal (a7-cv-indexes v1) (a7-cv-indexes v2))
                  (equal (a7-cv-commitments v1) (a7-cv-commitments v2)))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance ep-readable-scope-binds-env
                            (ec1 (a7-env-context (a7-req-nonce request)
                                                 (nth 0 (a7-verifier-statements issuers request parsed1)) p))
                            (ec2 (a7-env-context (a7-req-nonce request)
                                                 (nth 0 (a7-verifier-statements issuers request parsed2)) p))
                            (view1 (nth p (nth 1 (a7-verifier-statements issuers request parsed1))))
                            (view2 (nth p (nth 1 (a7-verifier-statements issuers request parsed2))))
                            (params (a7-pe-params (nth p (a7-req-plugins request)))))
                 (:instance ev-2-verifier-env-binds-entry
                            (iss1 issuers) (iss2 issuers) (req1 request) (req2 request)))
           :in-theory (union-theories (theory 'ground-zero)
                        '(ep-logical-device-address a7-env-context a7-ec-env
                          nth nth-0-cons nth-add1 ev-run-ok)))))

(local
 (defthm ep-message-requires-statement
   (implies (not (mm-failp (ep-device-message stmt nonce nh)))
            (not (mm-failp stmt)))
   :rule-classes nil
   :hints (("Goal"
            :use (:instance ev-fail-in-when-tr-not-fail (dst *ep-dst-device-message*)
                            (fields (list (list (mm-ascii "statement") stmt)
                                          (list (mm-ascii "nv") nonce)
                                          (list (mm-ascii "nh") nh))))
            :in-theory (union-theories (theory 'ground-zero)
                                       '(ep-device-message a7-fail-in a7-field-values
                                         mm-failp member-equal (:executable-counterpart mm-ascii)))))))

;; Successful framing suffices to read all public scope fields from the actual
;; verifier message, including the complete envelope and the request nonce.
(defthm ep-decode-logical-message-reads-fields
  (let* ((t-oct (ep-pr-t-oct pr))
         (msg (ep-device-message-from-proof ec view params pr)))
    (implies (not (mm-failp msg))
             (equal (ep-decode-logical-message msg)
                    (list *a7-plugin-id-device-binding* (a7-u16 (a7-ec-plugin-index ec))
                          (true-list-fix (a7-attr-name (a7-cv-attribute view)))
                          (true-list-fix params) (true-list-fix (a7-ec-env ec))
                          (true-list-fix t-oct) (true-list-fix (a7-ec-nonce ec))
                          (true-list-fix (ep-pr-nh pr))))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance ep-message-requires-statement
                            (stmt (ep-plugin-statement ec (a7-attr-name (a7-cv-attribute view))
                                                       params (ep-pr-t-oct pr)))
                            (nonce (a7-ec-nonce ec)) (nh (ep-pr-nh pr)))
                 (:instance ep-good-plugin-statement-true-listp
                            (name (a7-attr-name (a7-cv-attribute view))) (t-oct (ep-pr-t-oct pr)))
                 (:instance ep-decode-logical-statement-normal-fields
                            (name (a7-attr-name (a7-cv-attribute view))) (t-oct (ep-pr-t-oct pr)))
                 (:instance ep-decode-logical-message-normal-fields
                            (stmt (ep-plugin-statement ec (a7-attr-name (a7-cv-attribute view))
                                                       params (ep-pr-t-oct pr)))
                            (nonce (a7-ec-nonce ec)) (nh (ep-pr-nh pr))))
           :in-theory (union-theories (theory 'ground-zero)
                                      '(ep-device-message-from-proof binary-append)))))

(defthm ep-decode-logical-message-reads-t
  (let* ((t-oct (ep-pr-t-oct pr))
         (msg (ep-device-message-from-proof ec view params pr)))
    (implies (not (mm-failp msg))
             (equal (nth 5 (ep-decode-logical-message msg))
                    (true-list-fix t-oct))))
  :rule-classes nil
  :hints (("Goal" :use ep-decode-logical-message-reads-fields
           :in-theory (union-theories (theory 'ground-zero) '(nth nth-0-cons nth-add1)))))
