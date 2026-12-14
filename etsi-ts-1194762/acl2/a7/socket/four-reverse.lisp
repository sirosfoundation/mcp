; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Reverse A.7.1.12 dispatch for one credential and the registered
; DATE, polynomial pseudonym and device entries, in that order.
(in-package "ETSI-CD")
(include-book "four-registration")

;; Registration is checked per entry. In particular OWN-ID still reaches
;; the pseudonym check, and all three identifiers must occur in REGISTRY.
(defun four-registration-ok (registry ip request own-id)
  (let* ((pes (a7-req-plugins request))
         (date (nth 0 pes)) (nym (nth 1 pes)) (dev (nth 2 pes))
         (schema (a7-ip-schema ip)))
    (and (four-layout request 0 1 2)
         (true-listp pes)
         (equal (a7-validate-request request (list ip)) :valid)
         (member-equal *dr-plugin-id* registry)
         (member-equal *pm-plugin-id* registry)
         (member-equal *a7-plugin-id-device-binding* registry)
         (not (mm-failp
               (dr-date-range-check-request
                (a7-found-attr (a7-find-attribute schema (a7-pe-attribute date)))
                (a7-pe-params date))))
         (not (mm-failp
               (pm-check-request
                (a7-found-attr (a7-find-attribute schema (a7-pe-attribute nym)))
                (a7-pe-params nym) own-id)))
         (not (eq (ep-ecdsa-pop-check-request
                   (a7-found-attr (a7-find-attribute schema (a7-pe-attribute dev)))
                   (a7-pe-params dev))
                  :invalid)))))

;; The one credential statement and the envelope are built from the
;; original parsed disclosures and commitments at the request's indexes.
(defun four-scalars (ip request pc)
  (a7-disclosed-scalars ip (nth 1 (a7-message-indexes request 0 (a7-ip-schema ip)))
                        (a7-pc-disclosed pc)))

(defun four-cstmt (ip request pc)
  (let ((mi (a7-message-indexes request 0 (a7-ip-schema ip))))
    (a7-credential-statement ip (nth 1 mi) (four-scalars ip request pc)
                             (nth 0 mi) (a7-pc-commitments pc))))

(defun four-env (ip request pc)
  (a7-envelope-statement (a7-request-context request) (list (four-cstmt ip request pc))))

(defun four-framing-ok (ip request pc)
  (and (not (mm-failp (a7-credential-header ip)))
       (not (mm-failp (a7-presentation-header request)))
       (not (mm-failp (four-scalars ip request pc)))
       (not (mm-failp (four-cstmt ip request pc)))
       (not (mm-failp (a7-request-context request)))
       (not (mm-failp (four-env ip request pc)))))

(defun four-cd7-ok (ip request pc)
  (equal (cd7-proof-verify
          (a7-ip-pk ip) (a7-pc-bbs-proof pc) (a7-credential-header ip)
          (a7-presentation-header request) (a7-pc-disclosed pc)
          (a7-pc-commitments pc) (a7-schema-message-types (a7-ip-schema ip))
          (a7-disclosure-states request 0 (a7-ip-schema ip)))
         :valid))

(defun four-disclosed (request pc)
  (list (a7-pairs (a7-creq-disclose (nth 0 (a7-req-credentials request)))
                  (a7-pc-disclosed pc))))

(defun four-local-outputs (pes views proofs nonce env own-id)
  (list (dr-date-range-verify (a7-env-context nonce env 0)
                             (nth 0 views) (a7-pe-params (nth 0 pes)) (nth 0 proofs))
        (pm-verify (a7-env-context nonce env 1)
                   (nth 1 views) (a7-pe-params (nth 1 pes)) (nth 1 proofs) own-id)
        (ep-device-verify (a7-env-context nonce env 2)
                          (nth 2 views) (a7-pe-params (nth 2 pes)) (nth 2 proofs))))

(defun four-local-success (outputs)
  (and (not (mm-failp (nth 0 outputs)))
       (not (mm-failp (nth 1 outputs)))
       (not (mm-failp (nth 2 outputs)))))

(defun four-parsed-outputs (ip request parsed own-id)
  (let* ((pes (a7-req-plugins request))
         (pcs (nth 0 parsed))
         (views (a7-verifier-views pes (list ip) pcs request)))
    (four-local-outputs pes views (nth 1 parsed) (a7-req-nonce request)
                        (four-env ip request (nth 0 pcs)) own-id)))

(defun four-parts-ok (ip request parsed own-id)
  (let* ((pcs (nth 0 parsed))
         (pc (nth 0 pcs)))
    (and (not (eq parsed :invalid))
         (equal (len pcs) 1)
         (equal (len (nth 1 parsed)) 3)
         (four-framing-ok ip request pc)
         (four-cd7-ok ip request pc)
         (four-local-success (four-parsed-outputs ip request parsed own-id)))))

(defun four-expected (ip request parsed own-id)
  (list (four-disclosed request (nth 0 (nth 0 parsed)))
        (four-parsed-outputs ip request parsed own-id)))

(local
 (defthm four-three-entries
   (implies (and (true-listp pes) (equal (len pes) 3))
            (and (consp pes) (consp (cdr pes)) (consp (cddr pes))
                 (equal (cdddr pes) nil)))
   :rule-classes nil
   :hints (("Goal" :expand ((len pes) (len (cdr pes)) (len (cddr pes)) (len (cdddr pes))
                            (true-listp pes) (true-listp (cdr pes))
                            (true-listp (cddr pes)) (true-listp (cdddr pes)))
            :in-theory (theory 'ground-zero)))))

(local
 (defthm four-check-entries-reverse
   (implies (four-registration-ok registry ip request own-id)
            (equal (four-check-entries registry (list ip) (a7-req-plugins request) own-id)
                   :valid))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance four-three-entries (pes (a7-req-plugins request))))
            :in-theory (union-theories (theory 'ground-zero)
                          '(four-registration-ok four-layout four-at four-check-entries
                            four-check-request mm-failp nth len true-listp))))))

(local
 (defthm four-first-three
   (and (equal (nth 0 x) (car x))
        (equal (nth 1 x) (cadr x))
        (equal (nth 2 x) (caddr x)))
   :hints (("Goal" :expand ((nth 1 x) (nth 2 x) (nth 1 (cdr x)))
            :in-theory (union-theories (theory 'ground-zero) '(nth))))))

(local
 (defthm four-plugin-loop-reverse
   (let ((pes (a7-req-plugins request)))
     (implies (and (four-layout request 0 1 2)
                   (true-listp pes)
                   (four-local-success (four-local-outputs pes views proofs nonce env own-id)))
              (equal (four-verify-entries 0 pes views proofs nonce env own-id)
                     (four-local-outputs pes views proofs nonce env own-id))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance four-three-entries (pes (a7-req-plugins request))))
            :in-theory (union-theories (theory 'ground-zero)
                          '(four-layout four-at four-verify-entries four-verify
                            four-local-success four-local-outputs mm-failp four-first-three len true-listp))))))

(local
 (defthm four-bbs-loop-reverse
   (let ((pc (nth 0 pcs)))
     (implies (and (not (mm-failp (a7-credential-header ip)))
                   (four-cd7-ok ip request pc))
              (equal (a7-verify-bbs-proofs 0 (list ip) pcs request (a7-presentation-header request))
                     (four-disclosed request pc))))
   :rule-classes nil
   :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
                         '(a7-verify-bbs-proofs four-disclosed four-cd7-ok mm-failp nth))))))

(local
 (defthm four-statements-reverse
   (let* ((pcs (nth 0 parsed))
          (pc (nth 0 pcs)))
     (implies (four-framing-ok ip request pc)
              (equal (a7-verifier-statements (list ip) request parsed)
                     (list (four-env ip request pc)
                           (a7-verifier-views (a7-req-plugins request) (list ip) pcs request)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
                         '(a7-verifier-statements a7-verifier-cstmts four-framing-ok
                           four-env four-scalars four-cstmt mm-failp nth))))))

;; The same parse supplies the CD7 proof and all three plugin proofs.
;; No check or verification loop result is a premise.
(defthm four-entry-reverse
  (let* ((issuers (list ip))
         (parsed (a7-parse-presentation presentation issuers request))
         (answer (four-verify-presentation registry issuers request presentation own-id)))
    (implies (and (four-registration-ok registry ip request own-id)
                  (four-parts-ok ip request parsed own-id))
             (and (not (mm-failp answer))
                  (equal answer (four-expected ip request parsed own-id)))))
  :rule-classes nil
  :hints (("Goal"
           :use (four-check-entries-reverse
                 (:instance four-bbs-loop-reverse
                            (pcs (nth 0 (a7-parse-presentation presentation (list ip) request))))
                 (:instance four-statements-reverse
                            (parsed (a7-parse-presentation presentation (list ip) request)))
                 (:instance four-plugin-loop-reverse
                            (views (a7-verifier-views
                                    (a7-req-plugins request) (list ip)
                                    (nth 0 (a7-parse-presentation presentation (list ip) request))
                                    request))
                            (proofs (nth 1 (a7-parse-presentation presentation (list ip) request)))
                            (nonce (a7-req-nonce request))
                            (env (four-env ip request
                                           (nth 0 (nth 0 (a7-parse-presentation
                                                         presentation (list ip) request)))))))
           :in-theory (union-theories (theory 'ground-zero)
                         '(four-registration-ok four-parts-ok four-framing-ok
                           four-verify-presentation four-expected four-disclosed
                           four-parsed-outputs four-local-outputs mm-failp nth)))))

;; The EP endpoint already dispatches DATE and device. Its only opaque
;; registry calls here are the PM callbacks at the original index 1.
(defun four-pm-callbacks (ip request presentation own-id)
  (let* ((entry (nth 1 (a7-req-plugins request)))
         (found (a7-find-attribute (a7-ip-schema ip) (a7-pe-attribute entry)))
         (attr (a7-found-attr found))
         (params (a7-pe-params entry))
         (parsed (a7-parse-presentation presentation (list ip) request))
         (statements (a7-verifier-statements (list ip) request parsed))
         (ec (a7-env-context (a7-req-nonce request) (nth 0 statements) 1))
         (view (nth 1 (nth 1 statements)))
         (proof (nth 1 (nth 1 parsed))))
    (and (equal (a7-other-check-request *pm-plugin-id* attr params)
                (pm-check-request attr params own-id))
         (equal (a7-other-verify *pm-plugin-id* ec view params proof)
                (pm-verify ec view params proof own-id)))))

(defthm four-pm-callbacks-dispatch
  (implies (and (four-layout request 0 1 2)
                (true-listp (a7-req-plugins request))
                (four-pm-callbacks ip request presentation own-id))
           (four-dispatch-agrees registry (list ip) request presentation own-id))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance four-three-entries (pes (a7-req-plugins request))))
           :expand ((:free (views proofs nonce env)
                     (four-verifiers-agree 1 (cdr (a7-req-plugins request))
                                           views proofs nonce env own-id))
                    (:free (views proofs nonce env)
                     (four-verifiers-agree 2 (cddr (a7-req-plugins request))
                                           views proofs nonce env own-id))
                    (four-requests-agree registry (list ip) (cdr (a7-req-plugins request)) own-id)
                    (four-requests-agree registry (list ip) (cddr (a7-req-plugins request)) own-id))
           :in-theory (union-theories (theory 'ground-zero)
                         '(four-layout four-at four-pm-callbacks four-dispatch-agrees
                           four-requests-agree four-verifiers-agree
                           ep-envelope-check-request ep-envelope-verify
                           a7-plugin-check-request a7-plugin-verify
                           four-verify four-check-request four-first-three)))))

(defthm four-entry-ep-reverse
  (let* ((issuers (list ip))
         (parsed (a7-parse-presentation presentation issuers request))
         (answer (ep-verify-presentation registry issuers request presentation)))
    (implies (and (four-registration-ok registry ip request own-id)
                  (four-parts-ok ip request parsed own-id)
                  (four-pm-callbacks ip request presentation own-id))
             (and (not (mm-failp answer))
                  (equal answer (four-expected ip request parsed own-id)))))
  :rule-classes nil
  :hints (("Goal"
           :use (four-entry-reverse four-pm-callbacks-dispatch
                 (:instance four-ep-presentation-same-result (issuers (list ip))))
           :in-theory (union-theories (theory 'minimal-theory) '(four-registration-ok)))))

;; The generic verifier additionally requires the original device callback
;; to agree with the EP implementation. Public acceptance instead compares
;; primitive reads on the reached addresses in SHA and SHAKE.
(defthm four-entry-registered-reverse
  (let* ((issuers (list ip))
         (parsed (a7-parse-presentation presentation issuers request))
         (answer (a7-verify-presentation registry issuers request presentation)))
    (implies (and (four-registration-ok registry ip request own-id)
                  (four-parts-ok ip request parsed own-id)
                  (four-pm-callbacks ip request presentation own-id)
                  (ep-concrete-a7-dispatch-agrees registry issuers request presentation))
             (and (not (mm-failp answer))
                  (equal answer (four-expected ip request parsed own-id)))))
  :rule-classes nil
  :hints (("Goal"
           :use (four-entry-ep-reverse
                 (:instance ep-concrete-a7-presentation-same-result (issuers (list ip))))
           :in-theory (theory 'minimal-theory))))

(defthm four-entry-public-reverse
  (let* ((issuers (list ip))
         (parsed (a7-parse-presentation presentation issuers request)))
    (implies (and (four-registration-ok registry ip request own-id)
                  (four-parts-ok ip request parsed own-id)
                  (four-pm-callbacks ip request presentation own-id)
                  (ep-concrete-full-verifier-reads-agree sha shake registry issuers
                                                         request presentation))
             (ep-public-presentation-accepts sha shake registry issuers request presentation)))
  :rule-classes nil
  :hints (("Goal"
           :use (four-entry-ep-reverse
                 (:instance ep-public-presentation-accepts-iff-concrete (issuers (list ip))))
           :in-theory (theory 'minimal-theory))))
