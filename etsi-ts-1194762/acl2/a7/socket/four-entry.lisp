; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; One A.7.1.12 verifier with three concrete plugin entries. OWN-ID is the
; registered pseudonym verifier identifier. The credential proof, plugin
; proofs and views all come from one parse, in the order of the request.

(in-package "ETSI-CD")

(include-book "../pseudonym/verifier")
(include-book "../device-binding/socket-concrete-public-verifier")

(defun four-check-request (pid attr params own-id)
  (cond ((equal pid *dr-plugin-id*) (dr-date-range-check-request attr params))
        ((equal pid *pm-plugin-id*) (pm-check-request attr params own-id))
        ((equal pid *a7-plugin-id-device-binding*)
         (if (eq (ep-ecdsa-pop-check-request attr params) :invalid)
             :invalid
           :valid))
        (t :invalid)))

(defun four-verify (pid ec view params proof own-id)
  (cond ((equal pid *dr-plugin-id*) (dr-date-range-verify ec view params proof))
        ((equal pid *pm-plugin-id*) (pm-verify ec view params proof own-id))
        ((equal pid *a7-plugin-id-device-binding*)
         (ep-device-verify ec view params proof))
        (t :invalid)))

(defun four-check-entries (registry issuers pes own-id)
  (declare (xargs :measure (acl2-count pes)
                  :hints (("Goal" :in-theory (theory 'ground-zero)))))
  (if (endp pes)
      :valid
    (let* ((pe (car pes))
           (pid (a7-pe-plugin-id pe))
           (ip (nth (a7-pe-credential pe) issuers))
           (found (a7-find-attribute (a7-ip-schema ip) (a7-pe-attribute pe))))
      (if (not (member-equal pid registry))
          :invalid
        (let ((checked (four-check-request pid (a7-found-attr found)
                                          (a7-pe-params pe) own-id)))
          (if (mm-failp checked)
              checked
            (four-check-entries registry issuers (cdr pes) own-id)))))))

(defun four-verify-entries (p pes views proofs nonce env own-id)
  (declare (xargs :measure (acl2-count pes)
                  :hints (("Goal" :in-theory (theory 'ground-zero)))))
  (if (endp pes)
      nil
    (let* ((pe (car pes))
           (ec (a7-env-context nonce env p))
           (output (four-verify (a7-pe-plugin-id pe) ec (car views)
                                (a7-pe-params pe) (car proofs) own-id)))
      (if (mm-failp output)
          output
        (let ((more (four-verify-entries (+ 1 p) (cdr pes) (cdr views)
                                        (cdr proofs) nonce env own-id)))
          (if (mm-failp more)
              more
            (cons output more)))))))

(defun four-verify-presentation (registry issuers request presentation own-id)
  (let* ((pes (a7-req-plugins request))
         (check (if (equal (a7-validate-request request issuers) :valid)
                    (four-check-entries registry issuers pes own-id)
                  :invalid)))
    (if (mm-failp check)
        check
      (let ((parsed (a7-parse-presentation presentation issuers request)))
        (if (eq parsed :invalid)
            :invalid
          (let ((ph (a7-presentation-header request)))
            (if (mm-failp ph)
                ph
              (let ((disclosed (a7-verify-bbs-proofs 0 issuers (nth 0 parsed) request ph)))
                (if (mm-failp disclosed)
                    disclosed
                  (let ((statements (a7-verifier-statements issuers request parsed)))
                    (if (mm-failp statements)
                        statements
                      (let ((outputs (four-verify-entries
                                      0 pes (nth 1 statements) (nth 1 parsed)
                                      (a7-req-nonce request) (nth 0 statements) own-id)))
                        (if (mm-failp outputs)
                            outputs
                          (list disclosed outputs))))))))))))))

(local
 (in-theory (disable four-verify four-check-request
                     a7-validate-request a7-verifier-statements a7-parse-presentation
                     a7-verify-bbs-proofs a7-presentation-header a7-req-plugins
                     a7-pe-plugin-id a7-pe-params a7-req-nonce a7-env-context
                     four-verify-entries four-check-entries)))

(local
 (defun four-entry-ind (i p pes views proofs)
   (if (or (zp i) (endp pes))
       (list p views proofs)
     (four-entry-ind (1- i) (1+ p) (cdr pes) (cdr views) (cdr proofs)))))

(local
 (defthm four-verify-entries-nth
   (let ((outputs (four-verify-entries p pes views proofs nonce env own-id)))
     (implies (and (natp i) (< i (len pes))
                   (integerp p)
                   (not (mm-failp outputs)))
              (let* ((pe (nth i pes))
                     (actual (four-verify
                              (a7-pe-plugin-id pe) (a7-env-context nonce env (+ p i))
                              (nth i views) (a7-pe-params pe) (nth i proofs) own-id)))
                (and (not (mm-failp actual))
                     (equal (nth i outputs) actual)))))
   :rule-classes nil
   :hints (("Goal" :induct (four-entry-ind i p pes views proofs)
            :in-theory (enable four-verify-entries mm-failp)))))


;; Facts at the common verifier boundary.

(local
 (defthm four-presentation-acceptance
   (let* ((answer (four-verify-presentation registry issuers request presentation own-id))
          (pes (a7-req-plugins request))
          (parsed (a7-parse-presentation presentation issuers request))
          (ph (a7-presentation-header request))
          (disclosed (a7-verify-bbs-proofs 0 issuers (nth 0 parsed) request ph))
          (statements (a7-verifier-statements issuers request parsed))
          (outputs (four-verify-entries 0 pes (nth 1 statements) (nth 1 parsed)
                                        (a7-req-nonce request) (nth 0 statements) own-id)))
     (implies (not (mm-failp answer))
              (and (equal (a7-validate-request request issuers) :valid)
                   (not (mm-failp (four-check-entries registry issuers pes own-id)))
                   (not (equal parsed :invalid))
                   (not (mm-failp ph))
                   (not (mm-failp disclosed))
                   (not (mm-failp statements))
                   (not (mm-failp outputs))
                   (equal (nth 0 answer) disclosed)
                   (equal (nth 1 answer) outputs))))
   :rule-classes nil
   :hints (("Goal" :in-theory (enable four-verify-presentation mm-failp)))))

(local
 (defthm four-issuer-match
   (let* ((schema (a7-ip-schema ip))
          (credentials (a7-req-credentials request))
          (creq (nth 0 credentials)))
     (implies (equal (a7-validate-request request (list ip)) :valid)
              (and (equal (len credentials) 1)
                   (a7-valid-schema schema)
                   (equal (a7-creq-issuer-pk creq) (a7-ip-pk ip))
                   (equal (a7-creq-schema-digest creq) (a7-schema-digest schema)))))
   :rule-classes nil
   :hints (("Goal"
            :expand ((a7-credentials-ok (a7-req-credentials request) (list ip)))
            :in-theory (union-theories (theory 'ground-zero)
                                       '(a7-validate-request len nth))))))

(local
 (defthm four-bbs-success
   (let* ((pc (nth 0 pcs))
          (schema (a7-ip-schema ip))
          (header (a7-credential-header ip)))
     (implies (not (mm-failp (a7-verify-bbs-proofs 0 (list ip) pcs request ph)))
              (and (not (mm-failp header))
                   (equal (cd7-proof-verify
                           (a7-ip-pk ip) (a7-pc-bbs-proof pc) header ph (a7-pc-disclosed pc)
                           (a7-pc-commitments pc) (a7-schema-message-types schema)
                           (a7-disclosure-states request 0 schema))
                          :valid))))
   :rule-classes nil
   :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
                                             '(a7-verify-bbs-proofs mm-failp nth))))))

(local
 (defthm four-bbs-points
   (let* ((parsed (a7-parse-presentation presentation (list ip) request))
          (pc (nth 0 (nth 0 parsed)))
          (proof (octets-to-proof (a7-pc-bbs-proof pc))))
     (implies (not (eq parsed :invalid))
              (and (not (eq proof :invalid))
                   (equal (a7-pc-commitments pc) (nth 8 proof))
                   (equal (nth 7 proof)
                          (len (nth 0 (a7-message-indexes request 0 (a7-ip-schema ip))))))))
   :rule-classes nil
   :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
                                '(a7-parse-presentation a7-parse-credentials
                                  a7-pc-bbs-proof a7-pc-commitments nth))))))

(local
 (defthm four-statements-views
   (let ((statements (a7-verifier-statements issuers request parsed)))
     (implies (not (mm-failp statements))
              (equal (nth 1 statements)
                     (a7-verifier-views (a7-req-plugins request) issuers (nth 0 parsed) request))))
   :rule-classes nil
   :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
                                             '(a7-verifier-statements mm-failp nth))))))

;; The three registered positions can be any permutation. All refer to
;; the single BBS credential at index 0.

(defun four-at (pes p pid)
  (and (natp p)
       (< p (len pes))
       (equal (a7-pe-credential (nth p pes)) 0)
       (equal (a7-pe-plugin-id (nth p pes)) pid)))

(defun four-layout (request pd pm pe)
  (let ((pes (a7-req-plugins request)))
    (and (equal (len pes) 3)
         (four-at pes pd *dr-plugin-id*)
         (four-at pes pm *pm-plugin-id*)
         (four-at pes pe *a7-plugin-id-device-binding*))))

;; IDX is the signed message list in schema order. The view must use the
;; matching positions inside this very credential's CD5 commitments.
(defun four-view-linked (ip request pc entry view)
  (let* ((schema (a7-ip-schema ip))
         (found (a7-find-attribute schema (a7-pe-attribute entry)))
         (idx (a7-found-idx found))
         (c-idx (nth 0 (a7-message-indexes request 0 schema))))
    (and (not (equal found :none))
         (subsetp-equal idx c-idx)
         (ev-all-commit-p idx (a7-disclosure-states request 0 schema))
         (equal view
                (list 0 (a7-found-attr found) idx
                      (ev-at-positions idx c-idx (a7-pc-commitments pc)))))))

(local
 (defthm four-check-entries-nth
   (let* ((pe (nth i pes))
          (pid (a7-pe-plugin-id pe))
          (ip (nth (a7-pe-credential pe) issuers))
          (found (a7-find-attribute (a7-ip-schema ip) (a7-pe-attribute pe))))
     (implies (and (natp i) (< i (len pes))
                   (not (mm-failp (four-check-entries registry issuers pes own-id))))
              (and (member-equal pid registry)
                   (not (mm-failp (four-check-request pid (a7-found-attr found)
                                                     (a7-pe-params pe) own-id))))))
   :rule-classes nil
   :hints (("Goal" :induct (nth i pes)
            :in-theory (union-theories (theory 'ground-zero)
                          '(nth len four-check-entries mm-failp natp))))))

(local
 (defthm four-entry-verified
   (let* ((issuers (list ip))
          (pes (a7-req-plugins request))
          (entry (nth p pes))
          (found (a7-find-attribute (a7-ip-schema ip) (a7-pe-attribute entry)))
          (pc (nth 0 (nth 0 parsed)))
          (statements (a7-verifier-statements issuers request parsed))
          (view (nth p (nth 1 statements)))
          (nonce (a7-req-nonce request))
          (env (nth 0 statements))
          (outputs (four-verify-entries 0 pes (nth 1 statements) (nth 1 parsed) nonce env own-id))
          (output (four-verify pid (a7-env-context nonce env p) view
                               (a7-pe-params entry) (nth p (nth 1 parsed)) own-id)))
     (implies (and (four-at pes p pid)
                   (equal (a7-validate-request request issuers) :valid)
                   (not (mm-failp (four-check-entries registry issuers pes own-id)))
                   (not (mm-failp statements))
                   (not (mm-failp outputs)))
              (and (member-equal pid registry)
                   (not (mm-failp (four-check-request pid (a7-found-attr found)
                                                     (a7-pe-params entry) own-id)))
                   (four-view-linked ip request pc entry view)
                   (not (mm-failp output))
                   (equal (nth p outputs) output))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance four-check-entries-nth
                             (i p) (issuers (list ip)) (pes (a7-req-plugins request)))
                  (:instance four-verify-entries-nth
                             (i p) (p 0) (pes (a7-req-plugins request))
                             (views (nth 1 (a7-verifier-statements (list ip) request parsed)))
                             (proofs (nth 1 parsed)) (nonce (a7-req-nonce request))
                             (env (nth 0 (a7-verifier-statements (list ip) request parsed))))
                  (:instance four-statements-views (issuers (list ip)))
                  (:instance ev-3-plugin-view (issuers (list ip)) (pcs (nth 0 parsed))))
            :in-theory (union-theories (theory 'ground-zero)
                          '(four-at four-view-linked nth natp))))))

;; The conclusion explicitly names all four checks. There are no additional
;; proof inputs: PARSED, STATEMENTS, the issuer header, the nonce and the
;; returned outputs are read here from the arguments of this single call.

(defun four-checked (ip request presentation own-id answer pd pm pe)
  (let* ((issuers (list ip))
         (schema (a7-ip-schema ip))
         (creq (nth 0 (a7-req-credentials request)))
         (pes (a7-req-plugins request))
         (date (nth pd pes))
         (nym (nth pm pes))
         (dev (nth pe pes))
         (parsed (a7-parse-presentation presentation issuers request))
         (pc (nth 0 (nth 0 parsed)))
         (bbs (octets-to-proof (a7-pc-bbs-proof pc)))
         (proofs (nth 1 parsed))
         (header (a7-credential-header ip))
         (ph (a7-presentation-header request))
         (statements (a7-verifier-statements issuers request parsed))
         (nonce (a7-req-nonce request))
         (env (nth 0 statements))
         (views (nth 1 statements))
         (date-result (dr-date-range-verify (a7-env-context nonce env pd)
                                            (nth pd views) (a7-pe-params date) (nth pd proofs)))
         (nym-result (pm-verify (a7-env-context nonce env pm)
                                (nth pm views) (a7-pe-params nym) (nth pm proofs) own-id))
         (dev-result (ep-device-verify (a7-env-context nonce env pe)
                                       (nth pe views) (a7-pe-params dev) (nth pe proofs))))
    (and (equal (a7-validate-request request issuers) :valid)
         (equal (len (a7-req-credentials request)) 1)
         (a7-valid-schema schema)
         (equal (a7-creq-issuer-pk creq) (a7-ip-pk ip))
         (equal (a7-creq-schema-digest creq) (a7-schema-digest schema))
         (not (equal parsed :invalid))
         (not (equal bbs :invalid))
         (equal (a7-pc-commitments pc) (nth 8 bbs))
         (equal (nth 7 bbs) (len (nth 0 (a7-message-indexes request 0 schema))))
         (not (mm-failp header))
         (not (mm-failp ph))
         (equal (cd7-proof-verify
                 (a7-ip-pk ip) (a7-pc-bbs-proof pc) header ph (a7-pc-disclosed pc)
                 (a7-pc-commitments pc) (a7-schema-message-types schema)
                 (a7-disclosure-states request 0 schema))
                :valid)
         (not (mm-failp statements))
         (four-view-linked ip request pc date (nth pd views))
         (four-view-linked ip request pc nym (nth pm views))
         (four-view-linked ip request pc dev (nth pe views))
         (not (mm-failp date-result))
         (not (mm-failp nym-result))
         (not (mm-failp dev-result))
         (equal (nth pd (nth 1 answer)) date-result)
         (equal (nth pm (nth 1 answer)) nym-result)
         (equal (nth pe (nth 1 answer)) dev-result))))

;; A.7.1.12 with a concrete registration. PD, PM and PE locate the three
;; plugin entries. Their argument checks and proof results are conclusions.
(defthm four-entry-forward
  (let ((answer (four-verify-presentation registry (list ip) request presentation own-id)))
    (implies (and (four-layout request pd pm pe)
                  (not (mm-failp answer)))
             (and (not (mm-failp (four-check-entries registry (list ip)
                                                     (a7-req-plugins request) own-id)))
                  (four-checked ip request presentation own-id answer pd pm pe))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance four-presentation-acceptance (issuers (list ip)))
                 four-issuer-match
                 four-bbs-points
                 (:instance four-bbs-success (ph (a7-presentation-header request))
                            (pcs (nth 0 (a7-parse-presentation presentation (list ip) request))))
                 (:instance four-entry-verified (p pd) (pid *dr-plugin-id*)
                            (parsed (a7-parse-presentation presentation (list ip) request)))
                 (:instance four-entry-verified (p pm) (pid *pm-plugin-id*)
                            (parsed (a7-parse-presentation presentation (list ip) request)))
                 (:instance four-entry-verified (p pe) (pid *a7-plugin-id-device-binding*)
                            (parsed (a7-parse-presentation presentation (list ip) request))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(four-layout four-checked four-verify
                                        (:executable-counterpart equal))))))

;; The A.7.2 registration already implements DATE and device binding.
;; On this layout it only needs PM dispatch to match our specialization.
;; Compare replies without assuming success. Two refusals may agree.

(defun four-requests-agree (registry issuers pes own-id)
  (declare (xargs :measure (acl2-count pes)
                  :hints (("Goal" :in-theory (theory 'ground-zero)))))
  (if (endp pes) t
    (let* ((entry (car pes))
           (pid (a7-pe-plugin-id entry))
           (schema (a7-ip-schema (nth (a7-pe-credential entry) issuers)))
           (attr (a7-found-attr (a7-find-attribute schema (a7-pe-attribute entry))))
           (params (a7-pe-params entry)))
      (and (implies (member-equal pid registry)
                    (equal (ep-envelope-check-request pid attr params)
                           (four-check-request pid attr params own-id)))
           (four-requests-agree registry issuers (cdr pes) own-id)))))

(defun four-verifiers-agree (p pes views proofs nonce env own-id)
  (declare (xargs :measure (acl2-count pes)
                  :hints (("Goal" :in-theory (theory 'ground-zero)))))
  (if (endp pes) t
    (let* ((entry (car pes))
           (pid (a7-pe-plugin-id entry))
           (ec (a7-env-context nonce env p))
           (params (a7-pe-params entry)))
      (and (equal (ep-envelope-verify pid ec (car views) params (car proofs))
                  (four-verify pid ec (car views) params (car proofs) own-id))
           (four-verifiers-agree (+ 1 p) (cdr pes) (cdr views) (cdr proofs)
                                 nonce env own-id)))))

(local
 (defthm four-request-dispatch
   (implies (four-requests-agree registry issuers pes own-id)
            (equal (ep-envelope-check-entries registry issuers pes)
                   (four-check-entries registry issuers pes own-id)))
   :rule-classes nil
   :hints (("Goal" :induct (four-requests-agree registry issuers pes own-id)
            :in-theory (union-theories (theory 'ground-zero)
                          '(four-requests-agree four-check-entries ep-envelope-check-entries mm-failp))))))

(local
 (defthm four-verifier-dispatch
   (implies (four-verifiers-agree p pes views proofs nonce env own-id)
            (equal (ep-envelope-verify-entries p pes views proofs nonce env)
                   (four-verify-entries p pes views proofs nonce env own-id)))
   :rule-classes nil
   :hints (("Goal" :induct (four-verifiers-agree p pes views proofs nonce env own-id)
            :in-theory (union-theories (theory 'ground-zero)
                          '(four-verifiers-agree four-verify-entries ep-envelope-verify-entries
                            mm-failp))))))

(defun four-dispatch-agrees (registry issuers request presentation own-id)
  (let* ((pes (a7-req-plugins request))
         (parsed (a7-parse-presentation presentation issuers request))
         (ph (a7-presentation-header request))
         (statements (a7-verifier-statements issuers request parsed)))
    (and (implies (equal (a7-validate-request request issuers) :valid)
                  (four-requests-agree registry issuers pes own-id))
         (implies (and (equal (a7-validate-request request issuers) :valid)
                       (not (mm-failp (four-check-entries registry issuers pes own-id)))
                       (not (eq parsed :invalid)) (not (mm-failp ph))
                       (not (mm-failp (a7-verify-bbs-proofs 0 issuers (nth 0 parsed) request ph)))
                       (not (mm-failp statements)))
                  (four-verifiers-agree 0 pes (nth 1 statements) (nth 1 parsed)
                                        (a7-req-nonce request) (nth 0 statements) own-id)))))

(defthm four-ep-presentation-same-result
  (implies (four-dispatch-agrees registry issuers request presentation own-id)
           (equal (ep-verify-presentation registry issuers request presentation)
                  (four-verify-presentation registry issuers request presentation own-id)))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance four-request-dispatch (pes (a7-req-plugins request)))
                 (:instance four-verifier-dispatch (p 0) (pes (a7-req-plugins request))
                            (views (nth 1 (a7-verifier-statements
                                           issuers request
                                           (a7-parse-presentation presentation issuers request))))
                            (proofs (nth 1 (a7-parse-presentation presentation issuers request)))
                            (nonce (a7-req-nonce request))
                            (env (nth 0 (a7-verifier-statements
                                         issuers request
                                         (a7-parse-presentation presentation issuers request))))))
           :in-theory (union-theories (theory 'minimal-theory)
                          '(four-dispatch-agrees ep-verify-presentation
                            four-verify-presentation mm-failp
                            (:executable-counterpart equal))))))

;; Connect both existing endpoints. The generic verifier additionally
;; requires its device callback to have the A.7.2 interpretation. For the
;; public-table event that callback is already concrete, and instead the
;; reached primitive reads must agree with their procedure interpretations.

(defthm four-entry-registered-forward
  (let ((answer (a7-verify-presentation registry (list ip) request presentation)))
    (implies (and (four-layout request pd pm pe)
                  (ep-concrete-a7-dispatch-agrees registry (list ip) request presentation)
                  (four-dispatch-agrees registry (list ip) request presentation own-id)
                  (not (mm-failp answer)))
             (and (not (mm-failp (four-check-entries registry (list ip)
                                                     (a7-req-plugins request) own-id)))
                  (four-checked ip request presentation own-id answer pd pm pe))))
  :rule-classes nil
  :hints (("Goal"
           :use (four-entry-forward
                 (:instance ep-concrete-a7-presentation-same-result (issuers (list ip)))
                 (:instance four-ep-presentation-same-result (issuers (list ip))))
           :in-theory (theory 'minimal-theory))))

(defthm four-entry-public-forward
  (let ((answer (ep-verify-presentation registry (list ip) request presentation)))
    (implies (and (four-layout request pd pm pe)
                  (four-dispatch-agrees registry (list ip) request presentation own-id)
                  (ep-concrete-full-verifier-reads-agree sha shake registry (list ip)
                                                         request presentation)
                  (ep-public-presentation-accepts sha shake registry (list ip) request presentation))
             (and (not (mm-failp answer))
                  (not (mm-failp (four-check-entries registry (list ip)
                                                     (a7-req-plugins request) own-id)))
                  (four-checked ip request presentation own-id answer pd pm pe))))
  :rule-classes nil
  :hints (("Goal"
           :use (four-entry-forward
                 (:instance ep-public-presentation-accepts-iff-concrete (issuers (list ip)))
                 (:instance four-ep-presentation-same-result (issuers (list ip))))
           :in-theory (theory 'minimal-theory))))

;; Pointwise reading of FOUR-VIEW-LINKED for any of the three slots.
;; The same b selects a signed message index in C-IDX and a point in the
;; CD5 vector. There is no permutation inferred from commitment values.

(local
 (defthm four-nth-position
   (implies (and (natp j) (< j (len idx)))
            (equal (nth j (ev-at-positions idx c-idx commitments))
                   (nth (cd7-position c-idx (nth j idx)) commitments)))
   :hints (("Goal" :induct (nth j idx) :in-theory (enable ev-at-positions)))))

(local
 (defthm four-assigned-position
   (let ((b (cd7-position c-idx (nth j idx))))
     (implies (and (subsetp-equal idx c-idx) (natp j) (< j (len idx)))
              (and (< b (len c-idx))
                   (equal (nth b c-idx) (nth j idx))
                   (equal (nth j (ev-at-positions idx c-idx commitments))
                          (nth b commitments)))))
   :rule-classes nil
   :hints (("Goal" :use ((:instance ev-member-nth (p j) (l idx)))
            :in-theory (disable cd7-position ev-at-positions)))))

(defthm four-view-signed-position
  (let* ((schema (a7-ip-schema ip))
         (idx (a7-found-idx (a7-find-attribute schema (a7-pe-attribute entry))))
         (c-idx (nth 0 (a7-message-indexes request 0 schema)))
         (b (cd7-position c-idx (nth j idx))))
    (implies (and (four-view-linked ip request pc entry view)
                  (natp j) (< j (len idx)))
             (and (< b (len c-idx))
                  (equal (nth b c-idx) (nth j idx))
                  (equal (nth j (a7-cv-indexes view)) (nth j idx))
                  (equal (nth j (a7-cv-commitments view))
                         (nth b (a7-pc-commitments pc))))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance four-assigned-position
                            (idx (a7-found-idx
                                  (a7-find-attribute (a7-ip-schema ip) (a7-pe-attribute entry))))
                            (c-idx (nth 0 (a7-message-indexes request 0 (a7-ip-schema ip))))
                            (commitments (a7-pc-commitments pc))))
           :in-theory (union-theories (theory 'ground-zero)
                          '(four-view-linked a7-cv-indexes a7-cv-commitments nth)))))
