; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Annex A.7.1.12 with the pseudonym/1 registry entry from A.7.4. The registry's
; verifier identifier is explicit. The parser, BBS verifier, and view construction
; are the envelope's. Only plugin dispatch adds a concrete pseudonym case.

(in-package "ETSI-CD")

(include-book "model")
(include-book "../envelope/views")

;; The first message recomputed by PseudonymVerify: nym, T1, and T2.
(defun pm-first-message (view params parsed)
  (let* ((setup (pm-pseudonym-setup (a7-cv-attribute view) params))
         (op (nth 3 setup))
         (z (nth 4 setup))
         (gens (mm-commitment-generators *mm-api-id*))
         (nym (nth 1 parsed))
         (c (nth 2 parsed))
         (zm (nth 3 parsed))
         (zs (nth 4 parsed)))
    (list nym
          (pm-recompute-t1 (a7-cv-commitments view) zm zs c (nth 0 gens) (nth 1 gens))
          (pm-recompute-t2 op z zm nym c))))

(defun pm-envelope-check-request (pid attr params own-id)
  (if (equal pid *pm-plugin-id*)
      (pm-check-request attr params own-id)
    (a7-plugin-check-request pid attr params)))

(defun pm-envelope-verify (pid ec view params proof own-id)
  (if (equal pid *pm-plugin-id*)
      (pm-verify ec view params proof own-id)
    (a7-plugin-verify pid ec view params proof)))

(defun pm-envelope-check-entries (registry issuers pes own-id)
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
        (let ((checked (pm-envelope-check-request pid (a7-found-attr found)
                                                 (a7-pe-params pe) own-id)))
          (if (mm-failp checked)
              checked
            (pm-envelope-check-entries registry issuers (cdr pes) own-id)))))))

(defun pm-envelope-verify-entries (p pes views proofs nonce env own-id)
  (declare (xargs :measure (acl2-count pes)
                  :hints (("Goal" :in-theory (theory 'ground-zero)))))
  (if (endp pes)
      nil
    (let* ((pe (car pes))
           (ec (a7-env-context nonce env p))
           (output (pm-envelope-verify (a7-pe-plugin-id pe) ec (car views)
                                       (a7-pe-params pe) (car proofs) own-id)))
      (if (mm-failp output)
          output
        (let ((more (pm-envelope-verify-entries (+ 1 p) (cdr pes) (cdr views)
                                               (cdr proofs) nonce env own-id)))
          (if (mm-failp more)
              more
            (cons output more)))))))

(defun pm-verify-presentation (registry issuers request presentation own-id)
  (let* ((pes (a7-req-plugins request))
         (check (if (equal (a7-validate-request request issuers) :valid)
                    (pm-envelope-check-entries registry issuers pes own-id)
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
                      (let ((outputs (pm-envelope-verify-entries
                                      0 pes (nth 1 statements) (nth 1 parsed)
                                      (a7-req-nonce request) (nth 0 statements) own-id)))
                        (if (mm-failp outputs)
                            outputs
                          (list disclosed outputs))))))))))))))

(local
 (in-theory (disable pm-envelope-verify pm-envelope-check-request
                     a7-validate-request a7-verifier-statements a7-parse-presentation
                     a7-verify-bbs-proofs a7-presentation-header a7-req-plugins
                     a7-pe-plugin-id a7-pe-params a7-req-nonce a7-env-context
                     pm-envelope-verify-entries pm-envelope-check-entries)))

(local
 (defun pm-envelope-entry-ind (i p pes views proofs)
   (if (or (zp i) (endp pes))
       (list p views proofs)
     (pm-envelope-entry-ind (1- i) (1+ p) (cdr pes) (cdr views) (cdr proofs)))))

(local
 (defthm pm-envelope-verify-entries-nth
   (let ((outputs (pm-envelope-verify-entries p pes views proofs nonce env own-id)))
     (implies (and (natp i) (< i (len pes))
                   (integerp p)
                   (not (mm-failp outputs)))
              (let* ((pe (nth i pes))
                     (actual (pm-envelope-verify
                              (a7-pe-plugin-id pe) (a7-env-context nonce env (+ p i))
                              (nth i views) (a7-pe-params pe) (nth i proofs) own-id)))
                (and (not (mm-failp actual))
                     (equal (nth i outputs) actual)))))
   :rule-classes nil
   :hints (("Goal" :induct (pm-envelope-entry-ind i p pes views proofs)
            :in-theory (enable pm-envelope-verify-entries mm-failp)))))

(defthm pm-presentation-acceptance
  (let* ((answer (pm-verify-presentation registry issuers request presentation own-id))
         (parsed (a7-parse-presentation presentation issuers request))
         (statements (a7-verifier-statements issuers request parsed)))
    (implies (not (mm-failp answer))
             (and (equal (a7-validate-request request issuers) :valid)
                  (not (equal parsed :invalid))
                  (not (mm-failp statements))
                  (not (mm-failp (a7-verify-bbs-proofs 0 issuers (nth 0 parsed) request
                                                      (a7-presentation-header request)))))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable pm-verify-presentation mm-failp))))

(defthm pm-presentation-pseudonym-output
  (let* ((answer (pm-verify-presentation registry issuers request presentation own-id))
         (pes (a7-req-plugins request))
         (pe (nth p pes))
         (parsed (a7-parse-presentation presentation issuers request))
         (statements (a7-verifier-statements issuers request parsed))
         (ec (a7-env-context (a7-req-nonce request) (nth 0 statements) p))
         (output (pm-verify ec (nth p (nth 1 statements)) (a7-pe-params pe)
                            (nth p (nth 1 parsed)) own-id)))
    (implies (and (not (mm-failp answer))
                  (natp p) (< p (len pes))
                  (equal (a7-pe-plugin-id pe) *pm-plugin-id*))
             (and (not (mm-failp output))
                  (equal (nth p (nth 1 answer)) output))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance pm-envelope-verify-entries-nth
                            (i p) (p 0) (pes (a7-req-plugins request))
                            (views (nth 1 (a7-verifier-statements
                                          issuers request
                                          (a7-parse-presentation presentation issuers request))))
                            (proofs (nth 1 (a7-parse-presentation presentation issuers request)))
                            (nonce (a7-req-nonce request))
                            (env (nth 0 (a7-verifier-statements
                                         issuers request
                                         (a7-parse-presentation presentation issuers request))))))
           :in-theory (e/d (pm-verify-presentation pm-envelope-verify mm-failp)
                           (pm-verify)))))
