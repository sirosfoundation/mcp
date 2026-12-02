; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; A.7.1.12 with the A.7.2 device-binding registry entry. EcdsaPopVerify
; checks the request and view, parses the proof, and runs its deterministic
; non-batched checks. The envelope uses its existing BBS and view procedures.

(in-package "ETSI-CD")

(include-book "device-proof")
(include-book "../envelope/views")

(defun ep-proof-body-accepted (ec view params proof)
  (let ((bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params)))
    (eq (ep-device-proof-body ec view params proof bits) :valid)))

(defun ep-device-verify (ec view params proof)
  (let ((bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params)))
    (if (or (eq bits :invalid)
            (not (equal (len (a7-cv-commitments view))
                        (* 2 (ep-limbs-per-coordinate bits)))))
        :invalid
      (case (ep-device-proof-body ec view params proof bits)
        (:valid nil)
        (:abort :abort)
        (otherwise :invalid)))))

(defthm ep-device-verify-acceptance
  (let ((bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params)))
    (iff (equal (ep-device-verify ec view params proof) nil)
         (and (not (eq bits :invalid))
              (equal (len (a7-cv-commitments view)) (* 2 (ep-limbs-per-coordinate bits)))
              (ep-proof-body-accepted ec view params proof))))
  :rule-classes nil
  :hints (("Goal"
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(ep-device-verify ep-proof-body-accepted)))))

(in-theory (disable ep-proof-body-accepted))

(defun ep-envelope-check-request (pid attr params)
  (if (equal pid *a7-plugin-id-device-binding*)
      (if (eq (ep-ecdsa-pop-check-request attr params) :invalid)
          :invalid
        :valid)
    (a7-plugin-check-request pid attr params)))

(defun ep-envelope-verify (pid ec view params proof)
  (if (equal pid *a7-plugin-id-device-binding*)
      (ep-device-verify ec view params proof)
    (a7-plugin-verify pid ec view params proof)))

(defun ep-envelope-check-entries (registry issuers pes)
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
        (let ((checked (ep-envelope-check-request pid (a7-found-attr found)
                                                 (a7-pe-params pe))))
          (if (mm-failp checked)
              checked
            (ep-envelope-check-entries registry issuers (cdr pes))))))))

(defun ep-envelope-verify-entries (p pes views proofs nonce env)
  (declare (xargs :measure (acl2-count pes)
                  :hints (("Goal" :in-theory (theory 'ground-zero)))))
  (if (endp pes)
      nil
    (let* ((pe (car pes))
           (ec (a7-env-context nonce env p))
           (output (ep-envelope-verify (a7-pe-plugin-id pe) ec (car views)
                                       (a7-pe-params pe) (car proofs))))
      (if (mm-failp output)
          output
        (let ((more (ep-envelope-verify-entries (+ 1 p) (cdr pes) (cdr views)
                                                (cdr proofs) nonce env)))
          (if (mm-failp more)
              more
            (cons output more)))))))

(defun ep-verify-presentation (registry issuers request presentation)
  (let* ((pes (a7-req-plugins request))
         (check (if (equal (a7-validate-request request issuers) :valid)
                    (ep-envelope-check-entries registry issuers pes)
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
                      (let ((outputs (ep-envelope-verify-entries
                                      0 pes (nth 1 statements) (nth 1 parsed)
                                      (a7-req-nonce request) (nth 0 statements))))
                        (if (mm-failp outputs)
                            outputs
                          (list disclosed outputs))))))))))))))

(local
 (in-theory (disable ep-envelope-verify ep-envelope-check-request ep-device-verify
                     ep-ecdsa-pop-check-request ep-limbs-per-coordinate
                     a7-validate-request a7-verifier-statements a7-parse-presentation
                     a7-verify-bbs-proofs a7-presentation-header a7-req-plugins
                     a7-pe-plugin-id a7-pe-params a7-req-nonce a7-env-context
                     ep-envelope-verify-entries ep-envelope-check-entries)))

(local
 (defun ep-envelope-entry-ind (i p pes views proofs)
   (if (or (zp i) (endp pes))
       (list p views proofs)
     (ep-envelope-entry-ind (1- i) (1+ p) (cdr pes) (cdr views) (cdr proofs)))))

(local
 (defthm ep-envelope-verify-entries-nth
   (let ((outputs (ep-envelope-verify-entries p pes views proofs nonce env)))
     (implies (and (natp i) (< i (len pes))
                   (integerp p)
                   (not (mm-failp outputs)))
              (let* ((pe (nth i pes))
                     (actual (ep-envelope-verify
                              (a7-pe-plugin-id pe) (a7-env-context nonce env (+ p i))
                              (nth i views) (a7-pe-params pe) (nth i proofs))))
                (and (not (mm-failp actual))
                     (equal (nth i outputs) actual)))))
   :rule-classes nil
   :hints (("Goal" :induct (ep-envelope-entry-ind i p pes views proofs)
            :in-theory (enable ep-envelope-verify-entries mm-failp)))))

(defthm ep-presentation-acceptance
  (let* ((answer (ep-verify-presentation registry issuers request presentation))
         (parsed (a7-parse-presentation presentation issuers request))
         (statements (a7-verifier-statements issuers request parsed)))
    (implies (not (mm-failp answer))
             (and (equal (a7-validate-request request issuers) :valid)
                  (not (equal parsed :invalid))
                  (not (mm-failp statements))
                  (not (mm-failp (a7-verify-bbs-proofs 0 issuers (nth 0 parsed) request
                                                      (a7-presentation-header request)))))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable ep-verify-presentation mm-failp))))

(defthm ep-presentation-device-output
  (let* ((answer (ep-verify-presentation registry issuers request presentation))
         (pes (a7-req-plugins request))
         (pe (nth p pes))
         (parsed (a7-parse-presentation presentation issuers request))
         (statements (a7-verifier-statements issuers request parsed))
         (ec (a7-env-context (a7-req-nonce request) (nth 0 statements) p))
         (view (nth p (nth 1 statements)))
         (params (a7-pe-params pe))
         (bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params)))
    (implies (and (not (mm-failp answer))
                  (natp p) (< p (len pes))
                  (equal (a7-pe-plugin-id pe) *a7-plugin-id-device-binding*))
             (and (not (eq bits :invalid))
                  (equal (len (a7-cv-commitments view)) (* 2 (ep-limbs-per-coordinate bits)))
                  (ep-proof-body-accepted ec view params (nth p (nth 1 parsed)))
                  (equal (nth p (nth 1 answer)) nil))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance ep-envelope-verify-entries-nth
                            (i p) (p 0) (pes (a7-req-plugins request))
                            (views (nth 1 (a7-verifier-statements
                                          issuers request
                                          (a7-parse-presentation presentation issuers request))))
                            (proofs (nth 1 (a7-parse-presentation presentation issuers request)))
                            (nonce (a7-req-nonce request))
                            (env (nth 0 (a7-verifier-statements
                                         issuers request
                                         (a7-parse-presentation presentation issuers request))))))
           :in-theory (enable ep-verify-presentation ep-envelope-verify ep-device-verify
                              ep-proof-body-accepted mm-failp))))
