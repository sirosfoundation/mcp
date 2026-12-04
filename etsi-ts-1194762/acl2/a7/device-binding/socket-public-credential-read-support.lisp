; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-public-full-reader")
(include-book "socket-public-read-trace")

;; The support can overapproximate reads after an earlier rejection.
;; Table agreement on it preserves the actual verifier's result.
(defun ep-request-schema-keys (credentials issuers)
  (if (endp credentials) nil
    (cons (ep-schema-sha-address (a7-ip-schema (car issuers)))
          (ep-request-schema-keys (cdr credentials) (cdr issuers)))))

(defthm ep-credentials-on-agreeing-schema-cells
  (implies (ep-read-cells-agree-p (ep-request-schema-keys credentials issuers) sha other)
           (equal (ep-public-credentials-ok other credentials issuers)
                  (ep-public-credentials-ok sha credentials issuers)))
  :rule-classes nil
  :hints (("Goal" :induct (ep-request-schema-keys credentials issuers)
           :in-theory (union-theories (theory 'ground-zero)
             '(ep-request-schema-keys ep-public-credentials-ok ep-read-cells-agree-p
               ep-read-cell ep-read-only-sha256)))))

(defthm ep-request-validation-on-agreeing-schema-cells
  (implies (ep-read-cells-agree-p (ep-request-schema-keys (a7-req-credentials request) issuers) sha other)
           (equal (ep-public-validate-request other request issuers)
                  (ep-public-validate-request sha request issuers)))
  :rule-classes nil
  :hints (("Goal" :use (:instance ep-credentials-on-agreeing-schema-cells
                          (credentials (a7-req-credentials request)))
           :in-theory (union-theories (theory 'minimal-theory) '(ep-public-validate-request)))))

(defthm ep-xmd-word-on-agreeing-source-cells
  (implies (ep-read-cells-agree-p (ep-read-only-xmd-trace sha msg dst) sha other)
           (equal (ep-read-only-xmd-word other msg dst modulus)
                  (ep-read-only-xmd-word sha msg dst modulus)))
  :rule-classes nil
  :hints (("Goal" :use ep-read-only-xmd-trace-agrees
           :in-theory (union-theories (theory 'minimal-theory) '(ep-read-only-xmd-word)))))

(defun ep-message-map-keys (sha messages types)
  (if (endp messages) nil
    (append (if (and (eq (car types) :octets) (mm-octetsp (car messages)))
                (ep-read-only-xmd-trace sha (car messages) (mm-map-dst *mm-api-id*)) nil)
            (ep-message-map-keys sha (cdr messages) (cdr types)))))

(local (defthm ep-message-map-xmd-at-head
  (implies (ep-read-cells-agree-p
             (ep-read-only-xmd-trace sha (car messages) (mm-map-dst *mm-api-id*)) sha other)
           (equal (ep-read-only-xmd-word other (car messages) (mm-map-dst *mm-api-id*) *mm-r*)
                  (ep-read-only-xmd-word sha (car messages) (mm-map-dst *mm-api-id*) *mm-r*)))
  :hints (("Goal" :use (:instance ep-xmd-word-on-agreeing-source-cells (msg (car messages))
                          (dst (mm-map-dst *mm-api-id*)) (modulus *mm-r*))
           :in-theory (theory 'minimal-theory)))))

(local (defthm ep-message-map-loop-on-agreeing-cells
  (implies (ep-read-cells-agree-p (ep-message-map-keys sha messages types) sha other)
           (equal (ep-read-messages-loop other messages types) (ep-read-messages-loop sha messages types)))
  :rule-classes nil
  :hints (("Goal" :induct (ep-message-map-keys sha messages types)
           :in-theory (union-theories (theory 'ground-zero)
             '(ep-message-map-keys ep-read-messages-loop ep-read-cells-agree-append
               ep-message-map-xmd-at-head ep-read-cells-agree-p))))))

(defthm ep-provision-scalars-on-agreeing-cells
  (implies (ep-read-cells-agree-p (ep-message-map-keys sha messages types) sha other)
           (equal (ep-provision-scalars other messages types) (ep-provision-scalars sha messages types)))
  :rule-classes nil
  :hints (("Goal" :use ep-message-map-loop-on-agreeing-cells
           :in-theory (union-theories (theory 'minimal-theory) '(ep-provision-scalars)))))

(defun ep-credential-domain-keys (sha pk q1 hs header)
  (let ((input (ep-domain-preimage pk q1 hs header)))
    (if (mm-failp input) nil
      (ep-read-only-xmd-trace sha (car input) (mm-h2s-dst *mm-api-id*)))))

(defthm ep-provision-domain-on-agreeing-cells
  (implies (ep-read-cells-agree-p (ep-credential-domain-keys sha pk q1 hs header) sha other)
           (equal (ep-provision-domain other pk q1 hs header) (ep-provision-domain sha pk q1 hs header)))
  :rule-classes nil
  :hints (("Goal" :use (:instance ep-xmd-word-on-agreeing-source-cells
                          (msg (car (ep-domain-preimage pk q1 hs header)))
                          (dst (mm-h2s-dst *mm-api-id*)) (modulus *mm-r*))
           :in-theory (union-theories (theory 'minimal-theory) '(ep-credential-domain-keys ep-provision-domain)))))

(defun ep-credential-setup-keys (sha pk header messages types states)
  (let* ((l (len states)) (idx (car (mm-disclosure-indexes states l)))
         (gens (mm-create-generators (+ l 1) *mm-api-id*)))
    (append (ep-message-map-keys sha messages (mm-select types idx))
            (ep-credential-domain-keys sha pk (nth 0 gens) (mm-slice gens 1 l) header))))

(defthm ep-cd7-on-agreeing-setup-keys
  (implies (ep-read-cells-agree-p (ep-credential-setup-keys sha pk header messages types states) sha other)
           (and (equal (ep-provisioned-cd7-preimage other pk proof header ph messages commitments types states)
                       (ep-provisioned-cd7-preimage sha pk proof header ph messages commitments types states))
                (equal (ep-provisioned-cd7-guards other pk proof header ph messages commitments types states)
                       (ep-provisioned-cd7-guards sha pk proof header ph messages commitments types states))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ep-provision-scalars-on-agreeing-cells
                           (types (mm-select types (car (mm-disclosure-indexes states (len states))))))
                        (:instance ep-provision-domain-on-agreeing-cells
                           (q1 (nth 0 (mm-create-generators (+ (len states) 1) *mm-api-id*)))
                           (hs (mm-slice (mm-create-generators (+ (len states) 1) *mm-api-id*) 1 (len states)))))
           :in-theory (union-theories (theory 'minimal-theory)
                       '(ep-credential-setup-keys ep-provisioned-cd7-preimage ep-provisioned-cd7-guards
                         ep-read-cells-agree-append)))))

(defun ep-public-bbs-credential-keys (sha pk proof header ph messages commitments types states)
  (append (ep-credential-setup-keys sha pk header messages types states)
          (ep-read-only-xmd-trace sha
            (ep-provisioned-cd7-preimage sha pk proof header ph messages commitments types states)
            (cd7-proof-dst *mm-api-id*))))

(defthm ep-bbs-credential-checks-on-agreeing-cells
  (implies (ep-read-cells-agree-p
             (ep-public-bbs-credential-keys sha pk proof header ph messages commitments types states) sha other)
           (and (equal (ep-provisioned-cd7-guards other pk proof header ph messages commitments types states)
                       (ep-provisioned-cd7-guards sha pk proof header ph messages commitments types states))
                (equal (ep-read-only-xmd-word other
                         (ep-provisioned-cd7-preimage other pk proof header ph messages commitments types states)
                         (cd7-proof-dst *mm-api-id*) *mm-r*)
                       (ep-read-only-xmd-word sha
                         (ep-provisioned-cd7-preimage sha pk proof header ph messages commitments types states)
                         (cd7-proof-dst *mm-api-id*) *mm-r*))))
  :rule-classes nil
  :hints (("Goal" :use (ep-cd7-on-agreeing-setup-keys
                        (:instance ep-xmd-word-on-agreeing-source-cells
                          (msg (ep-provisioned-cd7-preimage sha pk proof header ph messages commitments types states))
                          (dst (cd7-proof-dst *mm-api-id*)) (modulus *mm-r*)))
           :in-theory (union-theories (theory 'minimal-theory)
                        '(ep-public-bbs-credential-keys ep-read-cells-agree-append)))))


(defun ep-public-bbs-at-keys (sha issuers request parsed ph k)
  (let* ((ip (nth k issuers)) (pc (nth k (nth 0 parsed))) (schema (a7-ip-schema ip)))
    (ep-public-bbs-credential-keys sha (a7-ip-pk ip) (a7-pc-bbs-proof pc) (a7-credential-header ip) ph
      (a7-pc-disclosed pc) (a7-pc-commitments pc) (a7-schema-message-types schema)
      (a7-disclosure-states request k schema))))

(local (defthm ep-public-bbs-at-key-congruence
  (implies (ep-read-cells-agree-p (ep-public-bbs-at-keys sha issuers request parsed ph k) sha other)
           (equal (ep-public-bbs-at other issuers request parsed ph k)
                  (ep-public-bbs-at sha issuers request parsed ph k)))
  :rule-classes nil
  :hints (("Goal" :use (:instance ep-bbs-credential-checks-on-agreeing-cells
      (pk (a7-ip-pk (nth k issuers))) (proof (a7-pc-bbs-proof (nth k (nth 0 parsed))))
      (header (a7-credential-header (nth k issuers))) (messages (a7-pc-disclosed (nth k (nth 0 parsed))))
      (commitments (a7-pc-commitments (nth k (nth 0 parsed)))) (types (a7-schema-message-types (a7-ip-schema (nth k issuers))))
      (states (a7-disclosure-states request k (a7-ip-schema (nth k issuers)))))
    :in-theory (union-theories (theory 'minimal-theory) '(ep-public-bbs-at-keys ep-public-bbs-at))))))

(defun ep-public-all-bbs-keys (sha issuers request parsed ph n)
  (if (zp n) nil
    (append (ep-public-all-bbs-keys sha issuers request parsed ph (1- n))
            (ep-public-bbs-at-keys sha issuers request parsed ph (1- n)))))

(defthm ep-public-all-bbs-on-agreeing-cells
  (implies (ep-read-cells-agree-p (ep-public-all-bbs-keys sha issuers request parsed ph n) sha other)
           (equal (ep-public-all-bbs other issuers request parsed ph n)
                  (ep-public-all-bbs sha issuers request parsed ph n)))
  :rule-classes nil
  :hints (("Goal" :induct (ep-public-all-bbs-keys sha issuers request parsed ph n)
           :in-theory (union-theories (theory 'ground-zero)
                         '(ep-public-all-bbs-keys ep-public-all-bbs ep-read-cells-agree-append)))
          ("Subgoal *1/2" :use (:instance ep-public-bbs-at-key-congruence (k (1- n))))))

(defun ep-public-disclosure-keys (sha k issuers pcs request)
  (declare (xargs :measure (acl2-count issuers) :hints (("Goal" :in-theory (theory 'ground-zero)))))
  (if (endp issuers) nil
    (let* ((schema (a7-ip-schema (car issuers))) (idx (nth 1 (a7-message-indexes request k schema))))
      (append (ep-message-map-keys sha (a7-pc-disclosed (car pcs)) (mm-select (a7-schema-message-types schema) idx))
              (ep-public-disclosure-keys sha (+ 1 k) (cdr issuers) (cdr pcs) request)))))

(local (defthm ep-disclosure-cstmts-on-agreeing-cells
  (implies (ep-read-cells-agree-p (ep-public-disclosure-keys sha k issuers pcs request) sha other)
           (equal (ep-public-verifier-cstmts other k issuers pcs request)
                  (ep-public-verifier-cstmts sha k issuers pcs request)))
  :rule-classes nil
  :hints (("Goal" :induct (ep-public-disclosure-keys sha k issuers pcs request)
           :in-theory (union-theories (theory 'ground-zero)
                        '(ep-public-disclosure-keys ep-public-verifier-cstmts ep-read-disclosed-scalars
                          ep-read-cells-agree-append)))
          ("Subgoal *1/2" :use (:instance ep-provision-scalars-on-agreeing-cells
               (messages (a7-pc-disclosed (car pcs)))
               (types (mm-select (a7-schema-message-types (a7-ip-schema (car issuers)))
                                 (nth 1 (a7-message-indexes request k (a7-ip-schema (car issuers)))))))))))

(defthm ep-public-envelope-on-agreeing-disclosure-cells
  (implies (ep-read-cells-agree-p (ep-public-disclosure-keys sha 0 issuers (nth 0 parsed) request) sha other)
           (equal (ep-public-verifier-statements other issuers request parsed)
                  (ep-public-verifier-statements sha issuers request parsed)))
  :rule-classes nil
  :hints (("Goal" :use (:instance ep-disclosure-cstmts-on-agreeing-cells (k 0) (pcs (nth 0 parsed)))
           :in-theory (union-theories (theory 'minimal-theory) '(ep-public-verifier-statements)))))
