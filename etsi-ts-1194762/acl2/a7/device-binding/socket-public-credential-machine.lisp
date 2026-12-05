; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-public-xmd-machine-jobs")

(local (defthm ep-source-xmd-empty-jobs-keys
  (equal (ep-source-xmd-jobs-keys sha nil) nil)
  :hints (("Goal" :in-theory (enable ep-source-xmd-jobs-keys)))))

(local (defthm ep-source-xmd-trace-append-empty
  (equal (append (ep-read-only-xmd-trace sha msg dst) nil)
         (ep-read-only-xmd-trace sha msg dst))
  :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
                               '(ep-read-only-xmd-trace binary-append))))))

(defun ep-source-map-jobs (messages types)
  (if (endp messages) nil
    (let ((rest (ep-source-map-jobs (cdr messages) (cdr types))))
      (if (and (eq (car types) :octets) (mm-octetsp (car messages)))
          (cons (cons (car messages) (mm-map-dst *mm-api-id*)) rest)
        rest))))

(defthm ep-source-map-jobs-keys
  (equal (ep-source-xmd-jobs-keys sha (ep-source-map-jobs messages types))
         (ep-message-map-keys sha messages types))
  :hints (("Goal" :induct (ep-source-map-jobs messages types)
                  :in-theory (union-theories (theory 'ground-zero)
                               '(ep-source-map-jobs ep-source-xmd-jobs-keys ep-message-map-keys)))))

(defun ep-source-disclosure-jobs (k issuers pcs request)
  (declare (xargs :measure (acl2-count issuers)))
  (if (endp issuers) nil
    (let* ((schema (a7-ip-schema (car issuers)))
           (indexes (nth 1 (a7-message-indexes request k schema))))
      (append (ep-source-map-jobs (a7-pc-disclosed (car pcs))
               (mm-select (a7-schema-message-types schema) indexes))
              (ep-source-disclosure-jobs (+ 1 k) (cdr issuers) (cdr pcs) request)))))

(defthm ep-source-disclosure-jobs-keys
  (equal (ep-source-xmd-jobs-keys sha (ep-source-disclosure-jobs k issuers pcs request))
         (ep-public-disclosure-keys sha k issuers pcs request))
  :hints (("Goal" :induct (ep-source-disclosure-jobs k issuers pcs request)
                  :in-theory (union-theories (theory 'ground-zero)
                               '(ep-source-disclosure-jobs ep-public-disclosure-keys ep-source-xmd-empty-jobs-keys
                                 ep-source-map-jobs-keys ep-source-xmd-jobs-keys-append)))))

(defun ep-source-domain-jobs (pk q1 hs header)
  (let ((input (ep-domain-preimage pk q1 hs header)))
    (if (mm-failp input) nil
      (list (cons (car input) (mm-h2s-dst *mm-api-id*))))))

(defthm ep-source-domain-jobs-keys
  (equal (ep-source-xmd-jobs-keys sha (ep-source-domain-jobs pk q1 hs header))
         (ep-credential-domain-keys sha pk q1 hs header))
  :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
                               '(ep-source-domain-jobs ep-source-xmd-jobs-keys
                                 ep-credential-domain-keys ep-source-xmd-trace-append-empty
                                 binary-append car-cons cdr-cons)))))

(defun ep-source-credential-setup-jobs (pk header messages types states)
  (let* ((l (len states))
         (idx (car (mm-disclosure-indexes states l)))
         (gens (mm-create-generators (+ l 1) *mm-api-id*)))
    (append (ep-source-map-jobs messages (mm-select types idx))
            (ep-source-domain-jobs pk (nth 0 gens) (mm-slice gens 1 l) header))))

(defthm ep-source-credential-setup-jobs-keys
  (equal (ep-source-xmd-jobs-keys sha (ep-source-credential-setup-jobs pk header messages types states))
         (ep-credential-setup-keys sha pk header messages types states))
  :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
                               '(ep-source-credential-setup-jobs ep-credential-setup-keys
                                 ep-source-map-jobs-keys ep-source-domain-jobs-keys
                                 ep-source-xmd-jobs-keys-append)))))

(defun ep-source-bbs-setup-at (issuers request parsed k)
  (let* ((ip (nth k issuers)) (pc (nth k (nth 0 parsed))) (schema (a7-ip-schema ip)))
    (ep-source-credential-setup-jobs
     (a7-ip-pk ip) (a7-credential-header ip) (a7-pc-disclosed pc)
     (a7-schema-message-types schema) (a7-disclosure-states request k schema))))

(defun ep-source-bbs-setup-jobs (issuers request parsed n)
  (if (zp n) nil
    (append (ep-source-bbs-setup-jobs issuers request parsed (1- n))
            (ep-source-bbs-setup-at issuers request parsed (1- n)))))

(defun ep-source-bbs-challenge-at (sha issuers request parsed ph k)
  (let* ((ip (nth k issuers)) (pc (nth k (nth 0 parsed))) (schema (a7-ip-schema ip)))
    (ep-provisioned-cd7-preimage sha (a7-ip-pk ip) (a7-pc-bbs-proof pc)
      (a7-credential-header ip) ph (a7-pc-disclosed pc) (a7-pc-commitments pc)
      (a7-schema-message-types schema) (a7-disclosure-states request k schema))))

(defun ep-source-bbs-challenge-jobs (sha issuers request parsed ph n)
  (if (zp n) nil
    (append (ep-source-bbs-challenge-jobs sha issuers request parsed ph (1- n))
            (list (cons (ep-source-bbs-challenge-at sha issuers request parsed ph (1- n))
                        (cd7-proof-dst *mm-api-id*))))))

(local (defthm ep-source-bbs-at-stage-challenge
  (implies (ep-read-cells-agree-p (ep-source-xmd-jobs-keys sha (ep-source-bbs-setup-at issuers request parsed k))
                                sha other)
           (equal (ep-source-bbs-challenge-at other issuers request parsed ph k)
                  (ep-source-bbs-challenge-at sha issuers request parsed ph k)))
  :rule-classes nil
  :hints (("Goal" :use
           (:instance ep-cd7-on-agreeing-setup-keys
             (pk (a7-ip-pk (nth k issuers))) (proof (a7-pc-bbs-proof (nth k (nth 0 parsed))))
             (header (a7-credential-header (nth k issuers))) (messages (a7-pc-disclosed (nth k (nth 0 parsed))))
             (commitments (a7-pc-commitments (nth k (nth 0 parsed))))
             (types (a7-schema-message-types (a7-ip-schema (nth k issuers))))
             (states (a7-disclosure-states request k (a7-ip-schema (nth k issuers)))))
                  :in-theory (union-theories (theory 'minimal-theory)
                               '(ep-source-bbs-challenge-at ep-source-bbs-setup-at ep-source-credential-setup-jobs-keys))))))

(defthm ep-source-bbs-stage-challenges
  (implies (ep-read-cells-agree-p (ep-source-xmd-jobs-keys sha (ep-source-bbs-setup-jobs issuers request parsed n))
                                sha other)
           (equal (ep-source-bbs-challenge-jobs other issuers request parsed ph n)
                  (ep-source-bbs-challenge-jobs sha issuers request parsed ph n)))
  :rule-classes nil
  :hints (("Goal" :induct (ep-source-bbs-setup-jobs issuers request parsed n)
                  :in-theory (union-theories (theory 'ground-zero)
                               '(ep-source-bbs-setup-jobs ep-source-bbs-challenge-jobs
                                 ep-source-xmd-jobs-keys-append ep-read-cells-agree-append)))
          ("Subgoal *1/2" :use ((:instance ep-source-bbs-at-stage-challenge (k (1- n)))))))

(local (defthm ep-source-bbs-at-support-factors
  (equal (ep-public-bbs-at-keys sha issuers request parsed ph k)
         (append (ep-source-xmd-jobs-keys sha (ep-source-bbs-setup-at issuers request parsed k))
                 (ep-read-only-xmd-trace sha (ep-source-bbs-challenge-at sha issuers request parsed ph k)
                   (cd7-proof-dst *mm-api-id*))))
  :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
                               '(ep-public-bbs-at-keys ep-public-bbs-credential-keys
                                 ep-source-bbs-setup-at ep-source-credential-setup-jobs-keys ep-source-bbs-challenge-at))))))

(defthm ep-source-bbs-stages-cover-all-keys
  (iff (ep-read-cells-agree-p (ep-public-all-bbs-keys sha issuers request parsed ph n) sha other)
       (and (ep-read-cells-agree-p (ep-source-xmd-jobs-keys sha (ep-source-bbs-setup-jobs issuers request parsed n)) sha other)
            (ep-read-cells-agree-p (ep-source-xmd-jobs-keys sha (ep-source-bbs-challenge-jobs sha issuers request parsed ph n))
                                  sha other)))
  :rule-classes nil
  :hints (("Goal" :induct (ep-source-bbs-setup-jobs issuers request parsed n)
                  :in-theory (union-theories (theory 'ground-zero)
                               '(ep-public-all-bbs-keys ep-source-bbs-at-support-factors
                                 ep-source-bbs-setup-jobs ep-source-bbs-challenge-jobs ep-source-xmd-jobs-keys
                                 ep-source-xmd-jobs-keys-append ep-read-cells-agree-append
                                 ep-source-xmd-trace-append-empty binary-append car-cons cdr-cons)))))

(defun ep-source-credential-first-jobs (issuers request parsed)
  (append (ep-source-bbs-setup-jobs issuers request parsed (len issuers))
          (ep-source-disclosure-jobs 0 issuers (nth 0 parsed) request)))

(defun ep-source-credential-first-keys (sha issuers request parsed)
  (append (ep-request-schema-keys (a7-req-credentials request) issuers)
          (ep-source-xmd-jobs-keys sha (ep-source-credential-first-jobs issuers request parsed))))

;; Read the schema cells and obtain the issuer and disclosed scalar words
;; before allowing the derived BBS challenge preimage or device envelope.
(defun ep-source-drive-credential-setup (cache sha issuers request parsed)
  (ep-source-drive-xmd-jobs
   (ep-source-load-keys (ep-request-schema-keys (a7-req-credentials request) issuers) cache sha)
   sha (ep-source-credential-first-jobs issuers request parsed)))

(defthm ep-source-drive-credential-setup-loads
  (implies (ep-source-snapshot-consistent-p cache sha)
           (equal (ep-source-drive-credential-setup cache sha issuers request parsed)
                  (ep-source-load-keys (ep-source-credential-first-keys sha issuers request parsed) cache sha)))
  :rule-classes nil
  :hints (("Goal" :use (:instance ep-source-drive-xmd-jobs-loads
                           (cache (ep-source-load-keys (ep-request-schema-keys (a7-req-credentials request) issuers) cache sha))
                           (jobs (ep-source-credential-first-jobs issuers request parsed)))
                  :in-theory (union-theories (theory 'minimal-theory)
                               '(ep-source-drive-credential-setup ep-source-credential-first-keys
                                 ep-source-load-keys-consistent ep-source-load-keys-compose)))))

(defun ep-source-drive-credentials (cache sha issuers request parsed ph)
  (let ((next (ep-source-drive-credential-setup cache sha issuers request parsed)))
    (ep-source-drive-xmd-jobs next sha (ep-source-bbs-challenge-jobs next issuers request parsed ph (len issuers)))))

(defun ep-source-credential-keys (sha issuers request parsed ph)
  (append (ep-source-credential-first-keys sha issuers request parsed)
          (ep-source-xmd-jobs-keys sha (ep-source-bbs-challenge-jobs sha issuers request parsed ph (len issuers)))))

(defthm ep-source-drive-credentials-loads
  (implies (ep-source-snapshot-consistent-p cache sha)
           (equal (ep-source-drive-credentials cache sha issuers request parsed ph)
                  (ep-source-load-keys (ep-source-credential-keys sha issuers request parsed ph) cache sha)))
  :rule-classes nil
  :hints (("Goal" :use
           (ep-source-drive-credential-setup-loads
            (:instance ep-source-load-keys-agrees (keys (ep-source-credential-first-keys sha issuers request parsed)) (source sha))
            (:instance ep-source-bbs-stage-challenges (n (len issuers))
              (other (ep-source-load-keys (ep-source-credential-first-keys sha issuers request parsed) cache sha)))
            (:instance ep-source-drive-xmd-jobs-loads
              (cache (ep-source-load-keys (ep-source-credential-first-keys sha issuers request parsed) cache sha))
              (jobs (ep-source-bbs-challenge-jobs sha issuers request parsed ph (len issuers)))))
                  :in-theory (union-theories (theory 'minimal-theory)
                               '(ep-source-credential-keys ep-source-drive-credentials ep-source-credential-first-keys
                                 ep-source-credential-first-jobs ep-source-load-keys-consistent ep-source-load-keys-compose
                                 ep-source-xmd-jobs-keys-append ep-read-cells-agree-append)))))

(defthm ep-source-credential-keys-cover-original
  (implies (ep-read-cells-agree-p (ep-source-credential-keys sha issuers request parsed ph) sha other)
           (and (ep-read-cells-agree-p (ep-request-schema-keys (a7-req-credentials request) issuers) sha other)
                (ep-read-cells-agree-p (ep-public-all-bbs-keys sha issuers request parsed ph (len issuers)) sha other)
                (ep-read-cells-agree-p (ep-public-disclosure-keys sha 0 issuers (nth 0 parsed) request) sha other)))
  :rule-classes nil
  :hints (("Goal" :use (:instance ep-source-bbs-stages-cover-all-keys (n (len issuers)))
                  :in-theory (union-theories (theory 'minimal-theory)
                               '(ep-source-credential-keys ep-source-credential-first-keys ep-source-credential-first-jobs
                                 ep-source-disclosure-jobs-keys ep-source-xmd-jobs-keys-append ep-read-cells-agree-append)))))

(defthm ep-source-drive-credentials-ready
  (let ((next (ep-source-drive-credentials cache sha issuers request parsed ph)))
    (implies (ep-source-snapshot-consistent-p cache sha)
             (and (ep-source-snapshot-consistent-p next sha)
                  (ep-read-cells-agree-p (ep-request-schema-keys (a7-req-credentials request) issuers) sha next)
                  (ep-read-cells-agree-p (ep-public-all-bbs-keys sha issuers request parsed ph (len issuers)) sha next)
                  (ep-read-cells-agree-p (ep-public-disclosure-keys sha 0 issuers (nth 0 parsed) request) sha next))))
  :rule-classes nil
  :hints (("Goal" :use (ep-source-drive-credentials-loads
                         (:instance ep-source-load-keys-agrees (keys (ep-source-credential-keys sha issuers request parsed ph)) (source sha))
                         (:instance ep-source-credential-keys-cover-original
                            (other (ep-source-load-keys (ep-source-credential-keys sha issuers request parsed ph) cache sha))))
                  :in-theory (union-theories (theory 'minimal-theory) '(ep-source-load-keys-consistent)))))
