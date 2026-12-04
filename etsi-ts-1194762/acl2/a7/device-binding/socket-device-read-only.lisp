; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "socket-read-only")

(defun ep-read-only-shake256-16 (shake input)
  (let ((reply (assoc-equal input shake)))
    (if (consp reply) (cdr reply) :invalid)))

(defun ep-read-only-shake-agrees (shake input)
  (let ((reply (ep-shake256-16 input)))
    (and (not (mm-failp reply))
         (equal (ep-read-only-shake256-16 shake input) reply))))

(defun ep-read-only-raw-digest (sha shake address)
  (case (car address)
    (:sha256 (ep-read-only-sha256 sha (cadr address)))
    (:shake256-16 (ep-read-only-shake256-16 shake (cadr address)))
    (:xmd-sha256-48
     (let ((payload (caddr address)))
       (if (mm-failp payload)
           payload
         (ep-read-only-xmd-48 sha payload (cadr address)))))
    (otherwise :invalid)))

(defun ep-read-only-raw-agrees (sha shake address)
  (case (car address)
    (:sha256 (ep-read-only-sha-agrees sha (cadr address)))
    (:shake256-16 (ep-read-only-shake-agrees shake (cadr address)))
    (:xmd-sha256-48
     (let* ((payload (caddr address))
            (dst (cadr address))
            (calls (ep-xmd-48-sha256-inputs payload dst)))
       (or (mm-failp payload)
           (and (<= (len dst) 255)
                (ep-read-only-sha-agrees sha (nth 0 calls))
                (ep-read-only-sha-agrees sha (nth 1 calls))
                (ep-read-only-sha-agrees sha (nth 2 calls))))))
    (otherwise nil)))

(defthm ep-read-only-raw-digest-agrees
  (implies (ep-read-only-raw-agrees sha shake address)
           (equal (ep-read-only-raw-digest sha shake address) (ep-raw-digest address)))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance ep-read-only-xmd-48-agrees
                            (msg (caddr address)) (dst (cadr address))))
           :in-theory (e/d (ep-read-only-raw-digest ep-read-only-raw-agrees ep-raw-digest
                            ep-read-only-sha-agrees ep-read-only-shake-agrees)
                           (ep-read-only-xmd-48 ep-xmd-48-sha256-inputs ep-read-only-sha256
                            ep-read-only-shake256-16 a7-sha256 ep-shake256-16 mm-expand-message-xmd)))))

(defun ep-read-only-device-observation (sha shake key)
  (acl2::b* ((msg (nth 0 key))
             (inner (ep-read-only-sha256 sha msg))
             ((when (mm-failp inner)) inner)
             (binding-input (ep-root-input-with-digest inner (nth 1 key) (nth 2 key)
                                                       (nth 3 key) (nth 4 key) (nth 5 key)))
             (root (ep-read-only-sha256 sha binding-input))
             ((when (mm-failp root)) root)
             (block (ep-read-only-raw-digest sha shake (ep-derivation-address :sm-bits root 0)))
             ((when (mm-failp block)) block))
    (list inner (mod (mm-os2ip inner) *ep-p256-n*) root block)))

(defun ep-read-only-device-agrees (sha shake key)
  (let* ((msg (nth 0 key))
         (binding-input (ep-binding-input-from-logical-address key))
         (root (a7-sha256 binding-input)))
    (and (ep-read-only-sha-agrees sha msg)
         (ep-read-only-sha-agrees sha binding-input)
         (ep-read-only-raw-agrees sha shake (ep-derivation-address :sm-bits root 0)))))

;; The inner SHA reply controls the binding address, which controls the
;; SHAKE address. Each step uses the matching reply at that exact address.
(defthm ep-read-only-device-observation-agrees
  (let* ((msg (nth 0 key))
         (binding-input (ep-binding-input-from-logical-address key))
         (root (a7-sha256 binding-input)))
    (implies (ep-read-only-device-agrees sha shake key)
             (equal (ep-read-only-device-observation sha shake key)
                    (list (a7-sha256 msg) (ep-device-message-representative msg)
                          root (ep-sm-challenge-octets root)))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance ep-device-message-digest-reuse
                            (msg (nth 0 key)) (k (nth 1 key)) (tr (nth 2 key))
                            (oc (nth 3 key)) (link (nth 4 key)) (sm (nth 5 key)))
                 (:instance ep-read-only-raw-digest-agrees
                            (address (ep-derivation-address :sm-bits
                                       (a7-sha256 (ep-binding-input-from-logical-address key)) 0))))
           :in-theory (e/d (ep-read-only-device-agrees ep-read-only-device-observation
                            ep-binding-input-from-logical-address ep-read-only-raw-agrees
                            ep-read-only-sha-agrees ep-read-only-shake-agrees ep-derivation-address ep-derivation-input
                            ep-derivation-transcript-tag ep-derivation-fields ep-raw-digest ep-sm-challenge-octets)
                           (ep-root-input-with-digest ep-binding-hash-input a7-tr ep-read-only-raw-digest
                            ep-read-only-sha256 ep-read-only-shake256-16 a7-sha256 ep-shake256-16 mod mm-os2ip)))))

(defun ep-read-only-socket-device (sha shake registry issuers request presentation p)
  (let ((accepted (ep-socket-read-target registry issuers request presentation p)))
    (if (mm-failp accepted)
        accepted
      (ep-read-only-device-observation sha shake (cdr (assoc-equal :logical-key (nth 1 accepted)))))))

;; Match the observation on the original full-accepted input. In
;; particular the root is the very digest in the certified proof input.
(defthm ep-full-accepted-socket-device-reads
  (let* ((pes (a7-req-plugins request))
         (data (ep-accepted-device-envelope-data registry issuers request presentation p))
         (key (cdr (assoc-equal :logical-key data)))
         (inputs (ep-retained-device-inputs issuers request
                                            (a7-parse-presentation presentation issuers request) p))
         (msg (nth 2 inputs))
         (root (nth 6 inputs)))
    (implies (and (not (mm-failp (ep-verify-presentation registry issuers request presentation)))
                  (natp p) (< p (len pes))
                  (equal (a7-pe-plugin-id (nth p pes)) *a7-plugin-id-device-binding*)
                  (ep-read-only-device-agrees sha shake key))
             (equal (ep-read-only-socket-device sha shake registry issuers request presentation p)
                    (list (a7-sha256 msg) (ep-device-message-representative msg)
                          root (ep-sm-challenge-octets root)))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-socket-read-target-of-full-acceptance
                 ep-accepted-device-envelope-data-message
                 ep-accepted-device-logical-key-from-bytes
                 (:instance ep-read-only-device-observation-agrees
                            (key (cdr (assoc-equal :logical-key
                                       (ep-accepted-device-envelope-data registry issuers request presentation p))))))
           :in-theory (union-theories
                       (theory 'minimal-theory)
                       '(ep-read-only-socket-device ep-retained-device-inputs mm-failp nth nth-0-cons
                         nth-add1 car-cons cdr-cons (:executable-counterpart binary-+))))))

(defun ep-read-only-derivation-row (sha shake role root i b-c)
  (let ((bytes (ep-read-only-raw-digest sha shake (ep-derivation-address role root i))))
    (if (eq role :transfer)
        (ep-transfer-prefix bytes b-c)
      (ep-reduce-word bytes *ep-p256-p*))))

(defun ep-read-only-derivation-rows (sha shake role count i root b-c)
  (if (zp count)
      nil
    (let ((row (ep-read-only-derivation-row sha shake role root i b-c)))
      (if (mm-failp row)
          row
        (let ((rest (ep-read-only-derivation-rows sha shake role (1- count) (1+ i) root b-c)))
          (if (mm-failp rest) rest (cons row rest)))))))

(defun ep-read-only-derivation-rows-agree (sha shake role count i root)
  (if (zp count)
      t
    (and (ep-read-only-raw-agrees sha shake (ep-derivation-address role root i))
         (ep-read-only-derivation-rows-agree sha shake role (1- count) (1+ i) root))))

(local
 (defthm ep-read-only-transfer-row-correct
   (implies (ep-read-only-raw-agrees sha shake (ep-derivation-address :transfer root i))
            (equal (ep-read-only-derivation-row sha shake :transfer root i b-c)
                   (ep-transfer-challenge root i b-c)))
   :hints (("Goal"
            :use (ep-raw-transfer-challenge
                  (:instance ep-read-only-raw-digest-agrees
                             (address (ep-derivation-address :transfer root i))))
            :in-theory (union-theories (theory 'minimal-theory) '(ep-read-only-derivation-row))))))

(local
 (defthm ep-read-only-pa-row-correct
   (implies (ep-read-only-raw-agrees sha shake (ep-derivation-address :pa root i))
            (equal (ep-read-only-derivation-row sha shake :pa root i b-c)
                   (ep-pa-challenge root i)))
   :hints (("Goal"
            :use (ep-raw-pa-challenge
                  (:instance ep-read-only-raw-digest-agrees
                             (address (ep-derivation-address :pa root i))))
            :in-theory (union-theories (theory 'minimal-theory) '(ep-read-only-derivation-row))))))

(local
 (defthm ep-read-only-transfer-rows-correct
   (implies (ep-read-only-derivation-rows-agree sha shake :transfer count i root)
            (equal (ep-read-only-derivation-rows sha shake :transfer count i root b-c)
                   (ep-transfer-challenges-from count i root b-c)))
   :hints (("Goal"
            :induct (ep-read-only-derivation-rows-agree sha shake :transfer count i root)
            :in-theory (disable ep-transfer-challenge ep-read-only-derivation-row
                                ep-read-only-raw-agrees ep-derivation-address mm-failp)))))

(local
 (defthm ep-read-only-pa-rows-correct
   (implies (ep-read-only-derivation-rows-agree sha shake :pa count i root)
            (equal (ep-read-only-derivation-rows sha shake :pa count i root b-c)
                   (ep-pa-challenges-from count i root)))
   :hints (("Goal"
            :induct (ep-read-only-derivation-rows-agree sha shake :pa count i root)
            :in-theory (disable ep-pa-challenge ep-read-only-derivation-row
                                ep-read-only-raw-agrees ep-derivation-address mm-failp)))))

(defun ep-read-only-ecdsa-pop-challenges (sha shake root count b-c profile)
  (acl2::b* ((cs (ep-read-only-derivation-rows sha shake :transfer count 0 root b-c))
             ((when (mm-failp cs)) cs)
             (bits (ep-sm-round-bits (ep-read-only-raw-digest sha shake
                                                             (ep-derivation-address :sm-bits root 0))))
             ((when (mm-failp bits)) bits)
             (es (cond ((equal profile *ep-profile-shared*) bits)
                       ((equal profile *ep-profile-separate*)
                        (ep-read-only-derivation-rows sha shake :pa *ep-sm-rounds* 0 root b-c))
                       (t :invalid)))
             ((when (mm-failp es)) es)
             (e-oc (ep-read-only-derivation-row sha shake :on-curve root 0 b-c))
             ((when (mm-failp e-oc)) e-oc)
             (e-link (ep-read-only-derivation-row sha shake :link root 0 b-c))
             ((when (mm-failp e-link)) e-link))
    (list cs e-oc e-link bits es)))

(defun ep-read-only-ecdsa-pop-challenges-agree (sha shake root count profile)
  (and (ep-read-only-derivation-rows-agree sha shake :transfer count 0 root)
       (ep-read-only-raw-agrees sha shake (ep-derivation-address :sm-bits root 0))
       (implies (equal profile *ep-profile-separate*)
                (ep-read-only-derivation-rows-agree sha shake :pa *ep-sm-rounds* 0 root))
       (ep-read-only-raw-agrees sha shake (ep-derivation-address :on-curve root 0))
       (ep-read-only-raw-agrees sha shake (ep-derivation-address :link root 0))))

(defthm ep-read-only-ecdsa-pop-challenges-correct
  (implies (ep-read-only-ecdsa-pop-challenges-agree sha shake root count profile)
           (equal (ep-read-only-ecdsa-pop-challenges sha shake root count b-c profile)
                  (ep-ecdsa-pop-challenges root count b-c profile)))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-raw-sm-bits ep-raw-on-curve-challenge ep-raw-link-challenge
                 (:instance ep-read-only-raw-digest-agrees (address (ep-derivation-address :sm-bits root 0)))
                 (:instance ep-read-only-raw-digest-agrees (address (ep-derivation-address :on-curve root 0)))
                 (:instance ep-read-only-raw-digest-agrees (address (ep-derivation-address :link root 0))))
           :in-theory (e/d (ep-ecdsa-pop-challenges)
                          (ep-read-only-derivation-rows ep-read-only-derivation-rows-agree ep-read-only-raw-agrees
                           ep-transfer-challenges-from ep-pa-challenges-from (:e ep-pa-challenges-from)
                           ep-read-only-raw-digest ep-derivation-address ep-raw-digest ep-reduce-word
                           ep-on-curve-challenge ep-link-challenge ep-sm-bits ep-sm-round-bits mm-failp)))))

;; The computation uses the original accepted tuple's limb width, profile,
;; repetitions, and root. The only replay premises are raw replies at
;; those derived addresses.
(defthm ep-full-accepted-socket-device-challenges
  (let* ((pes (a7-req-plugins request))
         (params (a7-pe-params (nth p pes)))
         (parsed (a7-parse-presentation presentation issuers request))
         (statements (a7-verifier-statements issuers request parsed))
         (view (nth p (nth 1 statements)))
         (bits (ep-ecdsa-pop-check-request (a7-cv-attribute view) params))
         (inputs (ep-retained-device-inputs issuers request parsed p))
         (root (nth 6 inputs))
         (decoded (nth 1 inputs))
         (count (* 2 (ep-limbs-per-coordinate bits) (nth 2 decoded)))
         (profile (nth 1 decoded))
         (b-c (nth 3 decoded)))
    (implies (and (not (mm-failp (ep-verify-presentation registry issuers request presentation)))
                  (natp p) (< p (len pes))
                  (equal (a7-pe-plugin-id (nth p pes)) *a7-plugin-id-device-binding*)
                  (ep-read-only-ecdsa-pop-challenges-agree sha shake root count profile))
             (equal (ep-read-only-ecdsa-pop-challenges sha shake root count b-c profile)
                    (nth 7 inputs))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-accepted-device-inputs-from-bytes
                 (:instance ep-device-proof-inputs-successful-raw-tuple
                            (ec (a7-env-context (a7-req-nonce request)
                                  (nth 0 (a7-verifier-statements issuers request
                                            (a7-parse-presentation presentation issuers request))) p))
                            (view (nth p (nth 1 (a7-verifier-statements issuers request
                                            (a7-parse-presentation presentation issuers request)))))
                            (params (a7-pe-params (nth p (a7-req-plugins request))))
                            (proof (nth p (nth 1 (a7-parse-presentation presentation issuers request))))
                            (bits (ep-ecdsa-pop-check-request
                                   (a7-cv-attribute (nth p (nth 1 (a7-verifier-statements issuers request
                                             (a7-parse-presentation presentation issuers request)))))
                                   (a7-pe-params (nth p (a7-req-plugins request))))))
                 (:instance ep-read-only-ecdsa-pop-challenges-correct
                            (root (nth 6 (ep-retained-device-inputs issuers request
                                            (a7-parse-presentation presentation issuers request) p)))
                            (count (* 2 (ep-limbs-per-coordinate
                                         (ep-ecdsa-pop-check-request
                                           (a7-cv-attribute (nth p (nth 1 (a7-verifier-statements issuers request
                                             (a7-parse-presentation presentation issuers request)))))
                                           (a7-pe-params (nth p (a7-req-plugins request)))))
                                        (nth 2 (nth 1 (ep-retained-device-inputs issuers request
                                                  (a7-parse-presentation presentation issuers request) p)))))
                            (b-c (nth 3 (nth 1 (ep-retained-device-inputs issuers request
                                           (a7-parse-presentation presentation issuers request) p))))
                            (profile (nth 1 (nth 1 (ep-retained-device-inputs issuers request
                                               (a7-parse-presentation presentation issuers request) p))))))
           :in-theory (union-theories (theory 'minimal-theory) '(ep-retained-device-inputs)))))
