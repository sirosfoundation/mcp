; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")

(include-book "socket-bbs-challenge")
(include-book "oracle-xmd")
(include-book "oracle-profile-words")

;; The selected read returns the exact target and the certified record on
;; the original request and presentation. A rejected verifier returns its
;; rejection unchanged.
(defun ep-socket-read-target (registry issuers request presentation p)
  (let ((data (ep-verify-socket-presentation registry issuers request presentation p)))
    (if (mm-failp data)
        data
      (list (nth 0 (cdr (assoc-equal :logical-key data))) data))))

(defthm ep-socket-read-target-of-full-acceptance
  (let* ((pes (a7-req-plugins request))
         (data (ep-accepted-device-envelope-data registry issuers request presentation p))
         (parsed (a7-parse-presentation presentation issuers request))
         (input (ep-retained-device-inputs issuers request parsed p)))
    (implies (and (not (mm-failp (ep-verify-presentation registry issuers request presentation)))
                  (natp p) (< p (len pes))
                  (equal (a7-pe-plugin-id (nth p pes)) *a7-plugin-id-device-binding*))
             (equal (ep-socket-read-target registry issuers request presentation p)
                    (list (nth 2 input) data))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-verify-socket-presentation-of-full-acceptance
                 ep-accepted-device-envelope-data-message)
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(ep-socket-read-target ep-accepted-device-logical-key
                                        ep-logical-device-address nth-0-cons car-cons)))))

(defun ep-read-only-sha256 (sha input)
  (let ((reply (assoc-equal input sha)))
    (if (consp reply) (cdr reply) :invalid)))

;; Replay XMD against raw SHA bytes. Later addresses depend on the read
;; replies, so the two block addresses are never taken from an independent
;; expansion table.
(defun ep-read-only-xmd-48 (sha msg dst)
  (if (> (len dst) 255)
      :abort
    (acl2::b* ((b0 (ep-read-only-sha256 sha (ep-xmd-b0-input msg dst)))
               ((when (mm-failp b0)) b0)
               (b1 (ep-read-only-sha256 sha (ep-xmd-block-input b0 1 dst)))
               ((when (mm-failp b1)) b1)
               (b2 (ep-read-only-sha256 sha (ep-xmd-block-input (mm-strxor b0 b1) 2 dst)))
               ((when (mm-failp b2)) b2))
      (take 48 (append b1 b2)))))

(defun ep-read-only-sha-agrees (sha input)
  (let ((reply (a7-sha256 input)))
    (and (not (mm-failp reply))
         (equal (ep-read-only-sha256 sha input) reply))))

;; This is finite agreement at exactly the three addresses of the
;; concrete expansion. Matching earlier answers fixes the later keys.
(defthm ep-read-only-xmd-48-agrees
  (let ((calls (ep-xmd-48-sha256-inputs msg dst)))
    (implies (and (<= (len dst) 255)
                  (ep-read-only-sha-agrees sha (nth 0 calls))
                  (ep-read-only-sha-agrees sha (nth 1 calls))
                  (ep-read-only-sha-agrees sha (nth 2 calls)))
             (equal (ep-read-only-xmd-48 sha msg dst)
                    (mm-expand-message-xmd msg dst 48))))
  :rule-classes nil
  :hints (("Goal"
           :use ep-xmd-48-via-sha256-inputs
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(ep-read-only-xmd-48 ep-read-only-sha-agrees
                                        ep-xmd-48-sha256-inputs nth nth-0-cons
                                        nth-add1 car-cons cdr-cons
                                        (:executable-counterpart binary-+))))))

;; BBS and EPH replay use their original scalar and field moduli.
(defun ep-read-only-xmd-word (sha msg dst modulus)
  (ep-reduce-word (ep-read-only-xmd-48 sha msg dst) modulus))

(defthm ep-read-only-xmd-word-agrees
  (let ((calls (ep-xmd-48-sha256-inputs msg dst)))
    (implies (and (<= (len dst) 255)
                  (ep-read-only-sha-agrees sha (nth 0 calls))
                  (ep-read-only-sha-agrees sha (nth 1 calls))
                  (ep-read-only-sha-agrees sha (nth 2 calls)))
             (equal (ep-read-only-xmd-word sha msg dst modulus)
                    (ep-reduce-word (mm-expand-message-xmd msg dst 48) modulus))))
  :rule-classes nil
  :hints (("Goal" :use ep-read-only-xmd-48-agrees
                  :in-theory (union-theories (theory 'minimal-theory) '(ep-read-only-xmd-word)))))

(defun ep-socket-bbs-challenge-payload (issuers request presentation p)
  (let* ((parsed (a7-parse-presentation presentation issuers request))
         (k (a7-pe-credential (nth p (a7-req-plugins request))))
         (ip (nth k issuers))
         (pc (nth k (nth 0 parsed)))
         (schema (a7-ip-schema ip)))
    (ep-cd7-proof-challenge-preimage
     (a7-ip-pk ip) (a7-pc-bbs-proof pc) (a7-credential-header ip)
     (a7-presentation-header request) (a7-pc-disclosed pc) (a7-pc-commitments pc)
     (a7-schema-message-types schema) (a7-disclosure-states request k schema))))

(defun ep-socket-bbs-challenge-reads (issuers request presentation p)
  (ep-xmd-48-sha256-inputs (ep-socket-bbs-challenge-payload issuers request presentation p)
                          (cd7-proof-dst *mm-api-id*)))

(defun ep-read-only-socket-bbs-challenge (sha issuers request presentation p)
  (ep-read-only-xmd-word sha (ep-socket-bbs-challenge-payload issuers request presentation p)
                         (cd7-proof-dst *mm-api-id*) *mm-r*))

(local
 (defthm ep-read-only-scalar-at-bbs-dst
   (let* ((dst (cd7-proof-dst *mm-api-id*))
          (calls (ep-xmd-48-sha256-inputs msg dst)))
     (implies (and (ep-read-only-sha-agrees sha (nth 0 calls))
                   (ep-read-only-sha-agrees sha (nth 1 calls))
                   (ep-read-only-sha-agrees sha (nth 2 calls)))
              (equal (ep-read-only-xmd-word sha msg dst *mm-r*)
                     (mm-hash-to-scalar msg dst))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance ep-read-only-xmd-word-agrees (dst (cd7-proof-dst *mm-api-id*))
                              (modulus *mm-r*))
                  (:instance ep-xmd-48-via-sha256-inputs (dst (cd7-proof-dst *mm-api-id*))))
            :in-theory (e/d (mm-hash-to-scalar ep-reduce-word mm-failp)
                            (mm-expand-message-xmd ep-xmd-48-sha256-inputs a7-sha256
                             ep-read-only-sha-agrees mm-os2ip mod take))))))

;; At the original selected CD7 address the scalar from the three reads
;; equals the challenge carried in the very proof that full verification
;; accepted.
(defthm ep-full-accepted-socket-bbs-read-challenge
  (let* ((pes (a7-req-plugins request))
         (calls (ep-socket-bbs-challenge-reads issuers request presentation p))
         (read (ep-socket-read-target registry issuers request presentation p))
         (proof (cdr (assoc-equal :bbs-proof (nth 1 read)))))
    (implies (and (not (mm-failp (ep-verify-presentation registry issuers request presentation)))
                  (natp p) (< p (len pes))
                  (equal (a7-pe-plugin-id (nth p pes)) *a7-plugin-id-device-binding*)
                  (ep-read-only-sha-agrees sha (nth 0 calls))
                  (ep-read-only-sha-agrees sha (nth 1 calls))
                  (ep-read-only-sha-agrees sha (nth 2 calls)))
             (equal (ep-read-only-socket-bbs-challenge sha issuers request presentation p)
                    (nth 10 (octets-to-proof proof)))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-socket-read-target-of-full-acceptance
                 ep-verify-socket-presentation-of-full-acceptance
                 ep-verified-socket-cd7-challenge-check
                 (:instance ep-read-only-scalar-at-bbs-dst
                            (msg (ep-socket-bbs-challenge-payload issuers request presentation p))))
           :in-theory (union-theories
                       (theory 'minimal-theory)
                       '(ep-read-only-socket-bbs-challenge ep-socket-bbs-challenge-reads
                         ep-socket-bbs-challenge-payload ep-accepted-device-envelope-data
                         ep-verifier-envelope-data assoc-equal nth nth-0-cons nth-add1
                         car-cons cdr-cons (:executable-counterpart binary-+))))))
