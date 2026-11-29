; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; EV-C: completeness of the envelope, Annex A clauses A.7.1.11 and
; A.7.1.12, with the date-range provers of A.7.3.7.4.
;
; In words: "Whatever the randomness, a presentation from present passes
; verify_presentation."
;
; Statement (no hypothesis "issuer parameters with valid schemas": present runs
; validate_request, which checks them): for credentials (that issue returned), issuers = the
; issuer parameters of those credentials in request order, slots from prepare_credential with
; the committed attributes of the request, a registry and provers of "date-range/1" only, and
; any randomness: whenever present returns a presentation, verify_presentation(issuers, request,
; presentation) returns (disclosed, outputs) with outputs[p] = params_p for every entry and
; disclosed[k] the pairs (request.credentials[k].disclose[d], value) of the disclosed values of
; credential k
;                                                                     ev-c-completeness.
; Built on CD-9 (b) (the BBS proofs; ev-bbs-proof-valid), EV-2'/EV-3' (prover and verifier
; compute the same env and views), RP-3 (c) (the date-range proofs), and the round trip of the
; presentation encoding (ev-parse-encode-presentation).
; Representation: the credential positions of the plugin entries are naturals
; (ev-positions-natp: the type fact of Table A.7.1.6-1; without it the theorem is false,
; since validate_request
; checks only k < Length(issuers)). The hypothesis that the credentials are outputs of issue is
; not needed (present's own checks give what the proof uses), so it is dropped, which makes
; the theorem stronger. "A registry and provers of date-range/1 only": "date-range/1" is in
; the registry (other ids may be too) and every prover is the date-range prover.

(in-package "ETSI-CD")

(include-book "honest")
(include-book "../range/completeness")
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/sets" :dir :system))

(local (in-theory (disable a7-cat-list a7-fail-in a7-var8 a7-var16 a7-var32 a7-uint
                           mm-octetsp)))
(local (in-theory (disable a7-schema-id a7-schema-attributes a7-attr-name a7-attr-kind
                           a7-attr-type-id a7-attr-count a7-attr-bits a7-attr-blind
                           a7-ip-schema a7-ip-pk a7-found-pos a7-found-attr a7-found-idx
                           a7-req-audience a7-req-nonce a7-req-credentials a7-req-plugins
                           a7-creq-issuer-pk a7-creq-schema-digest a7-creq-disclose
                           a7-pe-plugin-id a7-pe-credential a7-pe-attribute a7-pe-params
                           a7-pc-disclosed a7-pc-bbs-proof a7-pc-commitments
                           a7-slot-issuer-params a7-slot-names a7-slot-indexes
                           a7-slot-commitments a7-slot-commitment-rands
                           a7-cred-issuer-params a7-cred-signature a7-cred-messages
                           a7-ci-credential a7-ci-attribute a7-ci-messages
                           a7-cm-index a7-cm-value a7-cm-opening a7-cm-commitment
                           a7-cv-credential a7-cv-attribute a7-cv-indexes a7-cv-commitments)))

(local
 (defthm ev-pc-accessors-of-list
   (and (equal (a7-pc-disclosed (list a b c)) a)
        (equal (a7-pc-bbs-proof (list a b c)) b)
        (equal (a7-pc-commitments (list a b c)) c))
   :hints (("Goal" :in-theory (enable a7-pc-disclosed a7-pc-bbs-proof a7-pc-commitments)))))

;; =============================================================================================
;; Statement helpers
;; =============================================================================================

;; slots[k] = prepare_credential(credentials[k], committed_attributes(request, k, schema_k),
;; rngs[k]) for every k (from position K).
(defun ev-prepared-slots-p (k slots credentials request rngs)
  (declare (xargs :measure (acl2-count credentials)))
  (if (endp credentials)
      t
    (and (equal (car slots)
                (a7-prepare-credential
                 (car credentials)
                 (a7-committed-attributes request k
                                          (a7-ip-schema (a7-cred-issuer-params (car credentials))))
                 (car rngs)))
         (ev-prepared-slots-p (+ 1 k) (cdr slots) (cdr credentials) request (cdr rngs)))))

;; Every prover is the date-range prover.
(defun ev-date-provers-p (provers)
  (if (atom provers)
      t
    (and (equal (car provers) *dr-plugin-id*)
         (ev-date-provers-p (cdr provers)))))

;; The credential positions of the plugin entries are naturals.
(defun ev-positions-natp (pes)
  (if (atom pes)
      t
    (and (natp (a7-pe-credential (car pes)))
         (ev-positions-natp (cdr pes)))))

;; disclosed[k]: the pairs (request.credentials[k].disclose[d], values[d]) of the values
;; select(messages_k, d_idx_k).
(defun ev-disclosed-pairs (k credentials request)
  (declare (xargs :measure (acl2-count credentials)))
  (if (endp credentials)
      nil
    (cons (a7-pairs (a7-creq-disclose (nth k (a7-req-credentials request)))
                    (mm-select (a7-cred-messages (car credentials))
                               (nth 1 (a7-message-indexes
                                       request k
                                       (a7-ip-schema (a7-cred-issuer-params (car credentials)))))))
          (ev-disclosed-pairs (+ 1 k) (cdr credentials) request))))

;; outputs: params_p for every entry.
(defun ev-params-of (pes)
  (if (endp pes)
      nil
    (cons (a7-pe-params (car pes)) (ev-params-of (cdr pes)))))

;; The BBS proofs carry the slots' commitments (present's check).
(defun ev-bps-carry-p (bps slots)
  (if (endp bps)
      t
    (and (equal (nth 8 (octets-to-proof (car bps))) (a7-slot-commitments (car slots)))
         (ev-bps-carry-p (cdr bps) (cdr slots)))))

;; The slots' issuer parameters and indexes as holder_statements checks them.
(defun ev-slots-idx-ok (k credentials slots request)
  (declare (xargs :measure (acl2-count credentials)))
  (if (endp credentials)
      t
    (let ((ip (a7-cred-issuer-params (car credentials))))
      (and (equal (a7-slot-issuer-params (car slots)) ip)
           (equal (a7-slot-indexes (car slots))
                  (nth 0 (a7-message-indexes request k (a7-ip-schema ip))))
           (ev-slots-idx-ok (+ 1 k) (cdr credentials) (cdr slots) request)))))

(local
 (defthm ev-slots-idx-ok-of-holder-loop
   (implies (not (mm-failp (a7-holder-loop k credentials slots request)))
            (ev-slots-idx-ok k credentials slots request))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (mm-failp) (a7-credential-statement a7-disclosed-scalars
                                               a7-message-indexes
                                               ev-message-indexes-offset-form
                                               ev-cstmt-is-tr))))))

(local
 (defun ev-nth-ind-4 (i j a b c)
   (if (or (zp i) (endp b))
       (list i j a b c)
     (ev-nth-ind-4 (- i 1) (+ 1 j) (cdr a) (cdr b) (cdr c)))))

(local
 (defthm ev-nth-prepared-slots
   (implies (and (ev-prepared-slots-p j slots credentials request rngs)
                 (natp i) (natp j) (< i (len credentials)))
            (equal (nth i slots)
                   (a7-prepare-credential
                    (nth i credentials)
                    (a7-committed-attributes request (+ j i)
                                             (a7-ip-schema (a7-cred-issuer-params
                                                            (nth i credentials))))
                    (nth i rngs))))
   :hints (("Goal" :induct (ev-nth-ind-4 i j slots credentials rngs)
            :in-theory (disable a7-prepare-credential a7-committed-attributes)))))

(local
 (defthm ev-nth-slots-idx-ok
   (implies (and (ev-slots-idx-ok j credentials slots request)
                 (natp i) (natp j) (< i (len credentials)))
            (and (equal (a7-slot-issuer-params (nth i slots))
                        (a7-cred-issuer-params (nth i credentials)))
                 (equal (a7-slot-indexes (nth i slots))
                        (car (a7-message-indexes
                              request (+ j i)
                              (a7-ip-schema (a7-cred-issuer-params (nth i credentials))))))))
   :hints (("Goal" :induct (ev-nth-ind-4 i j slots credentials credentials)
            :expand ((ev-slots-idx-ok j credentials slots request))
            :in-theory (disable a7-message-indexes ev-message-indexes-offset-form
                                ev-slots-idx-ok)))))

(local
 (defthm ev-nth-bps-carry
   (implies (and (ev-bps-carry-p bps slots) (natp i) (< i (len bps)))
            (equal (nth 8 (octets-to-proof (nth i bps)))
                   (a7-slot-commitments (nth i slots))))
   :hints (("Goal" :induct (ev-nth-ind-4 i i bps bps slots)
            :in-theory (disable octets-to-proof)))))

(local
 (defthm ev-nth-pcs-of
   (implies (and (natp i) (< i (len bps)))
            (equal (nth i (ev-pcs-of dvs bps))
                   (list (nth i dvs) (nth i bps) (nth 8 (octets-to-proof (nth i bps))))))
   :hints (("Goal" :induct (ev-nth-ind-4 i i dvs bps bps)
            :in-theory (disable octets-to-proof)))))

;; =============================================================================================
;; The holder's loop and present's BBS loop
;; =============================================================================================

(local
 (defthm ev-present-bbs-facts
   (let ((bps (a7-present-bbs k credentials slots issuers request ph rngs)))
     (implies (not (mm-failp bps))
              (and (ev-bps-carry-p bps slots)
                   (equal (len bps) (len credentials))
                   (true-listp bps))))
   :hints (("Goal" :in-theory (e/d (mm-failp) (a7-bbs-proof octets-to-proof
                                                a7-disclosure-states))))))

(local
 (defun ev-hl-ind (k credentials slots bps rngs)
   (declare (xargs :measure (acl2-count credentials)))
   (if (endp credentials)
       (list k slots bps rngs)
     (ev-hl-ind (+ 1 k) (cdr credentials) (cdr slots) (cdr bps) (cdr rngs)))))

(local
 (defthm ev-issuers-of-facts
   (and (equal (car (a7-issuers-of credentials)) (a7-cred-issuer-params (car credentials)))
        (equal (cdr (a7-issuers-of credentials)) (a7-issuers-of (cdr credentials)))
        (equal (len (a7-issuers-of credentials)) (len credentials)))))

(local
 (defthm ev-holder-loop-shape
   (let ((hl (a7-holder-loop k credentials slots request)))
     (implies (not (mm-failp hl))
              (and (true-listp (car hl))
                   (true-listp (cadr hl))
                   (not (equal (car hl) :abort))
                   (not (equal (car hl) :invalid))
                   (consp hl))))
   :hints (("Goal" :in-theory (e/d (mm-failp) (a7-credential-statement a7-disclosed-scalars
                                               a7-message-indexes
                                               ev-message-indexes-offset-form
                                               ev-cstmt-is-tr))))))

;; verifier_statements' credential statements on the parse of the presentation are the
;; holder's.
(defthm ev-verifier-cstmts-of-holder
  (let ((hl (a7-holder-loop k credentials slots request)))
    (implies (and (not (mm-failp hl))
                  (ev-bps-carry-p bps slots)
                  (equal (len bps) (len credentials)))
             (equal (a7-verifier-cstmts k (a7-issuers-of credentials) (ev-pcs-of (nth 1 hl) bps)
                                        request)
                    (nth 0 hl))))
  :hints (("Goal" :induct (ev-hl-ind k credentials slots bps rngs)
           :in-theory (e/d (mm-failp) (a7-credential-statement a7-disclosed-scalars
                                       a7-message-indexes ev-message-indexes-offset-form
                                       octets-to-proof ev-cstmt-is-tr)))))

;; ---------------------------------------------------------------------------------------------
;; verify_presentation's BBS loop on the parse of present's presentation

(local
 (defthm ev-bbs-valid-rw
   (let* ((ip (a7-cred-issuer-params cred))
          (schema (a7-ip-schema ip))
          (states (a7-disclosure-states request k schema))
          (mi (a7-message-indexes request k schema))
          (proof (a7-bbs-proof cred ph states rands attempt-rngs)))
     (implies (and (not (mm-failp proof))
                   (a7-valid-schema schema))
              (equal (cd7-proof-verify (a7-ip-pk ip) proof (a7-credential-header ip) ph
                                       (mm-select (a7-cred-messages cred) (nth 1 mi))
                                       (nth 8 (octets-to-proof proof))
                                       (a7-schema-message-types schema) states)
                     :valid)))
   :hints (("Goal" :use ev-bbs-proof-valid
            :in-theory (theory 'minimal-theory)))))

(local
 (defthm ev-bbs-valid-rw2
   (let* ((ip (a7-cred-issuer-params cred))
          (schema (a7-ip-schema ip))
          (states (a7-disclosure-states request k schema)))
     (implies (and (equal proof (a7-bbs-proof cred ph states rands attempt-rngs))
                   (not (mm-failp proof))
                   (equal dv (mm-select (a7-cred-messages cred)
                                        (nth 1 (a7-message-indexes request k schema))))
                   (a7-valid-schema schema))
              (equal (cd7-proof-verify (a7-ip-pk ip) proof (a7-credential-header ip) ph dv
                                       (nth 8 (octets-to-proof proof))
                                       (a7-schema-message-types schema) states)
                     :valid)))
   :hints (("Goal" :use ev-bbs-proof-valid
            :in-theory (theory 'minimal-theory)))))

(local
 (defthm ev-car-valid-schemas
   (implies (and (a7-valid-schemas issuers) (consp issuers))
            (and (a7-valid-schema (a7-ip-schema (car issuers)))
                 (a7-valid-schemas (cdr issuers))))))

(defun ev-bbs-ok (k credentials slots request ph rngs bps)
  (declare (xargs :measure (acl2-count credentials)))
  (if (endp credentials)
      t
    (let ((schema (a7-ip-schema (a7-cred-issuer-params (car credentials)))))
      (and (equal (car bps)
                  (a7-bbs-proof (car credentials) ph (a7-disclosure-states request k schema)
                                (a7-slot-commitment-rands (car slots)) (car rngs)))
           (not (mm-failp (car bps)))
           (ev-bbs-ok (+ 1 k) (cdr credentials) (cdr slots) request ph (cdr rngs) (cdr bps))))))

(defun ev-dvs-ok (k credentials request dvs)
  (declare (xargs :measure (acl2-count credentials)))
  (if (endp credentials)
      t
    (and (equal (car dvs)
                (mm-select (a7-cred-messages (car credentials))
                           (nth 1 (a7-message-indexes
                                   request k
                                   (a7-ip-schema (a7-cred-issuer-params (car credentials)))))))
         (ev-dvs-ok (+ 1 k) (cdr credentials) request (cdr dvs)))))

(local
 (defthm ev-bbs-ok-of-present-bbs
   (let ((bps (a7-present-bbs k credentials slots (a7-issuers-of credentials) request ph rngs)))
     (implies (not (mm-failp bps))
              (ev-bbs-ok k credentials slots request ph rngs bps)))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (mm-failp) (a7-bbs-proof octets-to-proof
                                                a7-disclosure-states))))))

(local
 (defthm ev-dvs-ok-of-holder-loop
   (let ((hl (a7-holder-loop k credentials slots request)))
     (implies (not (mm-failp hl))
              (ev-dvs-ok k credentials request (nth 1 hl))))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (mm-failp) (a7-credential-statement a7-disclosed-scalars
                                               a7-message-indexes
                                               ev-message-indexes-offset-form
                                               ev-cstmt-is-tr))))))

(local
 (defun ev-vb-ind (k credentials slots rngs bps dvs)
   (declare (xargs :measure (acl2-count credentials)))
   (if (endp credentials)
       (list k slots rngs bps dvs)
     (ev-vb-ind (+ 1 k) (cdr credentials) (cdr slots) (cdr rngs) (cdr bps) (cdr dvs)))))

(local
 (defthm ev-verify-bbs-of-oks
   (implies (and (ev-bbs-ok k credentials slots request ph rngs bps)
                 (ev-dvs-ok k credentials request dvs)
                 (equal (len bps) (len credentials))
                 (a7-valid-schemas (a7-issuers-of credentials)))
            (equal (a7-verify-bbs-proofs k (a7-issuers-of credentials) (ev-pcs-of dvs bps)
                                         request ph)
                   (ev-disclosed-pairs k credentials request)))
   :hints (("Goal" :induct (ev-vb-ind k credentials slots rngs bps dvs)
            :in-theory (e/d (mm-failp)
                            (a7-bbs-proof cd7-proof-verify a7-disclosure-states
                             a7-message-indexes ev-message-indexes-offset-form
                             a7-credential-header ev-header-is-tr octets-to-proof
                             a7-valid-schema mm-select a7-pairs a7-schema-message-types
                             ev-bbs-valid-rw))))))

(defthm ev-verify-bbs-of-present
  (let ((hl (a7-holder-loop k credentials slots request))
        (bps (a7-present-bbs k credentials slots (a7-issuers-of credentials) request ph rngs)))
    (implies (and (not (mm-failp hl))
                  (not (mm-failp bps))
                  (a7-valid-schemas (a7-issuers-of credentials)))
             (equal (a7-verify-bbs-proofs k (a7-issuers-of credentials) (ev-pcs-of (nth 1 hl) bps)
                                          request ph)
                    (ev-disclosed-pairs k credentials request))))
  :hints (("Goal" :use (ev-bbs-ok-of-present-bbs ev-dvs-ok-of-holder-loop
                        (:instance ev-present-bbs-facts (issuers (a7-issuers-of credentials)))
                        (:instance ev-verify-bbs-of-oks
                                   (bps (a7-present-bbs k credentials slots
                                                        (a7-issuers-of credentials) request ph
                                                        rngs))
                                   (dvs (nth 1 (a7-holder-loop k credentials slots request)))))
           :in-theory (theory 'minimal-theory))))

;; ---------------------------------------------------------------------------------------------
;; The round trip conditions (present-parse.lisp) for present's presentation

(local
 (defthm ev-len-states-loop-2
   (implies (and (natp x) (natp l))
            (equal (len (a7-states-loop x l c d)) (nfix (- l x))))))

(local
 (defthm ev-len-disclosure-states
   (equal (len (a7-disclosure-states request k schema))
          (len (a7-schema-message-types schema)))
   :hints (("Goal" :in-theory (e/d (a7-disclosure-states) (a7-message-indexes
                                                            ev-message-indexes-offset-form))))))

(local
 (defthm ev-nth-issuers-of
   (implies (< (nfix k) (len credentials))
            (equal (nth k (a7-issuers-of credentials))
                   (a7-cred-issuer-params (nth k credentials))))
   :hints (("Goal" :in-theory (enable nth)))))

;; The facts per credential: the disclosed values ...
(local
 (defthm ev-cpart-values
   (let* ((cred (nth k cf))
          (ip (a7-cred-issuer-params cred))
          (schema (a7-ip-schema ip))
          (mi (a7-message-indexes request k schema))
          (dv (mm-select (a7-cred-messages cred) (nth 1 mi))))
     (implies (and (natp k) (< k (len cf))
                   (equal (a7-validate-request request (a7-issuers-of cf)) :valid)
                   (a7-valid-schemas (a7-issuers-of cf))
                   (a7-values-short dv)
                   (not (mm-failp (a7-disclosed-scalars ip (nth 1 mi) dv))))
              (and (ev-values-ok dv)
                   (equal (len dv) (len (nth 1 mi)))
                   (< (len dv) 65536))))
   :hints (("Goal"
            :use ((:instance ev-3-indexes-valid
                             (schema (a7-ip-schema (a7-cred-issuer-params (nth k cf)))))
                  (:instance ev-len-message-types-of-valid
                             (schema (a7-ip-schema (a7-cred-issuer-params (nth k cf)))))
                  (:instance ev-valid-schemas-nth (issuers (a7-issuers-of cf)))
                  (:instance ev-all-octets-of-select (issuers (a7-issuers-of cf))
                             (sub (nth 1 (a7-message-indexes
                                          request k
                                          (a7-ip-schema (a7-cred-issuer-params (nth k cf)))))))
                  (:instance ev-values-ok-when-scalars
                             (vs (mm-select (a7-cred-messages (nth k cf))
                                            (nth 1 (a7-message-indexes
                                                    request k
                                                    (a7-ip-schema
                                                     (a7-cred-issuer-params (nth k cf)))))))
                             (ts (mm-select (a7-schema-message-types
                                             (a7-ip-schema (a7-cred-issuer-params (nth k cf))))
                                            (nth 1 (a7-message-indexes
                                                    request k
                                                    (a7-ip-schema
                                                     (a7-cred-issuer-params (nth k cf)))))))
                             (api-id *mm-api-id*))
                  (:instance ev-len-of-valid-indexes-bound
                             (c (nth 1 (a7-message-indexes
                                        request k
                                        (a7-ip-schema (a7-cred-issuer-params (nth k cf))))))
                             (l (len (a7-schema-message-types
                                      (a7-ip-schema (a7-cred-issuer-params (nth k cf))))))))
            :in-theory (e/d (a7-disclosed-scalars)
                            (a7-message-indexes ev-message-indexes-offset-form
                             a7-validate-request a7-valid-schema a7-valid-schemas
                             mm-messages-to-scalars a7-schema-message-types
                             ev-values-ok ev-all-octets-p mm-select a7-values-short
                             ev-3-indexes-valid ev-len-message-types-of-valid
                             ev-valid-schemas-nth ev-all-octets-of-select
                             ev-values-ok-when-scalars ev-len-of-valid-indexes-bound))))))

;; ... and the BBS proof.
(local
 (defthm ev-cpart-bbs
   (let* ((ip (a7-cred-issuer-params cred))
          (schema (a7-ip-schema ip))
          (mi (a7-message-indexes request k schema))
          (states (a7-disclosure-states request k schema))
          (bp (a7-bbs-proof cred ph states rands rng))
          (pr (octets-to-proof bp)))
     (implies (and (a7-valid-schema schema)
                   (not (mm-failp bp)))
              (and (mm-octetsp bp)
                   (<= (len bp) *a7-max-bbs-proof*)
                   (not (equal pr :invalid))
                   (equal (nth 7 pr) (len (nth 0 mi)))
                   (equal (len (nth 8 pr)) (len (nth 0 mi))))))
   :hints (("Goal"
            :use ((:instance ev-bbs-proof-valid (attempt-rngs rng))
                  (:instance ev-bbs-proof-length
                             (proof (a7-bbs-proof cred ph
                                                  (a7-disclosure-states
                                                   request k
                                                   (a7-ip-schema (a7-cred-issuer-params cred)))
                                                  rands rng))
                             (pk (a7-ip-pk (a7-cred-issuer-params cred)))
                             (header (a7-credential-header (a7-cred-issuer-params cred)))
                             (values (mm-select (a7-cred-messages cred)
                                                (nth 1 (a7-message-indexes
                                                        request k
                                                        (a7-ip-schema
                                                         (a7-cred-issuer-params cred))))))
                             (cms (nth 8 (octets-to-proof
                                          (a7-bbs-proof cred ph
                                                        (a7-disclosure-states
                                                         request k
                                                         (a7-ip-schema (a7-cred-issuer-params
                                                                        cred)))
                                                        rands rng))))
                             (types (a7-schema-message-types
                                     (a7-ip-schema (a7-cred-issuer-params cred))))
                             (states (a7-disclosure-states
                                      request k
                                      (a7-ip-schema (a7-cred-issuer-params cred)))))
                  (:instance ev-3-indexes-are-disclosure-indexes
                             (schema (a7-ip-schema (a7-cred-issuer-params cred))))
                  (:instance ev-len-message-types-of-valid
                             (schema (a7-ip-schema (a7-cred-issuer-params cred)))))
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(mm-octetsp ev-proof-octets-p ev-len-disclosure-states
                                         car-cons cdr-cons nth (:e zp) fix))))))

(defun ev-vals-ok (k credentials request dvs)
  (declare (xargs :measure (acl2-count credentials)))
  (if (endp credentials)
      t
    (let* ((ip (a7-cred-issuer-params (car credentials)))
           (mi (a7-message-indexes request k (a7-ip-schema ip))))
      (and (a7-values-short (car dvs))
           (not (mm-failp (a7-disclosed-scalars ip (nth 1 mi) (car dvs))))
           (ev-vals-ok (+ 1 k) (cdr credentials) request (cdr dvs))))))

(local
 (defthm ev-vals-ok-of-holder-loop
   (let ((hl (a7-holder-loop k credentials slots request)))
     (implies (not (mm-failp hl))
              (ev-vals-ok k credentials request (nth 1 hl))))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (mm-failp) (a7-credential-statement a7-disclosed-scalars
                                               a7-message-indexes
                                               ev-message-indexes-offset-form
                                               ev-cstmt-is-tr))))))

(local
 (defthm ev-car-of-nthcdr
   (implies (consp (nthcdr k l))
            (and (equal (car (nthcdr k l)) (nth k l))
                 (< (nfix k) (len l))))
   :hints (("Goal" :in-theory (enable nth nthcdr)))))

(local
 (defthm ev-cdr-of-nthcdr
   (implies (natp k)
            (equal (cdr (nthcdr k l)) (nthcdr (+ 1 k) l)))
   :rule-classes nil))

(local
 (defun ev-cp2-ind (k cf slots rngs bps dvs)
   (declare (xargs :measure (nfix (- (len cf) (nfix k)))))
   (if (or (not (natp k)) (>= k (len cf)))
       (list k cf slots rngs bps dvs)
     (ev-cp2-ind (+ 1 k) cf (cdr slots) (cdr rngs) (cdr bps) (cdr dvs)))))

(local
 (defthm ev-consp-nthcdr
   (implies (natp k)
            (equal (consp (nthcdr k l)) (< k (len l))))))

(local
 (defthm ev-cparts-step
   (let* ((cred (nth k cf))
          (ip (a7-cred-issuer-params cred))
          (mi (a7-message-indexes request k (a7-ip-schema ip)))
          (pr (octets-to-proof (car bps))))
     (implies (and (ev-bbs-ok k (nthcdr k cf) slots request ph rngs bps)
                   (ev-dvs-ok k (nthcdr k cf) request dvs)
                   (ev-vals-ok k (nthcdr k cf) request dvs)
                   (natp k)
                   (< k (len cf))
                   (equal (a7-validate-request request (a7-issuers-of cf)) :valid)
                   (a7-valid-schemas (a7-issuers-of cf)))
              (and (ev-values-ok (car dvs))
                   (equal (len (car dvs)) (len (nth 1 mi)))
                   (< (len (car dvs)) 65536)
                   (mm-octetsp (car bps))
                   (<= (len (car bps)) *a7-max-bbs-proof*)
                   (not (equal pr :invalid))
                   (equal (nth 7 pr) (len (nth 0 mi)))
                   (equal (len (nth 8 pr)) (len (nth 0 mi)))
                   (ev-bbs-ok (+ 1 k) (nthcdr (+ 1 k) cf) (cdr slots) request ph (cdr rngs)
                              (cdr bps))
                   (ev-dvs-ok (+ 1 k) (nthcdr (+ 1 k) cf) request (cdr dvs))
                   (ev-vals-ok (+ 1 k) (nthcdr (+ 1 k) cf) request (cdr dvs)))))
   :hints (("Goal"
            :expand ((ev-bbs-ok k (nthcdr k cf) slots request ph rngs bps)
                     (ev-dvs-ok k (nthcdr k cf) request dvs)
                     (ev-vals-ok k (nthcdr k cf) request dvs))
            :use ((:instance ev-cpart-values)
                  (:instance ev-cpart-bbs (cred (nth k cf))
                             (rands (a7-slot-commitment-rands (car slots)))
                             (rng (car rngs)))
                  (:instance ev-car-of-nthcdr (l cf))
                  (:instance ev-cdr-of-nthcdr (l cf))
                  (:instance ev-consp-nthcdr (l cf))
                  (:instance ev-valid-schemas-nth (issuers (a7-issuers-of cf))))
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(ev-nth-issuers-of ev-issuers-of-facts nfix natp
                                         (:e zp) car-cons cdr-cons))))))

(local
 (defthm ev-cparts-of-oks
   (implies (and (ev-bbs-ok k (nthcdr k cf) slots request ph rngs bps)
                 (ev-dvs-ok k (nthcdr k cf) request dvs)
                 (ev-vals-ok k (nthcdr k cf) request dvs)
                 (equal (len bps) (- (len cf) k))
                 (true-listp bps)
                 (natp k)
                 (<= k (len cf))
                 (equal (a7-validate-request request (a7-issuers-of cf)) :valid)
                 (a7-valid-schemas (a7-issuers-of cf)))
            (ev-cparts-ok k (a7-issuers-of (nthcdr k cf)) request dvs bps))
   :hints (("Goal" :induct (ev-cp2-ind k cf slots rngs bps dvs)
            :in-theory (disable ev-cparts-step a7-bbs-proof a7-disclosure-states
                                a7-message-indexes ev-message-indexes-offset-form
                                octets-to-proof a7-validate-request a7-valid-schemas
                                a7-disclosed-scalars ev-values-ok mm-select a7-values-short
                                ev-bbs-ok ev-dvs-ok ev-vals-ok))
           ("Subgoal *1/2" :use ev-cparts-step
            :expand ((ev-cparts-ok k (a7-issuers-of (nthcdr k cf)) request dvs bps)))
           ("Subgoal *1/1" :expand ((ev-cparts-ok k (a7-issuers-of (nthcdr k cf)) request dvs
                                                  bps))))))

(local (in-theory (disable ev-cparts-step ev-cpart-values ev-cpart-bbs ev-car-of-nthcdr
                           ev-consp-nthcdr)))

;; =============================================================================================
;; The plugin entries
;; =============================================================================================

;; Every credential position of the entries is below N.
(defun ev-positions-below (pes n)
  (if (atom pes)
      t
    (and (< (a7-pe-credential (car pes)) n)
         (ev-positions-below (cdr pes) n))))

(local
 (defthm ev-positions-below-of-plugins-ok
   (implies (a7-plugins-ok pes prev issuers)
            (ev-positions-below pes (len issuers)))
   :hints (("Goal" :in-theory (disable a7-find-attribute)))))

;; DateRangeProve's success: the bounds were accepted and the input has one message.
(local
 (defthm ev-date-prove-facts
   (implies (not (mm-failp (dr-date-range-prove mw ec input params rng)))
            (and (not (equal (dr-date-range-setup (a7-ci-attribute input) params) :invalid))
                 (consp (a7-ci-messages input))))
   :hints (("Goal" :in-theory (e/d (mm-failp) (dr-date-range-setup rp-range-proof-gen))))))

(local
 (defthm ev-consp-params-when-setup
   (implies (not (equal (dr-date-range-setup attr params) :invalid))
            (consp params))
   :rule-classes nil
   :hints (("Goal" :in-theory (enable dr-date-range-setup dr-decode-date-params a7-read-u8
                                      a7-read-uint a7-read)))))

(local
 (defthm ev-committed-input-attribute
   (let ((input (a7-committed-input slot credential k attribute)))
     (implies (not (equal input :invalid))
              (equal (a7-ci-attribute input)
                     (a7-found-attr (a7-find-attribute
                                     (a7-ip-schema (a7-slot-issuer-params slot)) attribute)))))
   :hints (("Goal" :in-theory (disable a7-find-attribute a7-committed-messages)))))

(local
 (defthm ev-slot-not-fail-when-input
   (implies (not (equal (a7-committed-input slot credential k attribute) :invalid))
            (not (mm-failp slot)))
   :hints (("Goal" :in-theory (enable mm-failp)))))

;; The date-range prover's output is an octet string.
(local
 (defthm ev-ubl-of-point-to-octets
   (acl2::unsigned-byte-listp 8 (mm-point-to-octets-e1 p))
   :hints (("Goal" :use curve-g1-encode-octets))))

(local
 (defthm ev-ubl-of-i2osp
   (acl2::unsigned-byte-listp 8 (mm-i2osp x n))
   :hints (("Goal" :use mm-octetsp-of-i2osp
            :in-theory (e/d (mm-octetsp) (mm-octetsp-of-i2osp mm-i2osp))))))

(local
 (defthm ev-octetsp-of-rp-digits-to-octets
   (mm-octetsp (rp-digits-to-octets ds zs))
   :hints (("Goal" :in-theory (e/d (mm-octetsp) (mm-i2osp))))))

(local
 (defthm ev-octetsp-of-date-proof
   (implies (not (mm-failp (dr-date-range-prove mw ec input params rng)))
            (mm-octetsp (dr-date-range-prove mw ec input params rng)))
   :hints (("Goal"
            :use ((:instance rp-6-gen-encoding
                             (inst *dr-instance*)
                             (n (- (nth 1 (dr-date-range-setup (a7-ci-attribute input) params))
                                   (nth 0 (dr-date-range-setup (a7-ci-attribute input) params))))
                             (v (- (a7-cm-value (nth 0 (a7-ci-messages input)))
                                   (nth 0 (dr-date-range-setup (a7-ci-attribute input) params))))
                             (s (a7-cm-opening (nth 0 (a7-ci-messages input))))
                             (binding (list ec (a7-attr-name (a7-ci-attribute input)) params
                                            (nth 0 (dr-date-range-setup (a7-ci-attribute input)
                                                                        params))
                                            (nth 1 (dr-date-range-setup (a7-ci-attribute input)
                                                                        params))
                                            (a7-cm-commitment (nth 0 (a7-ci-messages input)))))))
            :in-theory (e/d (mm-failp rp-proof-to-octets)
                            (rp-range-proof-gen rp-gen-tuple dr-date-range-setup
                             rp-digits-to-octets))))))

;; One plugin entry, in three steps: the verifier's view is the prover's (EV-3' (d)) ...
(local
 (defthm ev-entry-view
   (let ((input (a7-committed-input (nth k slots) (nth k credentials) k (a7-pe-attribute pe))))
     (implies (and (natp k)
                   (< k (len credentials))
                   (equal (a7-pe-credential pe) k)
                   (ev-prepared-slots-p 0 slots credentials request prep-rngs)
                   (ev-slots-idx-ok 0 credentials slots request)
                   (ev-bps-carry-p bps slots)
                   (equal (len bps) (len credentials))
                   (not (equal input :invalid)))
              (equal (a7-view input)
                     (ev-view-of-entry pe (a7-issuers-of credentials) (ev-pcs-of dvs bps)
                                       request))))
   :hints (("Goal"
            :use ((:instance ev-nth-prepared-slots (i k) (j 0) (rngs prep-rngs))
                  (:instance ev-nth-slots-idx-ok (i k) (j 0))
                  (:instance ev-nth-bps-carry (i k))
                  (:instance ev-nth-pcs-of (i k))
                  (:instance ev-nth-issuers-of)
                  (:instance ev-slot-not-fail-when-input (slot (nth k slots))
                             (credential (nth k credentials)) (attribute (a7-pe-attribute pe)))
                  (:instance ev-3-honest-view-is-verifier-view
                             (credential (nth k credentials))
                             (committed (a7-committed-attributes
                                         request k
                                         (a7-ip-schema (a7-cred-issuer-params
                                                        (nth k credentials)))))
                             (rng (nth k prep-rngs))
                             (attribute (a7-pe-attribute pe))
                             (issuers (a7-issuers-of credentials))
                             (pcs (ev-pcs-of dvs bps))))
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(ev-pc-accessors-of-list (:e len) natp nfix
                                         car-cons cdr-cons unicity-of-0 fix nth (:e zp)))))))

;; ... DateRangeVerify on the prover's view returns params (RP-3 (c)) ...
(local
 (defthm ev-entry-rp3
   (let ((input (a7-committed-input slot credential k attribute)))
     (implies (and (equal slot (a7-prepare-credential credential committed rng0))
                   (not (equal input :invalid))
                   (not (mm-failp (dr-date-range-prove mw ec input params rng))))
              (equal (dr-date-range-verify ec (a7-view input) params
                                           (dr-date-range-prove mw ec input params rng))
                     params)))
   :hints (("Goal"
            :use ((:instance ev-slot-not-fail-when-input)
                  (:instance ev-input-message-opens (rng rng0))
                  (:instance ev-date-prove-facts
                             (input (a7-committed-input slot credential k attribute)))
                  (:instance rp-3-date-completeness
                             (input (a7-committed-input slot credential k attribute))))
            :in-theory (union-theories (theory 'minimal-theory) '(mm-failp))))))

;; ... and the verifier's check of the request passes, with params not a failure.
(local
 (defthm ev-entry-check
   (let ((input (a7-committed-input slot credential k attribute)))
     (implies (and (equal slot (a7-prepare-credential credential committed rng0))
                   (not (equal input :invalid))
                   (not (mm-failp (dr-date-range-prove mw ec input params rng))))
              (and (equal (dr-date-range-check-request
                           (a7-found-attr (a7-find-attribute
                                           (a7-ip-schema (a7-cred-issuer-params credential))
                                           attribute))
                           params)
                          :valid)
                   (not (mm-failp params)))))
   :hints (("Goal"
            :use ((:instance ev-slot-not-fail-when-input)
                  (:instance ev-date-prove-facts
                             (input (a7-committed-input slot credential k attribute)))
                  (:instance ev-committed-input-attribute)
                  (:instance ev-3-honest-view (rng rng0))
                  (:instance ev-consp-params-when-setup
                             (attr (a7-ci-attribute (a7-committed-input slot credential k
                                                                        attribute)))))
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(mm-failp dr-date-range-check-request))))))

;; One plugin entry: the verifier's check of the request passes, and DateRangeVerify on the
;; verifier's view returns params.
(local
 (defthm ev-entry-verifies
   (let* ((pe (car pes))
          (k (a7-pe-credential pe))
          (slot (nth k slots))
          (cred (nth k credentials))
          (input (a7-committed-input slot cred k (a7-pe-attribute pe)))
          (ec (a7-env-context nonce env p))
          (proof (a7-plugin-prove mw (car provers) ec input (a7-pe-params pe) (car rngs)))
          (issuers (a7-issuers-of credentials)))
     (implies (and (consp pes)
                   (equal (car provers) (a7-pe-plugin-id pe))
                   (equal (car provers) *dr-plugin-id*)
                   (natp k)
                   (< k (len credentials))
                   (ev-prepared-slots-p 0 slots credentials request prep-rngs)
                   (ev-slots-idx-ok 0 credentials slots request)
                   (ev-bps-carry-p bps slots)
                   (equal (len bps) (len credentials))
                   (not (equal input :invalid))
                   (not (mm-failp proof)))
              (and (equal (a7-plugin-verify (a7-pe-plugin-id pe) ec
                                            (ev-view-of-entry pe issuers (ev-pcs-of dvs bps)
                                                              request)
                                            (a7-pe-params pe) proof)
                          (a7-pe-params pe))
                   (not (mm-failp (a7-pe-params pe)))
                   (equal (a7-plugin-check-request
                           (a7-pe-plugin-id pe)
                           (a7-found-attr (a7-find-attribute (a7-ip-schema (nth k issuers))
                                                             (a7-pe-attribute pe)))
                           (a7-pe-params pe))
                          :valid))))
   :hints (("Goal"
            :use ((:instance ev-entry-view (k (a7-pe-credential (car pes))) (pe (car pes)))
                  (:instance ev-nth-prepared-slots (i (a7-pe-credential (car pes))) (j 0)
                             (rngs prep-rngs))
                  (:instance ev-nth-issuers-of (k (a7-pe-credential (car pes))))
                  (:instance ev-entry-rp3
                             (slot (nth (a7-pe-credential (car pes)) slots))
                             (credential (nth (a7-pe-credential (car pes)) credentials))
                             (committed (a7-committed-attributes
                                         request (a7-pe-credential (car pes))
                                         (a7-ip-schema (a7-cred-issuer-params
                                                        (nth (a7-pe-credential (car pes))
                                                             credentials)))))
                             (rng0 (nth (a7-pe-credential (car pes)) prep-rngs))
                             (k (a7-pe-credential (car pes)))
                             (attribute (a7-pe-attribute (car pes)))
                             (ec (a7-env-context nonce env p))
                             (params (a7-pe-params (car pes)))
                             (rng (car rngs)))
                  (:instance ev-entry-check
                             (slot (nth (a7-pe-credential (car pes)) slots))
                             (credential (nth (a7-pe-credential (car pes)) credentials))
                             (committed (a7-committed-attributes
                                         request (a7-pe-credential (car pes))
                                         (a7-ip-schema (a7-cred-issuer-params
                                                        (nth (a7-pe-credential (car pes))
                                                             credentials)))))
                             (rng0 (nth (a7-pe-credential (car pes)) prep-rngs))
                             (k (a7-pe-credential (car pes)))
                             (attribute (a7-pe-attribute (car pes)))
                             (ec (a7-env-context nonce env p))
                             (params (a7-pe-params (car pes)))
                             (rng (car rngs))))
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(a7-plugin-verify a7-plugin-prove a7-plugin-check-request
                                         natp nfix (:e equal) unicity-of-0 fix))))))

;; ---------------------------------------------------------------------------------------------
;; The loops over the plugin entries

(local
 (defun ev-pp-ind (p pes provers rngs)
   (if (endp pes)
       (list p provers rngs)
     (ev-pp-ind (+ 1 p) (cdr pes) (cdr provers) (cdr rngs)))))

(local
 (defthm ev-present-plugins-step
   (let ((pps (a7-present-plugins mw p pes provers credentials slots nonce env rngs)))
     (implies (and (not (mm-failp pps)) (consp pes))
              (let* ((pe (car pes))
                     (k (a7-pe-credential pe))
                     (input (a7-committed-input (nth k slots) (nth k credentials) k
                                                (a7-pe-attribute pe)))
                     (proof (a7-plugin-prove mw (car provers) (a7-env-context nonce env p)
                                             input (a7-pe-params pe) (car rngs))))
                (and (not (equal input :invalid))
                     (not (mm-failp proof))
                     (<= (len proof) *a7-max-plugin-proof*)
                     (equal pps (cons proof (a7-present-plugins mw (+ 1 p) (cdr pes)
                                                                (cdr provers) credentials slots
                                                                nonce env (cdr rngs))))
                     (not (mm-failp (a7-present-plugins mw (+ 1 p) (cdr pes) (cdr provers)
                                                        credentials slots nonce env
                                                        (cdr rngs))))))))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (mm-failp) (a7-committed-input a7-plugin-prove))))))

(local
 (defthm ev-check-entries-of-present
   (implies (and (not (mm-failp (a7-present-plugins mw p pes provers credentials slots nonce
                                                    env rngs)))
                 (a7-provers-match provers pes)
                 (equal (len provers) (len pes))
                 (ev-date-provers-p provers)
                 (member-equal *dr-plugin-id* registry)
                 (ev-positions-natp pes)
                 (ev-positions-below pes (len credentials))
                 (ev-prepared-slots-p 0 slots credentials request prep-rngs)
                 (ev-slots-idx-ok 0 credentials slots request)
                 (ev-bps-carry-p bps slots)
                 (equal (len bps) (len credentials)))
            (equal (a7-check-entries registry (a7-issuers-of credentials) pes) :valid))
   :hints (("Goal" :induct (ev-pp-ind p pes provers rngs)
            :in-theory (disable a7-present-plugins a7-committed-input a7-plugin-prove
                                a7-plugin-check-request a7-find-attribute ev-prepared-slots-p
                                ev-slots-idx-ok ev-bps-carry-p))
           ("Subgoal *1/2" :use (ev-present-plugins-step
                                 (:instance ev-entry-verifies (dvs nil)))
            :expand ((a7-check-entries registry (a7-issuers-of credentials) pes)
                     (ev-positions-natp pes) (ev-positions-below pes (len credentials))
                     (a7-provers-match provers pes) (ev-date-provers-p provers))
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(natp len (:t len) (:e equal) (:e member-equal)))))))

(local
 (defthm ev-verifier-views-step
   (let ((views (a7-verifier-views pes issuers pcs request)))
     (implies (and (not (equal views :invalid)) (consp pes))
              (and (equal (car views) (ev-view-of-entry (car pes) issuers pcs request))
                   (equal (cdr views) (a7-verifier-views (cdr pes) issuers pcs request))
                   (not (equal (a7-verifier-views (cdr pes) issuers pcs request) :invalid)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable a7-find-attribute a7-message-indexes
                                       ev-message-indexes-offset-form a7-view-commitments)))))

(local
 (defthm ev-verify-plugins-of-present
   (implies (and (not (mm-failp (a7-present-plugins mw p pes provers credentials slots nonce
                                                    env rngs)))
                 (not (equal (a7-verifier-views pes (a7-issuers-of credentials)
                                                (ev-pcs-of dvs bps) request)
                             :invalid))
                 (a7-provers-match provers pes)
                 (equal (len provers) (len pes))
                 (ev-date-provers-p provers)
                 (ev-positions-natp pes)
                 (ev-positions-below pes (len credentials))
                 (ev-prepared-slots-p 0 slots credentials request prep-rngs)
                 (ev-slots-idx-ok 0 credentials slots request)
                 (ev-bps-carry-p bps slots)
                 (equal (len bps) (len credentials)))
            (equal (a7-verify-plugin-proofs
                    p pes (a7-verifier-views pes (a7-issuers-of credentials) (ev-pcs-of dvs bps)
                                             request)
                    (a7-present-plugins mw p pes provers credentials slots nonce env rngs)
                    nonce env)
                   (ev-params-of pes)))
   :hints (("Goal" :induct (ev-pp-ind p pes provers rngs)
            :in-theory (disable a7-present-plugins a7-committed-input a7-plugin-prove
                                a7-plugin-verify a7-verifier-views ev-view-of-entry
                                ev-prepared-slots-p ev-slots-idx-ok ev-bps-carry-p))
           ("Subgoal *1/2" :use (ev-present-plugins-step
                                 ev-entry-verifies
                                 (:instance ev-verifier-views-step
                                            (issuers (a7-issuers-of credentials))
                                            (pcs (ev-pcs-of dvs bps))))
            :expand ((a7-verify-plugin-proofs
                      p pes (a7-verifier-views pes (a7-issuers-of credentials)
                                               (ev-pcs-of dvs bps) request)
                      (a7-present-plugins mw p pes provers credentials slots nonce env rngs)
                      nonce env)
                     (ev-params-of pes)
                     (a7-present-plugins mw p pes provers credentials slots nonce env rngs)
                     (ev-positions-natp pes) (ev-positions-below pes (len credentials))
                     (a7-provers-match provers pes) (ev-date-provers-p provers))
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(natp len (:t len) (:e equal) car-cons cdr-cons
                                         a7-verify-plugin-proofs ev-params-of mm-failp
                                         a7-env-context)))
           ("Subgoal *1/1"
            :expand ((a7-verify-plugin-proofs
                      p pes (a7-verifier-views pes (a7-issuers-of credentials)
                                               (ev-pcs-of dvs bps) request)
                      (a7-present-plugins mw p pes provers credentials slots nonce env rngs)
                      nonce env)
                     (ev-params-of pes))
            :in-theory (union-theories (theory 'minimal-theory) '(endp))))))

(local
 (defthm ev-pparts-of-present
   (implies (and (not (mm-failp (a7-present-plugins mw p pes provers credentials slots nonce
                                                    env rngs)))
                 (a7-provers-match provers pes)
                 (equal (len provers) (len pes))
                 (ev-date-provers-p provers))
            (ev-pparts-ok pes (a7-plugin-ids pes)
                          (a7-present-plugins mw p pes provers credentials slots nonce env
                                              rngs)))
   :hints (("Goal" :induct (ev-pp-ind p pes provers rngs)
            :in-theory (disable a7-present-plugins a7-committed-input dr-date-range-prove))
           ("Subgoal *1/2" :use ev-present-plugins-step
            :in-theory (e/d (a7-plugin-prove) (a7-present-plugins a7-committed-input
                                                                  dr-date-range-prove)))
           ("Subgoal *1/1" :expand ((a7-present-plugins mw p pes provers credentials slots nonce env rngs))))))

;; =============================================================================================
;; EV-C
;; =============================================================================================

(defmacro ev-c-hs () '(a7-holder-statements request credentials slots))
(defmacro ev-c-hl () '(a7-holder-loop 0 credentials slots request))
(defmacro ev-c-bps ()
  '(a7-present-bbs 0 credentials slots (a7-issuers-of credentials) request
                   (a7-presentation-header request) bbs-rngs))
(defmacro ev-c-pps ()
  '(a7-present-plugins mw 0 (a7-req-plugins request) provers credentials slots
                       (a7-req-nonce request) (nth 0 (ev-c-hs)) plugin-rngs))

(local
 (defthm ev-validate-request-values
   (or (equal (a7-validate-request request issuers) :valid)
       (equal (a7-validate-request request issuers) :invalid))
   :rule-classes nil))

(local
 (defthm ev-present-unfold
   (let ((pres (a7-present mw request credentials slots provers bbs-rngs plugin-rngs)))
     (implies (not (mm-failp pres))
              (and (equal (a7-validate-request request (a7-issuers-of credentials)) :valid)
                   (equal (len provers) (len (a7-req-plugins request)))
                   (a7-provers-match provers (a7-req-plugins request))
                   (not (mm-failp (ev-c-hs)))
                   (not (mm-failp (a7-presentation-header request)))
                   (not (mm-failp (ev-c-bps)))
                   (not (mm-failp (ev-c-pps)))
                   (equal pres (a7-encode-presentation (nth 1 (ev-c-hs)) (ev-c-bps)
                                                       (a7-plugin-ids (a7-req-plugins request))
                                                       (ev-c-pps))))))
   :rule-classes nil
   :hints (("Goal" :use ((:instance ev-validate-request-values (issuers (a7-issuers-of credentials))))
            :in-theory (e/d (mm-failp)
                                   (a7-validate-request a7-holder-statements
                                    a7-presentation-header a7-present-bbs a7-present-plugins
                                    a7-encode-presentation a7-provers-match))))))

(local
 (defthm ev-holder-statements-unfold
   (implies (not (mm-failp (ev-c-hs)))
            (and (not (mm-failp (ev-c-hl)))
                 (equal (len slots) (len credentials))
                 (not (mm-failp (a7-request-context request)))
                 (equal (nth 0 (ev-c-hs))
                        (a7-envelope-statement (a7-request-context request) (nth 0 (ev-c-hl))))
                 (not (mm-failp (nth 0 (ev-c-hs))))
                 (equal (nth 1 (ev-c-hs)) (nth 1 (ev-c-hl)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (mm-failp) (a7-holder-loop a7-request-context
                                               a7-envelope-statement ev-env-is-tr
                                               ev-request-context-is-tr))))))

(local
 (defthm ev-verifier-statements-of-parts
   (implies (and (equal (a7-verifier-cstmts 0 issuers (nth 0 parsed) request) cs)
                 (not (mm-failp cs))
                 (not (mm-failp (a7-request-context request)))
                 (not (mm-failp (a7-envelope-statement (a7-request-context request) cs))))
            (equal (a7-verifier-statements issuers request parsed)
                   (list (a7-envelope-statement (a7-request-context request) cs)
                         (a7-verifier-views (a7-req-plugins request) issuers (nth 0 parsed)
                                            request))))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (mm-failp) (a7-verifier-cstmts a7-request-context
                                               a7-envelope-statement a7-verifier-views
                                               ev-env-is-tr ev-request-context-is-tr))))))

(local
 (defthm ev-views-not-invalid-top
   (implies (and (equal (a7-validate-request request issuers) :valid)
                 (a7-valid-schemas issuers))
            (not (equal (a7-verifier-views (a7-req-plugins request) issuers pcs request)
                        :invalid)))
   :rule-classes nil
   :hints (("Goal" :use (:instance ev-3-plugin-view (p 0))
            :cases ((consp (a7-req-plugins request)))
            :expand ((len (a7-req-plugins request)))
            :in-theory (disable a7-validate-request a7-valid-schemas a7-find-attribute
                                a7-message-indexes ev-message-indexes-offset-form
                                a7-view-commitments a7-disclosure-states)))))

(local
 (defthm ev-verifier-check-request-of-entries
   (implies (and (equal (a7-validate-request request issuers) :valid)
                 (equal (a7-check-entries registry issuers (a7-req-plugins request)) :valid))
            (equal (a7-verifier-check-request registry issuers request) :valid))
   :rule-classes nil
   :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
                                              '(a7-verifier-check-request (:e eq) eq))))))

;; The stages of EV-C's proof.
(defmacro ev-c-dvs () '(nth 1 (ev-c-hl)))
(defmacro ev-c-pcs () '(ev-pcs-of (ev-c-dvs) (ev-c-bps)))

(local
 (defthm ev-c-loops
   (implies (and (not (mm-failp (ev-c-hl)))
                 (not (mm-failp (ev-c-bps)))
                 (equal (a7-validate-request request (a7-issuers-of credentials)) :valid))
            (and (ev-bbs-ok 0 credentials slots request (a7-presentation-header request) bbs-rngs
                            (ev-c-bps))
                 (ev-dvs-ok 0 credentials request (ev-c-dvs))
                 (ev-vals-ok 0 credentials request (ev-c-dvs))
                 (ev-slots-idx-ok 0 credentials slots request)
                 (ev-bps-carry-p (ev-c-bps) slots)
                 (equal (len (ev-c-bps)) (len credentials))
                 (true-listp (ev-c-bps))
                 (ev-positions-below (a7-req-plugins request) (len credentials))
                 (equal (len (a7-req-credentials request)) (len credentials))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance ev-present-bbs-facts (k 0) (issuers (a7-issuers-of credentials))
                             (ph (a7-presentation-header request)) (rngs bbs-rngs))
                  (:instance ev-bbs-ok-of-present-bbs (k 0) (ph (a7-presentation-header request))
                             (rngs bbs-rngs))
                  (:instance ev-dvs-ok-of-holder-loop (k 0))
                  (:instance ev-vals-ok-of-holder-loop (k 0))
                  (:instance ev-slots-idx-ok-of-holder-loop (k 0))
                  (:instance ev-validate-facts (issuers (a7-issuers-of credentials)))
                  (:instance ev-positions-below-of-plugins-ok (pes (a7-req-plugins request))
                             (prev nil) (issuers (a7-issuers-of credentials))))
            :in-theory (union-theories (theory 'minimal-theory) '(ev-issuers-of-facts))))))

(local
 (defthm ev-c-parse
   (let ((pres (a7-present mw request credentials slots provers bbs-rngs plugin-rngs)))
     (implies (and (equal pres (a7-encode-presentation (ev-c-dvs) (ev-c-bps)
                                                       (a7-plugin-ids (a7-req-plugins request))
                                                       (ev-c-pps)))
                   (not (mm-failp pres))
                   (not (mm-failp (ev-c-pps)))
                   (a7-provers-match provers (a7-req-plugins request))
                   (equal (len provers) (len (a7-req-plugins request)))
                   (ev-date-provers-p provers)
                   (ev-bbs-ok 0 credentials slots request (a7-presentation-header request)
                              bbs-rngs (ev-c-bps))
                   (ev-dvs-ok 0 credentials request (ev-c-dvs))
                   (ev-vals-ok 0 credentials request (ev-c-dvs))
                   (equal (len (ev-c-bps)) (len credentials))
                   (true-listp (ev-c-bps))
                   (equal (len (a7-req-credentials request)) (len credentials))
                   (equal (a7-validate-request request (a7-issuers-of credentials)) :valid)
                   (a7-valid-schemas (a7-issuers-of credentials)))
              (equal (a7-parse-presentation pres (a7-issuers-of credentials) request)
                     (list (ev-c-pcs) (ev-c-pps)))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance ev-cparts-of-oks (k 0) (cf credentials)
                             (ph (a7-presentation-header request)) (rngs bbs-rngs)
                             (bps (ev-c-bps)) (dvs (ev-c-dvs)))
                  (:instance ev-pparts-of-present (p 0) (pes (a7-req-plugins request))
                             (nonce (a7-req-nonce request)) (env (nth 0 (ev-c-hs))) (rngs plugin-rngs))
                  (:instance ev-parse-encode-presentation
                             (issuers (a7-issuers-of credentials))
                             (dvs (ev-c-dvs)) (bps (ev-c-bps))
                             (ids (a7-plugin-ids (a7-req-plugins request))) (pps (ev-c-pps))))
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(ev-issuers-of-facts nthcdr (:e zp) natp fix
                                         unicity-of-0 (:e len) (:e <) (:t len)))))))

(local
 (defthm ev-c-check
   (implies (and (not (mm-failp (ev-c-pps)))
                 (a7-provers-match provers (a7-req-plugins request))
                 (equal (len provers) (len (a7-req-plugins request)))
                 (ev-date-provers-p provers)
                 (member-equal *dr-plugin-id* registry)
                 (ev-positions-natp (a7-req-plugins request))
                 (ev-positions-below (a7-req-plugins request) (len credentials))
                 (ev-prepared-slots-p 0 slots credentials request prep-rngs)
                 (ev-slots-idx-ok 0 credentials slots request)
                 (ev-bps-carry-p (ev-c-bps) slots)
                 (equal (len (ev-c-bps)) (len credentials))
                 (equal (a7-validate-request request (a7-issuers-of credentials)) :valid))
            (equal (a7-verifier-check-request registry (a7-issuers-of credentials) request)
                   :valid))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance ev-check-entries-of-present (p 0) (pes (a7-req-plugins request))
                             (nonce (a7-req-nonce request)) (env (nth 0 (ev-c-hs))) (rngs plugin-rngs) (bps (ev-c-bps)))
                  (:instance ev-verifier-check-request-of-entries
                             (issuers (a7-issuers-of credentials))))
            :in-theory (theory 'minimal-theory)))))

(local
 (defthm ev-c-statements
   (implies (and (not (mm-failp (ev-c-hl)))
                 (ev-bps-carry-p (ev-c-bps) slots)
                 (equal (len (ev-c-bps)) (len credentials))
                 (not (mm-failp (a7-request-context request)))
                 (not (mm-failp (a7-envelope-statement (a7-request-context request)
                                                       (nth 0 (ev-c-hl)))))
                 (equal (a7-validate-request request (a7-issuers-of credentials)) :valid)
                 (a7-valid-schemas (a7-issuers-of credentials)))
            (equal (a7-verifier-statements (a7-issuers-of credentials) request
                                           (list (ev-c-pcs) (ev-c-pps)))
                   (list (a7-envelope-statement (a7-request-context request) (nth 0 (ev-c-hl)))
                         (a7-verifier-views (a7-req-plugins request) (a7-issuers-of credentials)
                                            (ev-c-pcs) request))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance ev-verifier-cstmts-of-holder (k 0) (bps (ev-c-bps)))
                  (:instance ev-views-not-invalid-top (issuers (a7-issuers-of credentials))
                             (pcs (ev-c-pcs)))
                  (:instance ev-holder-loop-shape (k 0))
                  (:instance ev-verifier-statements-of-parts
                             (issuers (a7-issuers-of credentials))
                             (parsed (list (ev-c-pcs) (ev-c-pps)))
                             (cs (nth 0 (ev-c-hl)))))
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(car-cons cdr-cons nth (:e zp) mm-failp))))))

;; verify_presentation from the values of its steps.
(local
 (defthm ev-verify-presentation-of-values
   (implies (and (equal (a7-verifier-check-request registry issuers request) :valid)
                 (equal (a7-parse-presentation pres issuers request) parsed)
                 (not (equal parsed :invalid))
                 (not (mm-failp (a7-presentation-header request)))
                 (equal (a7-verify-bbs-proofs 0 issuers (nth 0 parsed) request
                                              (a7-presentation-header request))
                        dis)
                 (not (mm-failp dis))
                 (equal (a7-verifier-statements issuers request parsed) (list env views))
                 (equal (a7-verify-plugin-proofs 0 (a7-req-plugins request) views (nth 1 parsed)
                                                 (a7-req-nonce request) env)
                        outs)
                 (not (mm-failp outs)))
            (equal (a7-verify-presentation registry issuers request pres)
                   (list dis outs)))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (a7-verify-presentation)
                                   (a7-verifier-check-request a7-parse-presentation
                                    a7-presentation-header a7-verify-bbs-proofs
                                    a7-verifier-statements a7-verify-plugin-proofs))))))

(local
 (defthm ev-disclosed-pairs-not-fail
   (not (mm-failp (ev-disclosed-pairs k credentials request)))
   :hints (("Goal" :in-theory (e/d (mm-failp) (a7-pairs mm-select a7-message-indexes
                                              ev-message-indexes-offset-form))))))

(local
 (defthm ev-params-of-not-fail
   (not (mm-failp (ev-params-of pes)))
   :hints (("Goal" :in-theory (enable mm-failp)))))

;; holder_statements' envelope statement.
(local
 (defthm ev-hs-env-rw
   (implies (not (mm-failp (ev-c-hs)))
            (equal (nth 0 (ev-c-hs))
                   (a7-envelope-statement (a7-request-context request) (nth 0 (ev-c-hl)))))
   :hints (("Goal" :use ev-holder-statements-unfold
            :in-theory (theory 'minimal-theory)))))

(local (in-theory (disable ev-hs-env-rw)))

;; The values of verify_presentation's steps on present's presentation.
(local
 (defthm ev-c-values
   (let* ((issuers (a7-issuers-of credentials))
          (pres (a7-present mw request credentials slots provers bbs-rngs plugin-rngs))
          (env (nth 0 (ev-c-hs)))
          (views (a7-verifier-views (a7-req-plugins request) issuers (ev-c-pcs) request)))
     (implies (and (a7-valid-schemas issuers)
                   (ev-prepared-slots-p 0 slots credentials request prep-rngs)
                   (ev-date-provers-p provers)
                   (member-equal *dr-plugin-id* registry)
                   (ev-positions-natp (a7-req-plugins request))
                   (not (mm-failp pres)))
              (and (equal (a7-verifier-check-request registry issuers request) :valid)
                   (equal (a7-parse-presentation pres issuers request)
                          (list (ev-c-pcs) (ev-c-pps)))
                   (not (mm-failp (a7-presentation-header request)))
                   (equal (a7-verify-bbs-proofs 0 issuers (ev-c-pcs) request
                                                (a7-presentation-header request))
                          (ev-disclosed-pairs 0 credentials request))
                   (equal (a7-verifier-statements issuers request (list (ev-c-pcs) (ev-c-pps)))
                          (list env views))
                   (equal (a7-verify-plugin-proofs 0 (a7-req-plugins request) views (ev-c-pps)
                                                   (a7-req-nonce request) env)
                          (ev-params-of (a7-req-plugins request))))))
   :rule-classes nil
   :hints (("Goal"
            :use (ev-present-unfold
                  ev-holder-statements-unfold
                  ev-c-loops
                  ev-c-parse
                  ev-c-check
                  ev-c-statements
                  (:instance ev-views-not-invalid-top (issuers (a7-issuers-of credentials))
                             (pcs (ev-c-pcs)))
                  (:instance ev-verify-bbs-of-present (k 0) (ph (a7-presentation-header request))
                             (rngs bbs-rngs))
                  (:instance ev-verify-plugins-of-present (p 0) (pes (a7-req-plugins request))
                             (nonce (a7-req-nonce request)) (env (nth 0 (ev-c-hs))) (rngs plugin-rngs) (bps (ev-c-bps))
                             (dvs (ev-c-dvs))))
            :in-theory (union-theories (theory 'minimal-theory) '(ev-hs-env-rw))))))

;; EV-C: completeness of the envelope with the date-range provers (with valid schemas).
(local
 (defthm ev-c-completeness-of-valid
   (let* ((issuers (a7-issuers-of credentials))
          (pres (a7-present mw request credentials slots provers bbs-rngs plugin-rngs)))
     (implies (and (a7-valid-schemas issuers)
                   (ev-prepared-slots-p 0 slots credentials request prep-rngs)
                   (ev-date-provers-p provers)
                   (member-equal *dr-plugin-id* registry)
                   (ev-positions-natp (a7-req-plugins request))
                   (not (mm-failp pres)))
              (equal (a7-verify-presentation registry issuers request pres)
                     (list (ev-disclosed-pairs 0 credentials request)
                           (ev-params-of (a7-req-plugins request))))))
   :hints (("Goal"
            :use (ev-c-values
                  (:instance ev-verify-presentation-of-values
                             (issuers (a7-issuers-of credentials))
                             (pres (a7-present mw request credentials slots provers bbs-rngs
                                               plugin-rngs))
                             (parsed (list (ev-c-pcs) (ev-c-pps)))
                             (dis (ev-disclosed-pairs 0 credentials request))
                             (env (nth 0 (ev-c-hs)))
                             (views (a7-verifier-views (a7-req-plugins request)
                                                       (a7-issuers-of credentials) (ev-c-pcs)
                                                       request))
                             (outs (ev-params-of (a7-req-plugins request)))))
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(car-cons cdr-cons nth (:e zp) ev-disclosed-pairs-not-fail
                                         ev-params-of-not-fail))))))

;; EV-C, without the hypothesis "every schema valid" (present runs validate_request, which
;; checks it, A.7.1.6).
(defthm ev-c-completeness
  (let* ((issuers (a7-issuers-of credentials))
         (pres (a7-present mw request credentials slots provers bbs-rngs plugin-rngs)))
    (implies (and (ev-prepared-slots-p 0 slots credentials request prep-rngs)
                  (ev-date-provers-p provers)
                  (member-equal *dr-plugin-id* registry)
                  (ev-positions-natp (a7-req-plugins request))
                  (not (mm-failp pres)))
             (equal (a7-verify-presentation registry issuers request pres)
                    (list (ev-disclosed-pairs 0 credentials request)
                          (ev-params-of (a7-req-plugins request))))))
  :hints (("Goal" :use (ev-c-completeness-of-valid
                        ev-present-unfold
                        (:instance ev-valid-schemas-of-validate-request
                                   (issuers (a7-issuers-of credentials))))
           :in-theory (theory 'minimal-theory))))

;; =============================================================================================
;; Exported for DR-TOP's non-vacuity witness (../date/top-witness-present.lisp)
;; =============================================================================================

;; What present's success gives about its presentation: validate_request accepted, the parse of
;; the presentation and verifier_statements on it (ev-c-values), and the facts of present's loops
;; (ev-c-loops): the BBS proofs are bbs_proof's and carry the slots' commitments, the disclosed
;; values are select(messages_k, d_idx_k), the slots passed holder_statements' checks.
(defthm ev-c-present-facts
  (let* ((issuers (a7-issuers-of credentials))
         (pres (a7-present mw request credentials slots provers bbs-rngs plugin-rngs)))
    (implies (and (ev-prepared-slots-p 0 slots credentials request prep-rngs)
                  (ev-date-provers-p provers)
                  (ev-positions-natp (a7-req-plugins request))
                  (not (mm-failp pres)))
             (and (equal (a7-validate-request request issuers) :valid)
                  (equal (a7-parse-presentation pres issuers request)
                         (list (ev-c-pcs) (ev-c-pps)))
                  (equal (a7-verifier-statements issuers request (list (ev-c-pcs) (ev-c-pps)))
                         (list (nth 0 (ev-c-hs))
                               (a7-verifier-views (a7-req-plugins request) issuers (ev-c-pcs)
                                                  request)))
                  (not (mm-failp (ev-c-hs)))
                  (ev-bbs-ok 0 credentials slots request (a7-presentation-header request)
                             bbs-rngs (ev-c-bps))
                  (ev-dvs-ok 0 credentials request (ev-c-dvs))
                  (ev-slots-idx-ok 0 credentials slots request)
                  (ev-bps-carry-p (ev-c-bps) slots)
                  (equal (len (ev-c-bps)) (len credentials))
                  (ev-positions-below (a7-req-plugins request) (len credentials))
                  (not (mm-failp (ev-c-pps)))
                  (a7-provers-match provers (a7-req-plugins request))
                  (equal (len provers) (len (a7-req-plugins request))))))
  :rule-classes nil
  :hints (("Goal"
           :use (ev-present-unfold
                 ev-holder-statements-unfold
                 ev-c-loops
                 (:instance ev-c-values (registry (list *dr-plugin-id*)))
                 (:instance ev-valid-schemas-of-validate-request
                            (issuers (a7-issuers-of credentials))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '((:e member-equal))))))
