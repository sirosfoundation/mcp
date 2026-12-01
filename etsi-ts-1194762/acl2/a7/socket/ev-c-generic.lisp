; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; W6 (WP5, row 4.2): EV-C for any plugins, Annex A clauses A.7.1.11 and A.7.1.12. EV-C
; (../envelope/completeness.lisp) fixes every prover to be date range's (ev-date-provers-p); W6
; allows any plugin, with the other plugins' completeness as a hypothesis.
;
; In words: "Whatever the randomness, a presentation from present passes verify_presentation,
; for any plugins that are complete."
;
; Statement: for credentials, issuers = the issuer parameters of those credentials in request
; order, slots from prepare_credential with the committed attributes of the request, a registry
; that holds every plugin_id of the request and whose verifier_check_request accepts the
; request, plugin_ids that are octet strings, credential positions that are naturals, and any
; randomness: if every plugin other than date range is complete (sock-other-complete-p: its
; prover's proof, when there is one, is an octet string that its verifier accepts on
; view(input)), then whenever present returns a presentation, verify_presentation(issuers,
; request, presentation) returns (disclosed, outputs), with disclosed[k] the pairs
; (request.credentials[k].disclose[d], value) of the disclosed values of credential k
;                                                                     sock-4-ev-c-generic.
; The form was changed in the book round (WP5-STATEMENTS.md, "Changed after review"): the
; deferred form was false in the model, since verify_presentation runs the unconstrained
; check_request of the other plugins (the verifier's policy, A.7.1.9), and an unconstrained
; prover's output or a plugin_id that is not an octet string does not survive the presentation
; encoding.
;
; Proof outline. As EV-C. present's success gives validate_request, holder_statements, the BBS
; loop and the plugin loop. parse_presentation inverts encode_presentation
; (ev-parse-encode-presentation): the plugin proofs are octet strings, DateRangeProve's
; (ev-octetsp-of-date-proof) or by sock-other-complete-p, and the plugin_ids are octet strings
; by hypothesis. verifier_statements on the parse returns the holder's env and the views. The
; BBS loop returns the disclosed pairs (CD-9 (b), ev-verify-bbs-of-present). In the plugin loop,
; the verifier's view of entry p is view(input) of the prover's committed input (EV-3' (d)),
; and env and the nonce are the prover's, so DateRangeVerify returns params (RP-3 (c)) and every
; other plugin's verifier returns an output (sock-other-complete-p). The check of the request is
; a hypothesis. The lemmas that are local to completeness.lisp are restated here unchanged, with
; their hints; the new lemmas are those of the plugin loop and the top level.

(in-package "ETSI-CD")

(include-book "../envelope/completeness")
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/sets" :dir :system))

;; =============================================================================================
;; The hypothesis: the other plugins are complete
;; =============================================================================================

;; sock-other-complete-p: (defun-sk) every other plugin's prover returns an octet string
;; (Table A.7.1.9-2) and its verifier accepts that proof on view(input) (the plugins'
;; completeness, as a hypothesis; rule c) makes it a function of the values of table A.7.1.9-1
;; and the plugin's randomness).
(defun-sk sock-other-complete-p ()
  (forall (pid ec input params rng)
          (let ((proof (a7-other-prove pid ec input params rng)))
            (implies (not (mm-failp proof))
                     (and (mm-octetsp proof)
                          (not (mm-failp (a7-other-verify pid ec (a7-view input) params
                                                          proof))))))))

;; =============================================================================================
;; Restated from completeness.lisp (local there)
;; =============================================================================================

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

;; EV-C itself (a rewrite rule for date-range provers) and the defun-sk are used by :use only.
(local (in-theory (disable ev-c-completeness sock-other-complete-p)))

(local
 (defthm ev-pc-accessors-of-list
   (and (equal (a7-pc-disclosed (list a b c)) a)
        (equal (a7-pc-bbs-proof (list a b c)) b)
        (equal (a7-pc-commitments (list a b c)) c))
   :hints (("Goal" :in-theory (enable a7-pc-disclosed a7-pc-bbs-proof a7-pc-commitments)))))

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
 (defthm ev-verifier-views-step
   (let ((views (a7-verifier-views pes issuers pcs request)))
     (implies (and (not (equal views :invalid)) (consp pes))
              (and (equal (car views) (ev-view-of-entry (car pes) issuers pcs request))
                   (equal (cdr views) (a7-verifier-views (cdr pes) issuers pcs request))
                   (not (equal (a7-verifier-views (cdr pes) issuers pcs request) :invalid)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable a7-find-attribute a7-message-indexes
                                       ev-message-indexes-offset-form a7-view-commitments)))))

;; ---------------------------------------------------------------------------------------------
;; Any plugin (new): the prover's proof is an octet string, and the verifier accepts it

;; Every plugin_id of the entries has at most MAX_PLUGIN_ID_LEN octets (validate_request).
(local
 (defun ev-ids-short (pes)
   (if (atom pes)
       t
     (and (<= (len (a7-pe-plugin-id (car pes))) *a7-max-plugin-id-len*)
          (ev-ids-short (cdr pes))))))

(local
 (defthm ev-ids-short-of-plugins-ok
   (implies (a7-plugins-ok pes prev issuers)
            (ev-ids-short pes))
   :hints (("Goal" :in-theory (disable a7-find-attribute)))))

;; A plugin prover's proof is an octet string: DateRangeProve's (ev-octetsp-of-date-proof), and
;; any other plugin's by sock-other-complete-p (Table A.7.1.9-2).
(local
 (defthm ev-plugin-prove-octets
   (implies (and (sock-other-complete-p)
                 (not (mm-failp (a7-plugin-prove mw pid ec input params rng))))
            (mm-octetsp (a7-plugin-prove mw pid ec input params rng)))
   :hints (("Goal" :use (sock-other-complete-p-necc ev-octetsp-of-date-proof)
            :in-theory (union-theories (theory 'minimal-theory) '(a7-plugin-prove))))))

;; One plugin entry of another plugin: its verifier accepts the prover's proof on the verifier's
;; view, which is view(input) (EV-3' (d)), by sock-other-complete-p.
(local
 (defthm ev-entry-verifies-other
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
                   (not (equal (car provers) *dr-plugin-id*))
                   (sock-other-complete-p)
                   (natp k)
                   (< k (len credentials))
                   (ev-prepared-slots-p 0 slots credentials request prep-rngs)
                   (ev-slots-idx-ok 0 credentials slots request)
                   (ev-bps-carry-p bps slots)
                   (equal (len bps) (len credentials))
                   (not (equal input :invalid))
                   (not (mm-failp proof)))
              (not (mm-failp (a7-plugin-verify (a7-pe-plugin-id pe) ec
                                               (ev-view-of-entry pe issuers (ev-pcs-of dvs bps)
                                                                 request)
                                               (a7-pe-params pe) proof)))))
   :hints (("Goal"
            :use ((:instance ev-entry-view (k (a7-pe-credential (car pes))) (pe (car pes)))
                  (:instance sock-other-complete-p-necc
                             (pid (car provers))
                             (ec (a7-env-context nonce env p))
                             (input (a7-committed-input
                                     (nth (a7-pe-credential (car pes)) slots)
                                     (nth (a7-pe-credential (car pes)) credentials)
                                     (a7-pe-credential (car pes))
                                     (a7-pe-attribute (car pes))))
                             (params (a7-pe-params (car pes)))
                             (rng (car rngs))))
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(a7-plugin-verify a7-plugin-prove))))))

;; The plugin loop of verify_presentation on present's plugin proofs: every entry's verifier
;; returns an output (date range: params, RP-3 (c); any other plugin: sock-other-complete-p).
(local
 (defthm ev-verify-plugins-of-present-gen
   (implies (and (not (mm-failp (a7-present-plugins mw p pes provers credentials slots nonce
                                                    env rngs)))
                 (not (equal (a7-verifier-views pes (a7-issuers-of credentials)
                                                (ev-pcs-of dvs bps) request)
                             :invalid))
                 (a7-provers-match provers pes)
                 (equal (len provers) (len pes))
                 (sock-other-complete-p)
                 (ev-positions-natp pes)
                 (ev-positions-below pes (len credentials))
                 (ev-prepared-slots-p 0 slots credentials request prep-rngs)
                 (ev-slots-idx-ok 0 credentials slots request)
                 (ev-bps-carry-p bps slots)
                 (equal (len bps) (len credentials)))
            (not (mm-failp (a7-verify-plugin-proofs
                            p pes (a7-verifier-views pes (a7-issuers-of credentials)
                                                     (ev-pcs-of dvs bps) request)
                            (a7-present-plugins mw p pes provers credentials slots nonce env
                                                rngs)
                            nonce env))))
   :hints (("Goal" :induct (ev-pp-ind p pes provers rngs)
            :in-theory (disable a7-present-plugins a7-committed-input a7-plugin-prove
                                a7-plugin-verify a7-verifier-views ev-view-of-entry
                                ev-prepared-slots-p ev-slots-idx-ok ev-bps-carry-p))
           ("Subgoal *1/2" :use (ev-present-plugins-step
                                 ev-entry-verifies
                                 ev-entry-verifies-other
                                 (:instance ev-verifier-views-step
                                            (issuers (a7-issuers-of credentials))
                                            (pcs (ev-pcs-of dvs bps))))
            :expand ((a7-verify-plugin-proofs
                      p pes (a7-verifier-views pes (a7-issuers-of credentials)
                                               (ev-pcs-of dvs bps) request)
                      (a7-present-plugins mw p pes provers credentials slots nonce env rngs)
                      nonce env)
                     (a7-present-plugins mw p pes provers credentials slots nonce env rngs)
                     (ev-positions-natp pes) (ev-positions-below pes (len credentials))
                     (a7-provers-match provers pes))
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(natp len (:t len) (:e equal) car-cons cdr-cons
                                         a7-verify-plugin-proofs mm-failp a7-env-context)))
           ("Subgoal *1/1"
            :expand ((a7-verify-plugin-proofs
                      p pes (a7-verifier-views pes (a7-issuers-of credentials)
                                               (ev-pcs-of dvs bps) request)
                      (a7-present-plugins mw p pes provers credentials slots nonce env rngs)
                      nonce env))
            :in-theory (union-theories (theory 'minimal-theory) '(endp (:e mm-failp)))))))

;; present's plugin proofs and the entries' plugin_ids meet the round trip conditions
;; (ev-pparts-ok): octet strings within their limits.
(local
 (defthm ev-pparts-of-present-gen
   (implies (and (not (mm-failp (a7-present-plugins mw p pes provers credentials slots nonce
                                                    env rngs)))
                 (a7-provers-match provers pes)
                 (equal (len provers) (len pes))
                 (sock-other-complete-p)
                 (a7-names-typed-p (a7-plugin-ids pes))
                 (ev-ids-short pes))
            (ev-pparts-ok pes (a7-plugin-ids pes)
                          (a7-present-plugins mw p pes provers credentials slots nonce env
                                              rngs)))
   :hints (("Goal" :induct (ev-pp-ind p pes provers rngs)
            :in-theory (disable a7-present-plugins a7-committed-input a7-plugin-prove))
           ("Subgoal *1/2"
            :use (ev-present-plugins-step
                  (:instance ev-plugin-prove-octets
                             (pid (car provers))
                             (ec (a7-env-context nonce env p))
                             (input (a7-committed-input
                                     (nth (a7-pe-credential (car pes)) slots)
                                     (nth (a7-pe-credential (car pes)) credentials)
                                     (a7-pe-credential (car pes))
                                     (a7-pe-attribute (car pes))))
                             (params (a7-pe-params (car pes)))
                             (rng (car rngs)))))
           ("Subgoal *1/1" :expand ((a7-present-plugins mw p pes provers credentials slots nonce
                                                        env rngs))))))

;; =============================================================================================
;; The presentation
;; =============================================================================================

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

;; holder_statements' envelope statement.
(local
 (defthm ev-hs-env-rw
   (implies (not (mm-failp (ev-c-hs)))
            (equal (nth 0 (ev-c-hs))
                   (a7-envelope-statement (a7-request-context request) (nth 0 (ev-c-hl)))))
   :hints (("Goal" :use ev-holder-statements-unfold
            :in-theory (theory 'minimal-theory)))))

(local (in-theory (disable ev-hs-env-rw)))

;; ---------------------------------------------------------------------------------------------
;; Any plugins (new): the steps of verify_presentation on present's presentation

;; parse_presentation inverts present's encode_presentation (as ev-c-parse, for any plugins).
(local
 (defthm ev-c-parse-gen
   (let ((pres (a7-present mw request credentials slots provers bbs-rngs plugin-rngs)))
     (implies (and (equal pres (a7-encode-presentation (ev-c-dvs) (ev-c-bps)
                                                       (a7-plugin-ids (a7-req-plugins request))
                                                       (ev-c-pps)))
                   (not (mm-failp pres))
                   (not (mm-failp (ev-c-pps)))
                   (a7-provers-match provers (a7-req-plugins request))
                   (equal (len provers) (len (a7-req-plugins request)))
                   (sock-other-complete-p)
                   (a7-names-typed-p (a7-plugin-ids (a7-req-plugins request)))
                   (ev-ids-short (a7-req-plugins request))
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
                  (:instance ev-pparts-of-present-gen (p 0) (pes (a7-req-plugins request))
                             (nonce (a7-req-nonce request)) (env (nth 0 (ev-c-hs)))
                             (rngs plugin-rngs))
                  (:instance ev-parse-encode-presentation
                             (issuers (a7-issuers-of credentials))
                             (dvs (ev-c-dvs)) (bps (ev-c-bps))
                             (ids (a7-plugin-ids (a7-req-plugins request))) (pps (ev-c-pps))))
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(ev-issuers-of-facts nthcdr (:e zp) natp fix
                                         unicity-of-0 (:e len) (:e <) (:t len)))))))

;; The values of verify_presentation's steps on present's presentation (as ev-c-values, for any
;; plugins; the check of the request is a hypothesis of the theorem).
(local
 (defthm ev-c-values-gen
   (let* ((issuers (a7-issuers-of credentials))
          (pres (a7-present mw request credentials slots provers bbs-rngs plugin-rngs))
          (env (nth 0 (ev-c-hs)))
          (views (a7-verifier-views (a7-req-plugins request) issuers (ev-c-pcs) request)))
     (implies (and (a7-valid-schemas issuers)
                   (ev-prepared-slots-p 0 slots credentials request prep-rngs)
                   (sock-other-complete-p)
                   (ev-positions-natp (a7-req-plugins request))
                   (a7-names-typed-p (a7-plugin-ids (a7-req-plugins request)))
                   (not (mm-failp pres)))
              (and (equal (a7-parse-presentation pres issuers request)
                          (list (ev-c-pcs) (ev-c-pps)))
                   (not (mm-failp (a7-presentation-header request)))
                   (equal (a7-verify-bbs-proofs 0 issuers (ev-c-pcs) request
                                                (a7-presentation-header request))
                          (ev-disclosed-pairs 0 credentials request))
                   (equal (a7-verifier-statements issuers request (list (ev-c-pcs) (ev-c-pps)))
                          (list env views))
                   (not (mm-failp (a7-verify-plugin-proofs 0 (a7-req-plugins request) views
                                                           (ev-c-pps) (a7-req-nonce request)
                                                           env))))))
   :rule-classes nil
   :hints (("Goal"
            :use (ev-present-unfold
                  ev-holder-statements-unfold
                  ev-c-loops
                  ev-c-parse-gen
                  ev-c-statements
                  (:instance ev-validate-facts (issuers (a7-issuers-of credentials)))
                  (:instance ev-ids-short-of-plugins-ok (pes (a7-req-plugins request)) (prev nil)
                             (issuers (a7-issuers-of credentials)))
                  (:instance ev-views-not-invalid-top (issuers (a7-issuers-of credentials))
                             (pcs (ev-c-pcs)))
                  (:instance ev-verify-bbs-of-present (k 0) (ph (a7-presentation-header request))
                             (rngs bbs-rngs))
                  (:instance ev-verify-plugins-of-present-gen (p 0) (pes (a7-req-plugins request))
                             (nonce (a7-req-nonce request)) (env (nth 0 (ev-c-hs)))
                             (rngs plugin-rngs) (bps (ev-c-bps)) (dvs (ev-c-dvs))))
            :in-theory (union-theories (theory 'minimal-theory) '(ev-hs-env-rw))))))

;; W6 with valid schemas: verify_presentation returns the disclosed pairs and the plugin loop's
;; outputs.
(local
 (defthm sock-ev-c-generic-of-valid
   (let* ((issuers (a7-issuers-of credentials))
          (pres (a7-present mw request credentials slots provers bbs-rngs plugin-rngs))
          (outs (a7-verify-plugin-proofs
                 0 (a7-req-plugins request)
                 (a7-verifier-views (a7-req-plugins request) issuers (ev-c-pcs) request)
                 (ev-c-pps) (a7-req-nonce request) (nth 0 (ev-c-hs)))))
     (implies (and (a7-valid-schemas issuers)
                   (ev-prepared-slots-p 0 slots credentials request prep-rngs)
                   (sock-other-complete-p)
                   (ev-positions-natp (a7-req-plugins request))
                   (equal (a7-verifier-check-request registry issuers request) :valid)
                   (a7-names-typed-p (a7-plugin-ids (a7-req-plugins request)))
                   (not (mm-failp pres)))
              (and (equal (a7-verify-presentation registry issuers request pres)
                          (list (ev-disclosed-pairs 0 credentials request) outs))
                   (not (mm-failp outs)))))
   :rule-classes nil
   :hints (("Goal"
            :use (ev-c-values-gen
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
                             (outs (a7-verify-plugin-proofs
                                    0 (a7-req-plugins request)
                                    (a7-verifier-views (a7-req-plugins request)
                                                       (a7-issuers-of credentials) (ev-c-pcs)
                                                       request)
                                    (ev-c-pps) (a7-req-nonce request) (nth 0 (ev-c-hs))))))
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(car-cons cdr-cons nth (:e zp)
                                         ev-disclosed-pairs-not-fail))))))

;; =============================================================================================
;; W6
;; =============================================================================================

(defthm sock-4-ev-c-generic
  (let* ((issuers (a7-issuers-of credentials))
         (pres (a7-present mw request credentials slots provers bbs-rngs plugin-rngs))
         (res (a7-verify-presentation registry issuers request pres)))
    (implies (and (ev-prepared-slots-p 0 slots credentials request prep-rngs)
                  (sock-other-complete-p)
                  (subsetp-equal (a7-plugin-ids (a7-req-plugins request)) registry)
                  (ev-positions-natp (a7-req-plugins request))
                  (equal (a7-verifier-check-request registry issuers request) :valid)
                  (a7-names-typed-p (a7-plugin-ids (a7-req-plugins request)))
                  (not (mm-failp pres)))
             (and (not (mm-failp res))
                  (equal (nth 0 res) (ev-disclosed-pairs 0 credentials request)))))
  :rule-classes nil
  :hints (("Goal" :use (sock-ev-c-generic-of-valid
                        ev-present-unfold
                        (:instance ev-valid-schemas-of-validate-request
                                   (issuers (a7-issuers-of credentials))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(car-cons nth (:e zp) mm-failp)))))
