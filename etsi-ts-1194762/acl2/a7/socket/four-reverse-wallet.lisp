; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Reverse dispatch on the A.7.1.10 serialization of the four-entry wallet.
; The input proofs are byte strings, not parsed records or a verifier answer.
(in-package "ETSI-CD")
(include-book "four-reverse")
(include-book "../envelope/present-parse")
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/len" :dir :system))

(defun four-wallet-wire (bp dp np ep)
  (a7-encode-presentation '(nil) (list bp) *four-ids* (list dp np ep)))

(defun four-wallet-parts (bp dp np ep)
  (list (list (list nil bp (nth 8 (octets-to-proof bp)))) (list dp np ep)))

(defun four-wallet-proof-bounds (bp dp np ep)
  (and (mm-octetsp bp) (<= (len bp) *a7-max-bbs-proof*)
       (mm-octetsp dp) (<= (len dp) *a7-max-plugin-proof*)
       (mm-octetsp np) (<= (len np) *a7-max-plugin-proof*)
       (mm-octetsp ep) (<= (len ep) *a7-max-plugin-proof*)))

(defun four-wallet-cd5 (bp)
  (let ((proof (octets-to-proof bp)))
    (and (not (equal proof :invalid))
         (equal (nth 7 proof) 6)
         (equal (len (nth 8 proof)) 6))))

;; The fixed request validates, its three entries pass the actual request
;; checks and no separate facts about their registry positions are needed.
(defthm four-wallet-registration
  (implies (and (equal (len nonce) 32)
                (not (equal (mm-hash-to-curve-g1 *four-nym-params* *pm-nym-api-id*)
                            (mm-g1-identity))))
           (four-registration-ok *four-ids* (list pk *four-schema*)
                                 (four-request pk nonce) *four-audience*))
  :rule-classes nil
  :hints (("Goal"
           :use (four-registration-valid four-registration-indexes)
           :in-theory (disable a7-schema-digest a7-validate-request four-layout))))

(local (in-theory (disable mm-octetsp a7-schema-digest octets-to-proof)))

(local
 (defthm four-wallet-credential-fields
   (implies (and (mm-octetsp bp) (<= (len bp) *a7-max-bbs-proof*)
                 (four-wallet-cd5 bp))
            (ev-cparts-ok 0 (list (list pk *four-schema*)) (four-request pk nonce)
                          '(nil) (list bp)))
   :rule-classes nil
   :hints (("Goal" :use four-registration-indexes
            :in-theory (disable a7-message-indexes four-request)))))

(local
 (defthm four-wallet-plugin-fields
   (implies (four-wallet-proof-bounds bp dp np ep)
            (ev-pparts-ok (a7-req-plugins (four-request pk nonce)) *four-ids*
                          (list dp np ep)))
   :rule-classes nil
   :hints (("Goal" :in-theory (enable (:e mm-octetsp))))))

;; Bounded octet inputs fit both the individual var32 fields and the
;; aggregate MAX_PRESENTATION check.
(defthm four-wallet-encode-ok
  (implies (four-wallet-proof-bounds bp dp np ep)
           (not (mm-failp (four-wallet-wire bp dp np ep))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable a7-encode-presentation a7-cat-list a7-fail-in
                                      a7-u8 a7-u16 a7-u32 a7-uint a7-var32 mm-failp))))

(defthm four-wallet-parse
  (implies (and (four-wallet-proof-bounds bp dp np ep) (four-wallet-cd5 bp))
           (equal (a7-parse-presentation (four-wallet-wire bp dp np ep)
                                         (list (list pk *four-schema*)) (four-request pk nonce))
                  (four-wallet-parts bp dp np ep)))
  :rule-classes nil
  :hints (("Goal"
           :use (four-wallet-credential-fields four-wallet-plugin-fields four-wallet-encode-ok
                 (:instance ev-parse-encode-presentation
                            (issuers (list (list pk *four-schema*)))
                            (request (four-request pk nonce))
                            (dvs '(nil)) (bps (list bp))
                            (ids *four-ids*) (pps (list dp np ep))))
           :in-theory (union-theories (theory 'ground-zero)
                          '(four-wallet-proof-bounds four-wallet-wire four-wallet-parts
                            four-request a7-req-credentials ev-pcs-of nth len)))))

;; The tagged transcript length argument follows the DATE witness in
;; ../date/top-witness-present.lisp. Here the schema and plugin lists are
;; fixed and there are six compressed G1 commitments.
(local
 (defun four-fields-length (fields)
   (if (endp fields)
       0
     (+ 5 (len (caar fields)) (len (cadar fields)) (four-fields-length (cdr fields))))))

(local
 (defthm four-tr-body-length
   (implies (a7-tr-fields-ok fields)
            (equal (len (a7-tr-loop fields)) (four-fields-length fields)))
   :hints (("Goal" :in-theory (enable a7-cat-list a7-fail-in a7-u8 a7-u32 a7-uint mm-failp)))))

(local
 (defthm four-tr-length
   (implies (a7-tr-args-ok dst fields)
            (equal (len (a7-tr dst fields)) (+ 1 (len dst) (four-fields-length fields))))
   :hints (("Goal" :use ev-tr-not-fail-when-ok
            :in-theory (e/d (a7-tr a7-cat-list a7-fail-in a7-u8 a7-uint mm-failp)
                            (ev-tr-not-fail-when-ok a7-tr-loop))))))

(local
 (defthm four-wallet-d-words
   (and (mm-octetsp (a7-d-octets cms))
        (equal (len (a7-d-octets cms)) (* 48 (len cms))))
   :hints (("Goal" :in-theory (enable mm-octetsp curve-g1-encode-octets curve-g1-encode-len)))))

(local
 (defthm four-wallet-digest-width
   (and (mm-octetsp (a7-schema-digest *four-schema*))
        (equal (len (a7-schema-digest *four-schema*)) 32))
   :hints (("Goal" :in-theory (enable (:e a7-schema-digest) (:e mm-octetsp))))))

(local
 (defthm four-wallet-header
   (and (mm-octetsp (a7-credential-header (list pk *four-schema*)))
        (equal (len (a7-credential-header (list pk *four-schema*))) 285)
        (not (mm-failp (a7-credential-header (list pk *four-schema*)))))
   :hints (("Goal" :in-theory (e/d ((:e mm-octetsp) a7-credential-header a7-ip-schema)
                                   (ev-header-is-tr))))))

(local (in-theory (disable a7-tr a7-credential-header ev-header-is-tr ev-request-context-is-tr
                           ev-env-is-tr ev-cstmt-is-tr)))

(local
 (defthm four-wallet-context
   (let ((ctx (a7-request-context (four-request pk nonce))))
     (implies (and (mm-octetsp pk) (equal (len pk) 96))
              (and (mm-octetsp ctx)
                   (not (mm-failp ctx))
                   (< (len ctx) 2048))))
   :hints (("Goal" :in-theory (enable a7-cat-list a7-fail-in a7-var8 a7-var16 a7-u8 a7-u16
                                      a7-uint (:e mm-octetsp))))))

(local
 (defthm four-wallet-cstmt
   (let ((cstmt (a7-credential-statement (list pk *four-schema*) nil nil '(0 1 2 3 4 5) cms)))
     (implies (and (mm-octetsp pk) (equal (len pk) 96) (equal (len cms) 6))
              (and (mm-octetsp cstmt)
                   (not (mm-failp cstmt))
                   (< (len cstmt) 2048))))
   :hints (("Goal" :in-theory (enable a7-u16 a7-uint (:e mm-octetsp))))))

(local (in-theory (disable a7-request-context a7-credential-statement)))

(local
 (defthm four-wallet-request-fields
   (and (equal (a7-req-nonce (four-request pk nonce)) nonce)
        (equal (a7-req-plugins (four-request pk nonce)) *four-entries*)
        (equal (a7-req-credentials (four-request pk nonce))
               (list (list pk (a7-schema-digest *four-schema*) nil))))))

(local (in-theory (disable four-request)))

(local
 (defthm four-wallet-ph
   (implies (and (mm-octetsp pk) (equal (len pk) 96)
                 (mm-octetsp nonce) (equal (len nonce) 32))
            (not (mm-failp (a7-presentation-header (four-request pk nonce)))))
   :hints (("Goal" :use four-wallet-context
            :in-theory (e/d ((:e mm-octetsp)) (four-wallet-context mm-failp))))))

(local
 (defthm four-wallet-envelope
   (let ((cstmt (a7-credential-statement (list pk *four-schema*) nil nil '(0 1 2 3 4 5) cms))
         (ctx (a7-request-context (four-request pk nonce))))
     (implies (and (mm-octetsp pk) (equal (len pk) 96) (equal (len cms) 6))
              (not (mm-failp (a7-envelope-statement ctx (list cstmt))))))
   :hints (("Goal" :use (four-wallet-context four-wallet-cstmt)
            :in-theory (e/d (a7-u8 (:e mm-octetsp)) (four-wallet-context four-wallet-cstmt mm-failp))))))

(defthm four-wallet-framing
  (implies (and (mm-octetsp pk) (equal (len pk) 96)
                (mm-octetsp nonce) (equal (len nonce) 32)
                (equal (len cms) 6))
           (four-framing-ok (list pk *four-schema*) (four-request pk nonce)
                            (list nil bp cms)))
  :rule-classes nil
  :hints (("Goal" :use (four-registration-indexes four-wallet-ph four-wallet-envelope
                        four-wallet-context four-wallet-cstmt four-wallet-header)
           :in-theory (disable a7-envelope-statement a7-message-indexes a7-presentation-header))))

;; Display all three commitment slices and their signed positions on
;; the same CD5 vector. There is no search by point value.
(defun four-wallet-views (cms)
  (let ((attrs (a7-schema-attributes *four-schema*)))
    (list (list 0 (nth 0 attrs) '(0) (list (nth 0 cms)))
          (list 0 (nth 1 attrs) '(1) (list (nth 1 cms)))
          (list 0 (nth 2 attrs) '(2 3 4 5)
                (list (nth 2 cms) (nth 3 cms) (nth 4 cms) (nth 5 cms))))))

(defthm four-wallet-view-readback
  (equal (a7-verifier-views *four-entries* (list (list pk *four-schema*))
                            (list (list nil bp cms)) (four-request pk nonce))
         (four-wallet-views cms))
  :rule-classes nil
  :hints (("Goal" :use four-registration-indexes
           :in-theory (disable a7-message-indexes))))

(defun four-wallet-outputs (pk nonce bp dp np ep)
  (let* ((cms (nth 8 (octets-to-proof bp)))
         (env (four-env (list pk *four-schema*) (four-request pk nonce) (list nil bp cms))))
    (four-local-outputs *four-entries* (four-wallet-views cms) (list dp np ep) nonce env
                        *four-audience*)))

;; The four witnesses to success are concrete calls on the supplied bytes.
(defun four-wallet-local-checks (pk nonce bp dp np ep)
  (and (four-cd7-ok (list pk *four-schema*) (four-request pk nonce)
                    (list nil bp (nth 8 (octets-to-proof bp))))
       (four-local-success (four-wallet-outputs pk nonce bp dp np ep))))

(local
 (defthm four-wallet-outputs-readback
   (equal (four-parsed-outputs (list pk *four-schema*) (four-request pk nonce)
                               (four-wallet-parts bp dp np ep) *four-audience*)
          (four-wallet-outputs pk nonce bp dp np ep))
   :hints (("Goal"
            :use ((:instance four-wallet-view-readback (cms (nth 8 (octets-to-proof bp)))))
            :in-theory (union-theories (theory 'ground-zero)
                          '(four-wallet-request-fields four-parsed-outputs four-wallet-parts
                            four-wallet-outputs nth))))))


;; CD7 already enforces a successful CD5 read and the exact six-item
;; dimension on the all-committed vector.
(local
 (defthm four-all-committed-decodes
   (implies (equal (cd7-proof-verify pk bp hdr ph nil cms types
                                     '(:commit :commit :commit :commit :commit :commit))
                   :valid)
            (and (four-wallet-cd5 bp)
                 (equal (len (nth 6 (octets-to-proof bp))) 6)))
   :rule-classes nil
   :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
                                '(cd7-proof-verify four-wallet-cd5 mm-failp
                                  (:e mm-disclosure-indexes)))))))

(defthm four-wallet-local-decodes
  (implies (four-wallet-local-checks pk nonce bp dp np ep)
           (and (four-wallet-cd5 bp)
                (equal (len (nth 6 (octets-to-proof bp))) 6)))
  :rule-classes nil
  :hints (("Goal"
           :use (four-registration-indexes
                 (:instance four-all-committed-decodes
                            (hdr (a7-credential-header (list pk *four-schema*)))
                            (ph (a7-presentation-header (four-request pk nonce)))
                            (cms (nth 8 (octets-to-proof bp)))
                            (types (a7-schema-message-types *four-schema*))))
           :in-theory (union-theories (theory 'ground-zero)
                        '(four-wallet-local-checks four-cd7-ok a7-disclosure-states
                          a7-ip-pk a7-ip-schema a7-pc-disclosed a7-pc-commitments
                          a7-pc-bbs-proof nth (:e a7-states-loop) (:e a7-schema-message-types))))))

(local
 (defthm four-pm-success-needs-scope
   (implies (not (mm-failp (pm-verify ec view params proof own-id)))
            (not (equal (mm-hash-to-curve-g1 params *pm-nym-api-id*) (mm-g1-identity))))
   :rule-classes nil
   :hints (("Goal" :in-theory (union-theories (theory 'ground-zero)
                         '(pm-verify pm-pseudonym-setup pm-pseudonym-scope mm-failp))))))

(defthm four-wallet-local-scope
  (implies (four-wallet-local-checks pk nonce bp dp np ep)
           (not (equal (mm-hash-to-curve-g1 *four-nym-params* *pm-nym-api-id*)
                       (mm-g1-identity))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance four-pm-success-needs-scope
                            (ec (a7-env-context nonce
                                  (four-env (list pk *four-schema*) (four-request pk nonce)
                                            (list nil bp (nth 8 (octets-to-proof bp))))
                                  1))
                            (view (nth 1 (four-wallet-views (nth 8 (octets-to-proof bp)))))
                            (params *four-nym-params*) (proof np) (own-id *four-audience*)))
           :in-theory (union-theories (theory 'ground-zero)
                         '(four-wallet-local-checks four-wallet-outputs four-local-success
                           four-local-outputs nth (:e a7-pe-params))))))

(defun four-wallet-inputs (pk nonce bp dp np ep)
  (and (mm-octetsp pk) (equal (len pk) 96)
       (mm-octetsp nonce) (equal (len nonce) 32)
       (four-wallet-proof-bounds bp dp np ep)
       (four-wallet-local-checks pk nonce bp dp np ep)))

(local
 (defthm four-wallet-at-dispatch
   (let ((ip (list pk *four-schema*))
         (request (four-request pk nonce))
         (parts (four-wallet-parts bp dp np ep)))
     (implies (four-wallet-inputs pk nonce bp dp np ep)
              (and (four-registration-ok *four-ids* ip request *four-audience*)
                   (equal (a7-parse-presentation (four-wallet-wire bp dp np ep) (list ip) request)
                          parts)
                   (four-parts-ok ip request parts *four-audience*)
                   (equal (four-expected ip request parts *four-audience*)
                          (list '(nil) (four-wallet-outputs pk nonce bp dp np ep))))))
   :rule-classes nil
   :hints (("Goal"
            :use (four-wallet-registration four-wallet-parse four-wallet-outputs-readback
                  four-wallet-local-decodes four-wallet-local-scope
                  (:instance four-wallet-framing (cms (nth 8 (octets-to-proof bp)))))
            :in-theory (union-theories (theory 'ground-zero)
                          '(four-wallet-inputs four-wallet-local-checks four-wallet-cd5
                            four-parts-ok four-wallet-parts four-expected four-disclosed
                            a7-pc-disclosed a7-pairs len nth))))))

;; The ACL2 side starts at the four proof byte strings. Identifying them
;; with an honest Lean output and transporting the four local verifier
;; results across the prover boundary are still external obligations.
(defthm four-wallet-reverse
  (let* ((ip (list pk *four-schema*))
         (issuers (list ip))
         (request (four-request pk nonce))
         (wire (four-wallet-wire bp dp np ep))
         (expected (list '(nil) (four-wallet-outputs pk nonce bp dp np ep)))
         (answer (four-verify-presentation *four-ids* issuers request wire *four-audience*))
         (ep-answer (ep-verify-presentation *four-ids* issuers request wire)))
    (implies (four-wallet-inputs pk nonce bp dp np ep)
             (and (not (mm-failp answer))
                  (equal answer expected)
                  (implies (four-pm-callbacks ip request wire *four-audience*)
                           (and (not (mm-failp ep-answer))
                                (equal ep-answer expected)
                                (implies (ep-concrete-full-verifier-reads-agree
                                          sha shake *four-ids* issuers request wire)
                                         (ep-public-presentation-accepts
                                          sha shake *four-ids* issuers request wire)))))))
  :rule-classes nil
  :hints (("Goal"
           :use (four-wallet-at-dispatch
                 (:instance four-entry-reverse
                            (ip (list pk *four-schema*)) (request (four-request pk nonce))
                            (registry *four-ids*) (own-id *four-audience*)
                            (presentation (four-wallet-wire bp dp np ep)))
                 (:instance four-entry-ep-reverse
                            (ip (list pk *four-schema*)) (request (four-request pk nonce))
                            (registry *four-ids*) (own-id *four-audience*)
                            (presentation (four-wallet-wire bp dp np ep)))
                 (:instance four-entry-public-reverse
                            (ip (list pk *four-schema*)) (request (four-request pk nonce))
                            (registry *four-ids*) (own-id *four-audience*)
                            (presentation (four-wallet-wire bp dp np ep))))
           :in-theory (theory 'minimal-theory))))
