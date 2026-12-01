; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; The socket theorem's premises (WP5), on the model of acl2/a7/: the envelope and the binding
; rules of Annex A clause A.7.1.9 (with T1 to T3 of the WP6 draft, as plugin.lisp states them)
; give what the socket theorem assumes of a presentation of one credential.
;
; Theorems (the premise of the socket theorem in brackets):
;  W1 sock-3-ph-binds-nonce: ph = presentation_header(request) (A.7.1.7) determines the nonce and
;     request_ctx [binds, NonceBound, core: nu = 1];
;  W2 sock-3-core-input-binds-nonce: two proofs that ProofVerify accepts with equal oracle inputs
;     (proof_challenge_dst, c_octs) have requests with the same nonce [binds, core];
;  W3 sock-1-plugin-input-binds-statement: a plugin's oracle input fixes its socket statement
;     (nonce, env, index, entry, view) and its first message, up to a SHA-256 collision on env
;     or on the binding encoding [hashIn_inj and binds, any plugin];
;  W4 sock-2-core-plugin-distinct, sock-2-plugin-entries-distinct: the oracle inputs of the BBS
;     proof and of a plugin differ, and so do those of two plugin entries, up to a SHA-256
;     collision of a binding encoding [HashMult with d = 1];
;  W5 sock-2-date-is-sock-plugin: the date-range plugin meets C1 and C2 (RP-7 (a), MM-4);
;  W7 sock-4-disclosed-ok: an accepted presentation's BBS proof k was accepted with the
;     disclosed values that verify_presentation returns for k, and its disclosed scalars are
;     messages_to_scalars of them [DisclosedOK];
;  W8 sock-4-dom-ok: the verifier's and the issuer's calculate_domain see the same L, so the
;     same domain (sock-issuer-domain) [DomOK];
;  W10 sock-5-round-inputs-joint-injective: equal round inputs have the same round number and
;     transcript so far [joint round-input injectivity, Consistent].
; Assumptions: none in the theorems; assumption c) of A.9.3 gives the collision alternatives
; their meaning.

(in-package "ETSI-CD")

(include-book "plugin")
(include-book "../envelope/binding")
(include-book "../envelope/issuer")
(include-book "../../np/context-binding")

;; The envelope's encodings as Tr calls (EV-2', injective.lisp) are not needed here and make
;; the request context and the statements expand.
(local (in-theory (disable ev-header-is-tr ev-request-context-is-tr ev-env-is-tr
                           ev-cstmt-is-tr)))

;; =============================================================================================
;; Statement helpers
;; =============================================================================================

;; The oracle input of the BBS proof: hash_to_scalar(c_octs, proof_challenge_dst) (A.5.7.5).
(defun sock-core-ro-input (c-octs)
  (list :h2s (cd7-proof-dst *mm-api-id*) c-octs))

;; The oracle input of a plugin's challenge: its hash, that hash's tag, its challenge input.
(defun sock-pl-ro-input (pid ec attribute view params proof)
  (list (sock-pl-hash-kind pid) (sock-pl-h2s-dst pid)
        (sock-pl-input pid ec attribute view params proof)))

;; The socket statement of plugin entry p, from verifier_statements' result ST (env, views):
;; the nonce, env, the index, the plugin entry, and the view's credential, attribute essence,
;; indexes and commitments.
(defun sock-pl-socket-stmt (request st p)
  (let ((v (nth p (nth 1 st))))
    (list (a7-req-nonce request) (nth 0 st) p (nth p (a7-req-plugins request))
          (a7-cv-credential v) (a7-attr-essence (a7-cv-attribute v))
          (a7-cv-indexes v) (a7-cv-commitments v))))

;; The limits of Tr for presentation_header's fields (A.7.1.2): the nonce and request_ctx are
;; octet strings below 2^32 octets (validate_request bounds the nonce by MAX_NONCE_LEN).
(defun sock-req-ph-ok (req)
  (and (mm-octetsp (a7-req-nonce req))
       (<= (len (a7-req-nonce req)) *a7-max-nonce-len*)
       (mm-octetsp (a7-request-context req))
       (< (len (a7-request-context req)) (expt 2 32))))

;; calculate_domain (A.6.2.3) for the issuer parameters ip: the domain of Sign and of ProofVerify.
(defun sock-issuer-domain (ip)
  (let* ((schema (a7-ip-schema ip))
         (l (len (a7-schema-message-types schema)))
         (gens (mm-create-generators (+ l 1) *mm-api-id*)))
    (mm-calculate-domain (a7-ip-pk ip) (nth 0 gens) (mm-slice gens 1 l)
                         (a7-credential-header ip) *mm-api-id*)))

;; =============================================================================================
;; W1, W2: the nonce of the BBS proof
;; =============================================================================================

(local
 (defthm sock-ph-args-ok
   (implies (sock-req-ph-ok req)
            (a7-tr-args-ok *a7-dst-ph*
                           (list (list (mm-ascii "nv") (a7-req-nonce req))
                                 (list (mm-ascii "ctx") (a7-request-context req)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (sock-req-ph-ok a7-tr-args-ok a7-tr-fields-ok)
                                   (a7-request-context a7-req-nonce mm-octetsp mm-ascii))))))

(local
 (defthm sock-ph-is-tr
   (equal (a7-presentation-header req)
          (a7-tr *a7-dst-ph*
                 (list (list (mm-ascii "nv") (a7-req-nonce req))
                       (list (mm-ascii "ctx") (a7-request-context req)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (a7-presentation-header)
                                   (a7-tr a7-request-context a7-req-nonce mm-ascii))))))

(defthm sock-3-ph-binds-nonce
  (implies (and (sock-req-ph-ok req1) (sock-req-ph-ok req2)
                (equal (a7-presentation-header req1) (a7-presentation-header req2)))
           (and (equal (a7-req-nonce req1) (a7-req-nonce req2))
                (equal (a7-request-context req1) (a7-request-context req2))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance ev-2-tr-injective
                                   (d1 *a7-dst-ph*) (d2 *a7-dst-ph*)
                                   (f1 (list (list (mm-ascii "nv") (a7-req-nonce req1))
                                             (list (mm-ascii "ctx") (a7-request-context req1))))
                                   (f2 (list (list (mm-ascii "nv") (a7-req-nonce req2))
                                             (list (mm-ascii "ctx") (a7-request-context req2)))))
                        (:instance sock-ph-args-ok (req req1))
                        (:instance sock-ph-args-ok (req req2))
                        (:instance sock-ph-is-tr (req req1))
                        (:instance sock-ph-is-tr (req req2)))
           :in-theory (e/d () (a7-tr a7-tr-args-ok sock-req-ph-ok a7-presentation-header
                               a7-request-context a7-req-nonce mm-ascii)))))

;; ProofVerify's c_octs in the parts of CD-6 (as np4's local split, np/context-binding.lisp).
(local
 (defun sock-init-res (pk proof header disclosed-messages message-types message-disclosures)
   (let* ((l (len message-disclosures))
          (indexes (mm-disclosure-indexes message-disclosures l))
          (disclosed-indexes (car indexes))
          (commitment-indexes (cadr indexes))
          (disclosed-scalars (mm-messages-to-scalars disclosed-messages
                                                     (mm-select message-types disclosed-indexes)
                                                     *mm-api-id*))
          (proof-result (octets-to-proof proof))
          (generators (mm-create-generators (+ l 1) *mm-api-id*))
          (q1 (nth 0 generators))
          (msg-generators (mm-slice generators 1 l))
          (domain (mm-calculate-domain pk q1 msg-generators header *mm-api-id*))
          (commitment-gens (mm-commitment-generators *mm-api-id*))
          (rec (cd7-recompute (mm-g1-p1) q1 msg-generators
                              (nth 0 commitment-gens) (nth 1 commitment-gens)
                              domain disclosed-scalars disclosed-indexes commitment-indexes
                              proof-result)))
     (list (nth 0 proof-result) (nth 1 proof-result) (nth 2 proof-result)
           (nth 0 rec) (nth 1 rec) domain (nth 2 rec)))))

(local
 (defun sock-disclosed-scalars (disclosed-messages message-types message-disclosures)
   (mm-messages-to-scalars disclosed-messages
                           (mm-select message-types
                                      (car (mm-disclosure-indexes message-disclosures
                                                                  (len message-disclosures))))
                           *mm-api-id*)))

(local
 (defun sock-disclosed-indexes (message-disclosures)
   (car (mm-disclosure-indexes message-disclosures (len message-disclosures)))))

(local
 (defun sock-commitment-indexes (message-disclosures)
   (cadr (mm-disclosure-indexes message-disclosures (len message-disclosures)))))

(local
 (defthm sock-challenge-octets-split
   (equal (np4-challenge-octets pk proof header ph disclosed-messages commitments
                                message-types message-disclosures)
          (proof-challenge-octets
           (sock-init-res pk proof header disclosed-messages message-types message-disclosures)
           (sock-disclosed-scalars disclosed-messages message-types message-disclosures)
           (sock-disclosed-indexes message-disclosures)
           commitments
           (sock-commitment-indexes message-disclosures)
           ph))
   :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
                                              '(np4-challenge-octets sock-init-res
                                                sock-disclosed-scalars sock-disclosed-indexes
                                                sock-commitment-indexes))))))

;; CD-7 (cd7-proof-verify-accepts): acceptance passes ProofVerify's checks.
(local
 (defthm sock-accepts-checks
   (implies (equal (cd7-proof-verify pk proof header ph disclosed-messages commitments
                                     message-types message-disclosures)
                   :valid)
            (cd7-verify-checks pk proof header ph disclosed-messages commitments
                               message-types message-disclosures))
   :rule-classes nil
   :hints (("Goal" :use cd7-proof-verify-accepts
            :in-theory (theory 'minimal-theory)))))

;; CD-7 (cd7-verify-challenge-input): the shape of c_octs's parts.
(local
 (defthm sock-challenge-input-shape
   (implies (and (cd7-verify-checks pk proof header ph disclosed-messages commitments
                                    message-types message-disclosures)
                 (acl2::unsigned-byte-listp 8 ph))
            (and (challenge-input-shape
                  (sock-init-res pk proof header disclosed-messages message-types
                                 message-disclosures)
                  (sock-disclosed-scalars disclosed-messages message-types message-disclosures)
                  (sock-disclosed-indexes message-disclosures)
                  commitments
                  (sock-commitment-indexes message-disclosures)
                  ph)
                 (not (equal (np4-challenge-octets pk proof header ph disclosed-messages
                                                   commitments message-types
                                                   message-disclosures)
                             :abort))
                 (not (equal (np4-challenge-octets pk proof header ph disclosed-messages
                                                   commitments message-types
                                                   message-disclosures)
                             :invalid))))
   :rule-classes nil
   :hints (("Goal" :use cd7-verify-challenge-input
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(np4-challenge-octets sock-init-res
                                         sock-disclosed-scalars sock-disclosed-indexes
                                         sock-commitment-indexes))))))

(local
 (defthm sock-ph-octets
   (implies (sock-req-ph-ok req)
            (acl2::unsigned-byte-listp 8 (a7-presentation-header req)))
   :hints (("Goal" :use (sock-ph-args-ok
                         sock-ph-is-tr
                         (:instance ev-octetsp-of-tr-when-ok
                                    (dst *a7-dst-ph*)
                                    (fields (list (list (mm-ascii "nv") (a7-req-nonce req))
                                                  (list (mm-ascii "ctx")
                                                        (a7-request-context req))))))
            :in-theory (e/d (mm-octetsp)
                            (a7-tr a7-tr-args-ok sock-req-ph-ok a7-presentation-header
                             a7-request-context a7-req-nonce mm-ascii
                             ev-octetsp-of-tr-when-ok))))))

(defthm sock-3-core-input-binds-nonce
  (let ((c1 (np4-challenge-octets pk1 proof1 header1 (a7-presentation-header req1)
                                  dm1 cm1 mt1 md1))
        (c2 (np4-challenge-octets pk2 proof2 header2 (a7-presentation-header req2)
                                  dm2 cm2 mt2 md2)))
    (implies (and (equal (cd7-proof-verify pk1 proof1 header1 (a7-presentation-header req1)
                                           dm1 cm1 mt1 md1) :valid)
                  (equal (cd7-proof-verify pk2 proof2 header2 (a7-presentation-header req2)
                                           dm2 cm2 mt2 md2) :valid)
                  (sock-req-ph-ok req1) (sock-req-ph-ok req2)
                  (equal (sock-core-ro-input c1) (sock-core-ro-input c2)))
             (equal (a7-req-nonce req1) (a7-req-nonce req2))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance sock-accepts-checks
                            (pk pk1) (proof proof1) (header header1)
                            (ph (a7-presentation-header req1)) (disclosed-messages dm1)
                            (commitments cm1) (message-types mt1) (message-disclosures md1))
                 (:instance sock-accepts-checks
                            (pk pk2) (proof proof2) (header header2)
                            (ph (a7-presentation-header req2)) (disclosed-messages dm2)
                            (commitments cm2) (message-types mt2) (message-disclosures md2))
                 (:instance sock-challenge-input-shape
                            (pk pk1) (proof proof1) (header header1)
                            (ph (a7-presentation-header req1)) (disclosed-messages dm1)
                            (commitments cm1) (message-types mt1) (message-disclosures md1))
                 (:instance sock-challenge-input-shape
                            (pk pk2) (proof proof2) (header header2)
                            (ph (a7-presentation-header req2)) (disclosed-messages dm2)
                            (commitments cm2) (message-types mt2) (message-disclosures md2))
                 (:instance sock-ph-octets (req req1))
                 (:instance sock-ph-octets (req req2))
                 (:instance cd6-challenge-octets-injective
                            (init-res1 (sock-init-res pk1 proof1 header1 dm1 mt1 md1))
                            (disclosed-messages1 (sock-disclosed-scalars dm1 mt1 md1))
                            (disclosed-indexes1 (sock-disclosed-indexes md1))
                            (commitments1 cm1)
                            (commitment-indexes1 (sock-commitment-indexes md1))
                            (ph1 (a7-presentation-header req1))
                            (init-res2 (sock-init-res pk2 proof2 header2 dm2 mt2 md2))
                            (disclosed-messages2 (sock-disclosed-scalars dm2 mt2 md2))
                            (disclosed-indexes2 (sock-disclosed-indexes md2))
                            (commitments2 cm2)
                            (commitment-indexes2 (sock-commitment-indexes md2))
                            (ph2 (a7-presentation-header req2)))
                 (:instance sock-3-ph-binds-nonce))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(sock-challenge-octets-split sock-core-ro-input
                                        (:e cd7-proof-dst) car-cons cdr-cons)))))

;; =============================================================================================
;; W3, W4, W5: the plugins' oracle inputs
;; =============================================================================================

;; Equal oracle inputs of two plugins: the same plugin_id (C3) and the same challenge input.
(local
 (defthm sock-pl-ro-input-same-pid
   (implies (equal (sock-pl-ro-input pid1 ec1 a1 v1 pr1 proof1)
                   (sock-pl-ro-input pid2 ec2 a2 v2 pr2 proof2))
            (and (equal pid1 pid2)
                 (equal (sock-pl-input pid1 ec1 a1 v1 pr1 proof1)
                        (sock-pl-input pid2 ec2 a2 v2 pr2 proof2))))
   :rule-classes nil
   :hints (("Goal" :use ((:instance sock-pl-dsts-own (pid pid1)))
            :in-theory (enable sock-pl-ro-input)))))

(defthm sock-2-core-plugin-distinct
  (not (equal (sock-core-ro-input c-octs)
              (sock-pl-ro-input pid ec attribute view params proof)))
  :rule-classes nil
  :hints (("Goal" :use ((:instance sock-pl-dsts-own (pid1 pid) (pid2 pid)))
           :in-theory (enable sock-core-ro-input sock-pl-ro-input))))

(defthm sock-2-plugin-entries-distinct
  (implies (and (sock-pl-input-ok pid1 ec1 a1 v1 pr1 proof1)
                (sock-pl-input-ok pid2 ec2 a2 v2 pr2 proof2)
                (not (equal (a7-ec-plugin-index ec1) (a7-ec-plugin-index ec2))))
           (or (and (sock-pl-bind-digest-p pid1)
                    (not (equal (sock-pl-bind-enc pid1 ec1 a1 v1 pr1 proof1)
                                (sock-pl-bind-enc pid2 ec2 a2 v2 pr2 proof2)))
                    (equal (a7-sha256 (sock-pl-bind-enc pid1 ec1 a1 v1 pr1 proof1))
                           (a7-sha256 (sock-pl-bind-enc pid2 ec2 a2 v2 pr2 proof2))))
               (not (equal (sock-pl-ro-input pid1 ec1 a1 v1 pr1 proof1)
                           (sock-pl-ro-input pid2 ec2 a2 v2 pr2 proof2)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance sock-pl-ro-input-same-pid)
                        (:instance sock-pl-input-injective (pid pid1)))
           :in-theory (e/d (sock-pl-bound) (sock-pl-ro-input a7-sha256 sock-pl-env-binding)))))

(defthm sock-2-date-is-sock-plugin
  (and (implies (and (rp-binding-ok *dr-instance* b1 ds1 as1 bs1)
                     (rp-binding-ok *dr-instance* b2 ds2 as2 bs2)
                     (equal (rp-challenge-input *dr-instance* b1 ds1 as1 bs1)
                            (rp-challenge-input *dr-instance* b2 ds2 as2 bs2)))
                (equal (rp-transcript-fields b1 ds1 as1 bs1)
                       (rp-transcript-fields b2 ds2 as2 bs2)))
       (not (equal (rp-inst-dst-challenge-h2s *dr-instance*) (cd7-proof-dst *mm-api-id*))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance rp-7-transcript-injective (inst *dr-instance*)))
           :in-theory (disable rp-7-transcript-injective rp-binding-ok rp-challenge-input
                               rp-transcript-fields))))


(defthm sock-1-plugin-input-binds-statement
  (let* ((st1 (a7-verifier-statements iss1 req1 parsed1))
         (st2 (a7-verifier-statements iss2 req2 parsed2))
         (pe1 (nth p1 (a7-req-plugins req1)))
         (pe2 (nth p2 (a7-req-plugins req2)))
         (pid1 (a7-pe-plugin-id pe1))
         (pid2 (a7-pe-plugin-id pe2))
         (ec1 (a7-env-context (a7-req-nonce req1) (nth 0 st1) p1))
         (ec2 (a7-env-context (a7-req-nonce req2) (nth 0 st2) p2))
         (v1 (nth p1 (nth 1 st1)))
         (v2 (nth p2 (nth 1 st2)))
         (e1 (sock-pl-bind-enc pid1 ec1 (a7-cv-attribute v1) v1 (a7-pe-params pe1) proof1))
         (e2 (sock-pl-bind-enc pid2 ec2 (a7-cv-attribute v2) v2 (a7-pe-params pe2) proof2)))
    (implies (and (ev-run-ok iss1 req1 parsed1)
                  (ev-run-ok iss2 req2 parsed2)
                  (a7-request-typed-p req1)
                  (a7-request-typed-p req2)
                  (a7-parsed-points-p parsed1)
                  (a7-parsed-points-p parsed2)
                  (natp p1) (< p1 (len (a7-req-plugins req1)))
                  (natp p2) (< p2 (len (a7-req-plugins req2)))
                  (sock-pl-input-ok pid1 ec1 (a7-cv-attribute v1) v1 (a7-pe-params pe1) proof1)
                  (sock-pl-input-ok pid2 ec2 (a7-cv-attribute v2) v2 (a7-pe-params pe2) proof2)
                  (equal (sock-pl-ro-input pid1 ec1 (a7-cv-attribute v1) v1 (a7-pe-params pe1)
                                           proof1)
                         (sock-pl-ro-input pid2 ec2 (a7-cv-attribute v2) v2 (a7-pe-params pe2)
                                           proof2)))
             (or (and (sock-pl-digest-p pid1)
                      (not (equal (nth 0 st1) (nth 0 st2)))
                      (equal (a7-sha256 (nth 0 st1)) (a7-sha256 (nth 0 st2))))
                 (and (sock-pl-bind-digest-p pid1)
                      (not (equal e1 e2))
                      (equal (a7-sha256 e1) (a7-sha256 e2)))
                 (and (equal p1 p2)
                      (equal (sock-pl-socket-stmt req1 st1 p1) (sock-pl-socket-stmt req2 st2 p2))
                      (equal (sock-pl-svals pid1 (a7-cv-attribute v1) v1 (a7-pe-params pe1))
                             (sock-pl-svals pid2 (a7-cv-attribute v2) v2 (a7-pe-params pe2)))
                      (equal (sock-pl-fm pid1 v1 (a7-pe-params pe1) proof1)
                             (sock-pl-fm pid2 v2 (a7-pe-params pe2) proof2))))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance sock-pl-ro-input-same-pid
                            (pid1 (a7-pe-plugin-id (nth p1 (a7-req-plugins req1))))
                            (pid2 (a7-pe-plugin-id (nth p2 (a7-req-plugins req2))))
                            (ec1 (a7-env-context (a7-req-nonce req1)
                                                 (nth 0 (a7-verifier-statements iss1 req1 parsed1))
                                                 p1))
                            (ec2 (a7-env-context (a7-req-nonce req2)
                                                 (nth 0 (a7-verifier-statements iss2 req2 parsed2))
                                                 p2))
                            (v1 (nth p1 (nth 1 (a7-verifier-statements iss1 req1 parsed1))))
                            (v2 (nth p2 (nth 1 (a7-verifier-statements iss2 req2 parsed2))))
                            (a1 (a7-cv-attribute
                                 (nth p1 (nth 1 (a7-verifier-statements iss1 req1 parsed1)))))
                            (a2 (a7-cv-attribute
                                 (nth p2 (nth 1 (a7-verifier-statements iss2 req2 parsed2)))))
                            (pr1 (a7-pe-params (nth p1 (a7-req-plugins req1))))
                            (pr2 (a7-pe-params (nth p2 (a7-req-plugins req2)))))
                 (:instance sock-pl-input-injective
                            (pid (a7-pe-plugin-id (nth p1 (a7-req-plugins req1))))
                            (ec1 (a7-env-context (a7-req-nonce req1)
                                                 (nth 0 (a7-verifier-statements iss1 req1 parsed1))
                                                 p1))
                            (ec2 (a7-env-context (a7-req-nonce req2)
                                                 (nth 0 (a7-verifier-statements iss2 req2 parsed2))
                                                 p2))
                            (v1 (nth p1 (nth 1 (a7-verifier-statements iss1 req1 parsed1))))
                            (v2 (nth p2 (nth 1 (a7-verifier-statements iss2 req2 parsed2))))
                            (a1 (a7-cv-attribute
                                 (nth p1 (nth 1 (a7-verifier-statements iss1 req1 parsed1)))))
                            (a2 (a7-cv-attribute
                                 (nth p2 (nth 1 (a7-verifier-statements iss2 req2 parsed2)))))
                            (pr1 (a7-pe-params (nth p1 (a7-req-plugins req1))))
                            (pr2 (a7-pe-params (nth p2 (a7-req-plugins req2)))))
                 (:instance ev-2-verifier-env-binds-entry (p p1)))
           :in-theory (e/d (sock-pl-socket-stmt sock-pl-bound sock-pl-env-binding
                            a7-env-context a7-ec-plugin-index a7-ec-nonce a7-ec-env)
                           (a7-verifier-statements ev-run-ok a7-request-typed-p
                            a7-parsed-points-p a7-attr-essence a7-sha256 sock-pl-ro-input
                            dr-date-range-setup a7-cv-attribute a7-cv-credential
                            a7-cv-indexes a7-cv-commitments a7-pe-plugin-id a7-pe-params
                            a7-req-plugins a7-req-nonce)))))

;; =============================================================================================
;; W7: the disclosed values
;; =============================================================================================

(local
 (defun sock-bbs-ind (i k iss pcs)
   (if (or (zp i) (endp iss))
       (list i k iss pcs)
     (sock-bbs-ind (- i 1) (+ 1 k) (cdr iss) (cdr pcs)))))

;; The BBS loop of verify_presentation, from K: entry i of its result is credential (k + i)'s
;; disclosed pairs, and its BBS proof was accepted.
(local
 (defthm sock-verify-bbs-proofs-nth
   (implies (and (not (mm-failp (a7-verify-bbs-proofs k iss pcs request ph)))
                 (natp k) (natp i) (< i (len iss)))
            (and (equal (nth i (a7-verify-bbs-proofs k iss pcs request ph))
                        (a7-pairs (a7-creq-disclose (nth (+ k i) (a7-req-credentials request)))
                                  (a7-pc-disclosed (nth i pcs))))
                 (equal (cd7-proof-verify (a7-ip-pk (nth i iss)) (a7-pc-bbs-proof (nth i pcs))
                                          (a7-credential-header (nth i iss)) ph
                                          (a7-pc-disclosed (nth i pcs))
                                          (a7-pc-commitments (nth i pcs))
                                          (a7-schema-message-types (a7-ip-schema (nth i iss)))
                                          (a7-disclosure-states request (+ k i)
                                                                (a7-ip-schema (nth i iss))))
                        :valid)))
   :rule-classes nil
   :hints (("Goal" :induct (sock-bbs-ind i k iss pcs)
            :expand ((a7-verify-bbs-proofs k iss pcs request ph))
            :in-theory (e/d (a7-verify-bbs-proofs)
                            (cd7-proof-verify a7-credential-header a7-disclosure-states
                             a7-pairs a7-schema-message-types a7-creq-disclose
                             a7-req-credentials a7-pc-disclosed a7-pc-bbs-proof
                             a7-pc-commitments a7-ip-pk a7-ip-schema))))))

(local
 (defthm sock-verify-presentation-parts
   (let ((parsed (a7-parse-presentation pres issuers request))
         (res (a7-verify-presentation registry issuers request pres)))
     (implies (not (mm-failp res))
              (and (not (mm-failp (a7-verify-bbs-proofs 0 issuers (nth 0 parsed) request
                                                        (a7-presentation-header request))))
                   (equal (nth 0 res)
                          (a7-verify-bbs-proofs 0 issuers (nth 0 parsed) request
                                                (a7-presentation-header request))))))
   :rule-classes nil
   :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
                                              '(a7-verify-presentation mm-failp nth
                                                (:e zp) car-cons cdr-cons))))))

(defthm sock-4-disclosed-ok
  (let* ((parsed (a7-parse-presentation pres issuers request))
         (res (a7-verify-presentation registry issuers request pres))
         (pc (nth k (nth 0 parsed)))
         (ip (nth k issuers))
         (schema (a7-ip-schema ip))
         (d-idx (nth 1 (a7-message-indexes request k schema))))
    (implies (and (not (mm-failp res)) (natp k) (< k (len issuers)))
             (and (equal (nth k (nth 0 res))
                         (a7-pairs (a7-creq-disclose (nth k (a7-req-credentials request)))
                                   (a7-pc-disclosed pc)))
                  (equal (cd7-proof-verify (a7-ip-pk ip) (a7-pc-bbs-proof pc)
                                           (a7-credential-header ip)
                                           (a7-presentation-header request)
                                           (a7-pc-disclosed pc) (a7-pc-commitments pc)
                                           (a7-schema-message-types schema)
                                           (a7-disclosure-states request k schema))
                         :valid)
                  (equal (a7-disclosed-scalars ip d-idx (a7-pc-disclosed pc))
                         (mm-messages-to-scalars (a7-pc-disclosed pc)
                                                 (mm-select (a7-schema-message-types schema)
                                                            d-idx)
                                                 *mm-api-id*)))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance sock-verify-bbs-proofs-nth
                            (k 0) (i k) (iss issuers)
                            (pcs (nth 0 (a7-parse-presentation pres issuers request)))
                            (ph (a7-presentation-header request)))
                 (:instance sock-verify-presentation-parts))
           :in-theory (e/d (a7-disclosed-scalars)
                           (a7-verify-presentation a7-verifier-check-request
                            a7-parse-presentation a7-presentation-header a7-verify-bbs-proofs
                            a7-verifier-statements a7-verify-plugin-proofs
                            cd7-proof-verify a7-credential-header a7-disclosure-states
                            a7-pairs a7-schema-message-types a7-message-indexes
                            mm-messages-to-scalars mm-select a7-creq-disclose
                            a7-req-credentials a7-pc-disclosed a7-pc-bbs-proof
                            a7-pc-commitments a7-ip-pk a7-ip-schema mm-failp)))))


;; =============================================================================================
;; W9: the attribute handlers
;; =============================================================================================

(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/list-fix" :dir :system))

(local
 (defthm sock-select-index-range
   (implies (and (natp o) (natp n))
            (equal (mm-select x (a7-index-range o n))
                   (take n (nthcdr o x))))
   :hints (("Goal" :induct (a7-index-range o n)
            :in-theory (enable a7-index-range mm-select)))))

;; The messages issue writes for one attribute.
(local
 (defun sock-block (attr value)
   (if (eq (a7-attr-kind attr) :octets)
       (list value)
     (let ((scalars (a7-handler-encode (a7-attr-type-id attr) (a7-scalars-spec attr) value)))
       (take (len scalars) scalars)))))

(local
 (defthm sock-issue-messages-cons
   (implies (and (consp attrs)
                 (not (equal (a7-issue-messages attrs vals) :invalid)))
            (and (equal (a7-issue-messages attrs vals)
                        (append (sock-block (car attrs) (car vals))
                                (a7-issue-messages (cdr attrs) (cdr vals))))
                 (not (equal (a7-issue-messages (cdr attrs) (cdr vals)) :invalid))
                 (equal (len (sock-block (car attrs) (car vals)))
                        (a7-message-count (car attrs)))
                 (natp (a7-message-count (car attrs)))
                 (implies (not (eq (a7-attr-kind (car attrs)) :octets))
                          (a7-scalars-ok (a7-handler-encode (a7-attr-type-id (car attrs))
                                                            (a7-scalars-spec (car attrs))
                                                            (car vals))
                                         (a7-attr-bits (car attrs))))))
   :hints (("Goal" :expand ((a7-issue-messages attrs vals))
            :in-theory (e/d (sock-block a7-message-count) (a7-handler-encode a7-scalars-ok))))))

(local
 (defthm sock-scalars-ok-of-true-list-fix
   (equal (a7-scalars-ok (true-list-fix x) bits)
          (a7-scalars-ok x bits))
   :hints (("Goal" :in-theory (enable a7-scalars-ok true-list-fix)))))

(local
 (defthm sock-nthcdr-len-append
   (equal (nthcdr (len p) (append p x)) x)))

(local
 (defthm sock-take-len-append
   (implies (equal n (len h))
            (equal (take n (append h r)) (true-list-fix h)))))

(local
 (defthm sock-nth-of-cdr
   (implies (natp j)
            (equal (nth j (cdr x)) (nth (+ 1 j) x)))))

(local
 (defun sock-find-ind (attrs vals name a0 o0 p)
   (if (or (endp attrs) (equal (a7-attr-name (car attrs)) name))
       (list vals a0 o0 p)
     (sock-find-ind (cdr attrs) (cdr vals) name (+ 1 a0)
                    (+ o0 (len (sock-block (car attrs) (car vals))))
                    (append p (sock-block (car attrs) (car vals)))))))

(local
 (defthm sock-find-pos-bound
   (let ((found (a7-find-attribute-loop attrs name a0 o0)))
     (implies (and (natp a0) (not (equal found :none)))
              (and (natp (a7-found-pos found))
                   (<= a0 (a7-found-pos found)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (enable a7-find-attribute-loop a7-found-pos)))))

(local
 (defthm sock-issue-messages-select
   (let ((found (a7-find-attribute-loop attrs name a0 o0))
         (msgs (a7-issue-messages attrs vals)))
     (implies (and (not (equal msgs :invalid))
                   (not (equal found :none))
                   (eq (a7-attr-kind (a7-found-attr found)) :scalars)
                   (natp a0) (natp o0)
                   (equal (len p) o0))
              (and (equal (mm-select (append p msgs) (a7-found-idx found))
                          (true-list-fix (a7-handler-encode (a7-attr-type-id (a7-found-attr found))
                                                       (a7-scalars-spec (a7-found-attr found))
                                                       (nth (- (a7-found-pos found) a0)
                                                            vals))))
                   (a7-scalars-ok (a7-handler-encode (a7-attr-type-id (a7-found-attr found))
                                                     (a7-scalars-spec (a7-found-attr found))
                                                     (nth (- (a7-found-pos found) a0) vals))
                                  (a7-attr-bits (a7-found-attr found))))))
   :hints (("Goal" :induct (sock-find-ind attrs vals name a0 o0 p)
            :in-theory (e/d (a7-find-attribute-loop a7-found-attr a7-found-idx a7-found-pos
                             a7-message-count)
                            (a7-issue-messages a7-handler-encode a7-scalars-ok sock-block
                             a7-index-range mm-select)))
           ("Subgoal *1/2" :use ((:instance sock-issue-messages-cons)
                                 (:instance sock-find-pos-bound (attrs (cdr attrs))
                                            (a0 (+ 1 a0))
                                            (o0 (+ o0 (len (sock-block (car attrs)
                                                                       (car vals))))))))
           ("Subgoal *1/1" :use ((:instance sock-issue-messages-cons))
            :in-theory (e/d (a7-find-attribute-loop a7-found-attr a7-found-idx a7-found-pos
                             a7-message-count sock-block)
                            (a7-issue-messages a7-handler-encode a7-scalars-ok
                             a7-index-range mm-select))))))

(defthm sock-4-iss-link
  (let* ((cred (a7-issue handlers sk ip values))
         (schema (a7-ip-schema ip))
         (found (a7-find-attribute schema name))
         (a (a7-found-pos found))
         (attr (a7-found-attr found))
         (idx (a7-found-idx found)))
    (implies (and (not (mm-failp cred))
                  (not (equal found :none))
                  (eq (a7-attr-kind attr) :scalars))
             (and (equal (mm-select (a7-cred-messages cred) idx)
                         (true-list-fix
                          (a7-handler-encode (a7-attr-type-id attr) (a7-scalars-spec attr)
                                             (nth a values))))
                  (a7-scalars-ok (mm-select (a7-cred-messages cred) idx) (a7-attr-bits attr)))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance sock-issue-messages-select
                            (attrs (a7-schema-attributes (a7-ip-schema ip)))
                            (vals values) (a0 0) (o0 0) (p nil)))
           :in-theory (e/d (a7-issue a7-cred-messages a7-find-attribute)
                           (a7-issue-messages a7-handler-encode a7-scalars-ok mm-select
                            a7-find-attribute-loop mm-sign a7-credential-header
                            a7-valid-schema a7-handlers-present)))))

;; =============================================================================================
;; W8: the domain
;; =============================================================================================

(local
 (defthm sock-len-states-loop
   (implies (and (natp tt) (natp l))
            (equal (len (a7-states-loop tt l c-idx d-idx))
                   (nfix (- l tt))))
   :hints (("Goal" :induct (a7-states-loop tt l c-idx d-idx)))))

(local
 (defthm sock-len-repeat-scalar
   (equal (len (a7-repeat-scalar n)) (nfix n))
   :hints (("Goal" :in-theory (enable a7-repeat-scalar)))))

(local
 (defun sock-attrs-ind (attrs vals)
   (if (endp attrs)
       vals
     (sock-attrs-ind (cdr attrs) (cdr vals)))))

(local
 (defthm sock-len-issue-messages
   (implies (not (equal (a7-issue-messages attributes values) :invalid))
            (equal (len (a7-issue-messages attributes values))
                   (len (a7-schema-message-types-loop attributes))))
   :hints (("Goal" :induct (sock-attrs-ind attributes values)
            :in-theory (e/d (a7-schema-message-types-loop a7-message-count)
                            (a7-issue-messages sock-block a7-handler-encode a7-scalars-ok)))
           ("Subgoal *1/2" :use ((:instance sock-issue-messages-cons
                                            (attrs attributes) (vals values))))
           ("Subgoal *1/1" :use ((:instance sock-issue-messages-cons
                                            (attrs attributes) (vals values)))
            :expand ((a7-issue-messages attributes values))))))

(defthm sock-4-dom-ok
  (and (implies (and (equal (a7-validate-request request issuers) :valid)
                     (natp k) (< k (len issuers)))
                (equal (len (a7-disclosure-states request k (a7-ip-schema (nth k issuers))))
                       (len (a7-schema-message-types (a7-ip-schema (nth k issuers))))))
       (implies (not (mm-failp (a7-issue handlers sk ip values)))
                (equal (len (a7-cred-messages (a7-issue handlers sk ip values)))
                       (len (a7-schema-message-types (a7-ip-schema ip))))))
  :rule-classes nil
  :hints (("Goal" :in-theory (e/d (a7-disclosure-states a7-issue a7-cred-messages
                                   a7-schema-message-types)
                                  (a7-states-loop a7-validate-request a7-message-indexes
                                   a7-issue-messages a7-schema-message-types-loop mm-sign
                                   a7-credential-header a7-valid-schema)))))

;; =============================================================================================
;; W10: the rounds
;; =============================================================================================

(defthm sock-5-round-inputs-joint-injective
  (implies (and (sock-mr-input-ok pid ec1 a1 v1 pr1 r1 x1)
                (sock-mr-input-ok pid ec2 a2 v2 pr2 r2 x2)
                (equal (sock-mr-input pid ec1 a1 v1 pr1 r1 x1)
                       (sock-mr-input pid ec2 a2 v2 pr2 r2 x2)))
           (and (equal r1 r2)
                (equal x1 x2)
                (equal (sock-mr-fields pid ec1 a1 v1 pr1 r1 x1)
                       (sock-mr-fields pid ec2 a2 v2 pr2 r2 x2))))
  :rule-classes nil
  :hints (("Goal" :use sock-mr-input-injective
           :in-theory (enable sock-mr-fields))))
