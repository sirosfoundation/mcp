; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; The concrete pseudonym/1 challenge-input witness for the socket's single-
; challenge premises W3, W4 and W5. The proof argument is the verifier's
; octet string. Its first message is recomputed by PseudonymVerify, and its
; only digest-mediated field is the envelope. Distinct envelope bytes with
; the same digest are an explicit collision alternative.

(in-package "ETSI-CD")

(include-book "binding")
(include-book "verifier")
(include-book "../socket/premises")

(local (in-theory (disable pm-parse-proof pm-pseudonym-setup pm-verify pm-first-message
                           pm-binding-ok pm-tuple-p pm-challenge pm-7-transcript-injective
                           pm-6-encode-parse pm-1-setup-shape mm-octetsp a7-sha256
                           mm-commitment-generators (:e mm-commitment-generators)
                           pm-proof-to-octets
                           a7-attr-name a7-cv-attribute a7-cv-commitments a7-cv-credential
                           a7-cv-indexes a7-attr-essence a7-pe-params a7-pe-plugin-id
                           a7-req-plugins a7-req-nonce a7-verifier-statements ev-run-ok
                           a7-request-typed-p a7-parsed-points-p pm-recompute-t1 pm-recompute-t2
                           pm-challenge-input pm-2-verify-accepts)))

(defun pm-socket-parse (view params proof)
  (pm-parse-proof proof (nth 2 (pm-pseudonym-setup (a7-cv-attribute view) params))))

(defun pm-socket-input (ec view params proof)
  (let ((fm (pm-first-message view params (pm-socket-parse view params proof))))
    (pm-challenge-input ec (a7-attr-name (a7-cv-attribute view)) params
                        (a7-cv-commitments view) (nth 0 fm) (nth 1 fm) (nth 2 fm))))

(defun pm-socket-input-ok (ec view params proof)
  (let* ((setup (pm-pseudonym-setup (a7-cv-attribute view) params))
         (pr (pm-socket-parse view params proof))
         (fm (pm-first-message view params pr))
         (ds (a7-cv-commitments view)))
    (and (not (eq setup :invalid))
         (equal (len ds) (nth 2 setup))
         (not (mm-failp (mm-commitment-generators *mm-api-id*)))
         (mm-octetsp proof)
         (not (eq pr :invalid))
         (not (equal (nth 2 fm) (mm-g1-identity)))
         (pm-binding-ok ec (a7-attr-name (a7-cv-attribute view)) params ds
                        (nth 0 fm) (nth 1 fm) (nth 2 fm)))))

(defun pm-socket-oracle-input (ec view params proof)
  (list :h2s *pm-dst-challenge-h2s* (pm-socket-input ec view params proof)))

(defun pm-socket-statement-values (view)
  (list (a7-attr-name (a7-cv-attribute view)) (a7-cv-commitments view)))

(defun pm-socket-first-message (view params proof)
  (pm-first-message view params (pm-socket-parse view params proof)))

(defthm pm-socket-strict-proof
  (let* ((k (nth 2 (pm-pseudonym-setup (a7-cv-attribute view) params)))
         (pr (pm-socket-parse view params proof)))
    (implies (pm-socket-input-ok ec view params proof)
             (and (pm-tuple-p k (nth 1 pr) (nth 2 pr) (nth 3 pr) (nth 4 pr))
                  (equal proof (pm-proof-to-octets (nth 1 pr) (nth 2 pr)
                                                   (nth 3 pr) (nth 4 pr)))
                  (equal (len proof) (+ 84 (* 64 k))))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance pm-1-setup-shape (attribute (a7-cv-attribute view)))
                        (:instance pm-6-encode-parse
                                   (x proof) (k (nth 2 (pm-pseudonym-setup (a7-cv-attribute view)
                                                                          params)))))
           :in-theory (enable pm-proof-length))))

(defthm pm-socket-verify-challenge
  (implies (and (not (mm-failp (pm-verify ec view params proof own-id)))
                (mm-octetsp proof))
           (and (not (mm-failp (pm-socket-input ec view params proof)))
                (equal (mm-hash-to-scalar (pm-socket-input ec view params proof)
                                          *pm-dst-challenge-h2s*)
                       (nth 2 (pm-socket-parse view params proof)))))
  :rule-classes nil
  :hints (("Goal" :use (pm-2-verify-accepts
                 (:instance pm-6-encode-parse
                            (x proof) (k (len (a7-cv-commitments view)))))
           :in-theory (e/d (pm-first-message pm-challenge pm-socket-input pm-socket-parse
                            pm-tuple-p mm-canonical-scalar)
                           (mm-hash-to-scalar)))))

(local
 (in-theory (disable pm-socket-first-message pm-socket-parse pm-socket-input-ok
                     pm-socket-input pm-socket-oracle-input pm-socket-statement-values)))

;; W5 (C1). The field digest is explicit; C1 does not assume SHA-256 injective.
(defthm pm-socket-input-binds-fields
  (implies (and (pm-socket-input-ok ec1 v1 params1 proof1)
                (pm-socket-input-ok ec2 v2 params2 proof2)
                (equal (pm-socket-oracle-input ec1 v1 params1 proof1)
                       (pm-socket-oracle-input ec2 v2 params2 proof2)))
           (and (equal (a7-ec-plugin-index ec1) (a7-ec-plugin-index ec2))
                (equal (a7-ec-nonce ec1) (a7-ec-nonce ec2))
                (equal (a7-env-digest ec1) (a7-env-digest ec2))
                (equal params1 params2)
                (equal (pm-socket-statement-values v1) (pm-socket-statement-values v2))
                (equal (pm-socket-first-message v1 params1 proof1)
                       (pm-socket-first-message v2 params2 proof2))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance pm-7-transcript-injective
                            (name1 (a7-attr-name (a7-cv-attribute v1)))
                            (name2 (a7-attr-name (a7-cv-attribute v2)))
                            (ds1 (a7-cv-commitments v1))
                            (ds2 (a7-cv-commitments v2))
                            (nym1 (nth 0 (pm-first-message v1 params1 (pm-socket-parse v1 params1 proof1))))
                            (t11 (nth 1 (pm-first-message v1 params1 (pm-socket-parse v1 params1 proof1))))
                            (t21 (nth 2 (pm-first-message v1 params1 (pm-socket-parse v1 params1 proof1))))
                            (nym2 (nth 0 (pm-first-message v2 params2 (pm-socket-parse v2 params2 proof2))))
                            (t12 (nth 1 (pm-first-message v2 params2 (pm-socket-parse v2 params2 proof2))))
                            (t22 (nth 2 (pm-first-message v2 params2 (pm-socket-parse v2 params2 proof2))))))
           :in-theory (e/d (pm-socket-input-ok pm-socket-oracle-input pm-socket-input
                            pm-transcript-fields pm-socket-statement-values pm-socket-first-message
                            pm-first-message)
                           (a7-env-digest a7-ec-env a7-ec-nonce a7-ec-plugin-index
                            ev-accessors-of-lists)))))

;; W4 and W5 (C2/C3) for the concrete single-round core, date and pseudonym inputs.
;; PM-7 covers the plugin's other DSTs and the other Annex A suites.
(defthm pm-socket-oracle-inputs-distinct
  (and (not (equal (pm-socket-oracle-input ec view params proof)
                   (sock-core-ro-input core-input)))
       (not (equal (pm-socket-oracle-input ec view params proof)
                   (list :h2s (rp-inst-dst-challenge-h2s *dr-instance*) date-input)))
       (implies (and (pm-socket-input-ok ec1 v1 params1 proof1)
                     (pm-socket-input-ok ec2 v2 params2 proof2)
                     (not (equal (a7-ec-plugin-index ec1) (a7-ec-plugin-index ec2))))
                (not (equal (pm-socket-oracle-input ec1 v1 params1 proof1)
                            (pm-socket-oracle-input ec2 v2 params2 proof2)))))
  :rule-classes nil
  :hints (("Goal" :use pm-socket-input-binds-fields
           :in-theory (e/d (pm-socket-oracle-input sock-core-ro-input)
                           (a7-ec-plugin-index)))))

;; W3 for accepted envelope statements. Equal oracle inputs determine the
;; entire socket statement and recomputed first message, or expose a concrete
;; SHA-256 collision. PM-7 first fixes the nonce, entry index and env digest;
;; EV-2 then fixes the rest of the statement once the envelope bytes agree.
(defthm pm-socket-input-binds-statement
  (let* ((st1 (a7-verifier-statements iss1 req1 parsed1))
         (st2 (a7-verifier-statements iss2 req2 parsed2))
         (pe1 (nth p1 (a7-req-plugins req1)))
         (pe2 (nth p2 (a7-req-plugins req2)))
         (params1 (a7-pe-params pe1))
         (params2 (a7-pe-params pe2))
         (ec1 (a7-env-context (a7-req-nonce req1) (nth 0 st1) p1))
         (ec2 (a7-env-context (a7-req-nonce req2) (nth 0 st2) p2))
         (v1 (nth p1 (nth 1 st1)))
         (v2 (nth p2 (nth 1 st2))))
    (implies (and (ev-run-ok iss1 req1 parsed1)
                  (ev-run-ok iss2 req2 parsed2)
                  (a7-request-typed-p req1) (a7-request-typed-p req2)
                  (a7-parsed-points-p parsed1) (a7-parsed-points-p parsed2)
                  (natp p1) (< p1 (len (a7-req-plugins req1)))
                  (natp p2) (< p2 (len (a7-req-plugins req2)))
                  (equal (a7-pe-plugin-id pe1) *pm-plugin-id*)
                  (equal (a7-pe-plugin-id pe2) *pm-plugin-id*)
                  (pm-socket-input-ok ec1 v1 params1 proof1)
                  (pm-socket-input-ok ec2 v2 params2 proof2)
                  (equal (pm-socket-oracle-input ec1 v1 params1 proof1)
                         (pm-socket-oracle-input ec2 v2 params2 proof2)))
             (or (and (not (equal (nth 0 st1) (nth 0 st2)))
                      (equal (a7-sha256 (nth 0 st1)) (a7-sha256 (nth 0 st2))))
                 (and (equal p1 p2)
                      (equal (sock-pl-socket-stmt req1 st1 p1) (sock-pl-socket-stmt req2 st2 p2))
                      (equal (pm-socket-statement-values v1) (pm-socket-statement-values v2))
                      (equal (pm-socket-first-message v1 params1 proof1)
                             (pm-socket-first-message v2 params2 proof2))))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance ev-2-verifier-env-binds-entry (p p1))
                 (:instance pm-socket-input-binds-fields
                            (ec1 (a7-env-context (a7-req-nonce req1)
                                                 (nth 0 (a7-verifier-statements iss1 req1 parsed1)) p1))
                            (ec2 (a7-env-context (a7-req-nonce req2)
                                                 (nth 0 (a7-verifier-statements iss2 req2 parsed2)) p2))
                            (v1 (nth p1 (nth 1 (a7-verifier-statements iss1 req1 parsed1))))
                            (v2 (nth p2 (nth 1 (a7-verifier-statements iss2 req2 parsed2))))
                            (params1 (a7-pe-params (nth p1 (a7-req-plugins req1))))
                            (params2 (a7-pe-params (nth p2 (a7-req-plugins req2))))))
           :in-theory (enable sock-pl-socket-stmt a7-env-digest a7-env-context
                              a7-ec-plugin-index a7-ec-nonce a7-ec-env))))
