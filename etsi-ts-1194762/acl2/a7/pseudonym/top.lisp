; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; PM-TOP. The concrete pseudonym verifier accepts a presentation at entry p.
; Take a rewind of its BBS proof and a rewind of its pseudonym proof, with the
; checks and first-message conditions of CD-10 and PM-4 respectively. These
; are the joint-extraction premise. Both first proofs are the presentation's.
; The result includes CD-10's three alternatives and either agreement between
; the accepted nym and the polynomial of the signature extraction at the
; schema-designated positions, together with equality of every extracted
; coefficient, or an explicit CD-3 discrete logarithm of Y_0 to base Y_1.
; No issuance record or seed-encoding validity is inferred from an arbitrary
; proof: PM-4 only requires the extracted seeds to be canonical scalars.

(in-package "ETSI-CD")

(include-book "verifier")
(include-book "extraction")
(include-book "../date/top")

(local (in-theory (disable a7-parse-presentation a7-verifier-statements pm-verify-presentation
                           a7-validate-request a7-verifier-views a7-disclosure-states
                           a7-message-indexes a7-schema-message-types a7-find-attribute
                           a7-req-plugins a7-req-nonce a7-pe-credential a7-pe-attribute a7-pe-params
                           a7-ip-schema a7-ip-pk a7-pc-disclosed a7-pc-bbs-proof a7-pc-commitments
                           a7-found-attr a7-found-idx a7-credential-header a7-presentation-header
                           a7-env-context a7-cv-attribute a7-cv-commitments a7-cv-indexes
                           mm-disclosure-indexes mm-commitment-generators (:e mm-commitment-generators)
                           mm-octets-to-pubkey cd10-checks-and-pairing cd10-init-res octets-to-proof
                           cd10-extract-m cd10-extract-s cd10-full-scalars cd3-extract
                           cd10-alternatives mm-messages-to-scalars pm-polynomial-point-cons
                           pm-verify pm-check-request pm-pseudonym-setup pm-parse-proof
                           pm-challenge pm-commitments-match-p pm-recompute-t1 pm-recompute-t2
                           pm-extract-scalars pm-tuple-p pm-1-setup-shape pm-6-encode-parse
                           pm-4-extract-core)))

;; All the checks of PseudonymVerify except recomputing and comparing its
;; challenge. The own-id check is already discharged on the same view by the
;; accepted first proof. The two proof strings have the specified octet type.
(defun pm-proof-pair-p (view params proof proof2)
  (let* ((setup (pm-pseudonym-setup (a7-cv-attribute view) params))
         (k (nth 2 setup))
         (pr (pm-parse-proof proof k))
         (pr2 (pm-parse-proof proof2 k))
         (fm (pm-first-message view params pr)))
    (and (not (eq setup :invalid))
         (equal (len (a7-cv-commitments view)) k)
         (not (mm-failp (mm-commitment-generators *mm-api-id*)))
         (mm-octetsp proof) (mm-octetsp proof2)
         (not (eq pr :invalid)) (not (eq pr2 :invalid))
         (not (equal (nth 2 fm) (mm-g1-identity)))
         (equal fm (pm-first-message view params pr2))
         (not (equal (nth 2 pr) (nth 2 pr2))))))

(defun pm-bbs-pair-p (pk proof proof2 header ph values cms types states)
  (and (cd10-checks-and-pairing pk proof header ph values cms types states)
       (cd10-checks-and-pairing pk proof2 header ph values cms types states)
       (equal (cd10-init-res pk proof header values types states)
              (cd10-init-res pk proof2 header values types states))
       (not (equal (nth 10 (octets-to-proof proof)) (nth 10 (octets-to-proof proof2))))))

(defun pm-extracted-bbs-messages (proof proof2 values types states)
  (let* ((l (len states))
         (d-idx (car (mm-disclosure-indexes states l)))
         (ds (mm-messages-to-scalars values (mm-select types d-idx) *mm-api-id*)))
    (cd10-full-scalars ds d-idx (cd10-extract-m (octets-to-proof proof)
                                              (octets-to-proof proof2)) l)))

(defun pm-pair-extracted-seeds (pr pr2)
  (pm-extract-scalars (nth 3 pr) (nth 3 pr2) (nth 2 pr) (nth 2 pr2)))

(defun pm-opening-dlog (pr pr2 ms-bbs ss-bbs)
  (let ((ms (pm-pair-extracted-seeds pr pr2))
        (ss (pm-extract-scalars (nth 4 pr) (nth 4 pr2) (nth 2 pr) (nth 2 pr2))))
    (cd3-extract ms ss ms-bbs ss-bbs)))

;; Collect the BBS openings at position(c_idx, j), in the view's order.
;; The same selector EV-3 uses for the commitments runs on the openings.
(local
 (defthm pm-bbs-opening-at-index
   (let* ((gens (mm-commitment-generators *mm-api-id*))
          (b (cd7-position c-idx j))
          (m (nth j (pm-extracted-bbs-messages proof proof2 values types states)))
          (s (nth b (cd10-extract-s (octets-to-proof proof) (octets-to-proof proof2)))))
     (implies (and (pm-bbs-pair-p pk proof proof2 header ph values cms types states)
                   (equal (cadr (mm-disclosure-indexes states (len states))) c-idx)
                   (member-equal j c-idx))
              (and (mm-canonical-scalar m)
                   (mm-canonical-scalar s)
                   (equal (nth b cms)
                          (mm-g1-add (mm-g1-mul (nth 0 gens) m)
                                     (mm-g1-mul (nth 1 gens) s))))))
   :rule-classes nil
   :hints (("Goal" :use (dt-bbs-opening dt-bbs-m-canonical dt-bbs-s-canonical)
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(pm-bbs-pair-p pm-extracted-bbs-messages (:e nth)))))))

(local
 (defthm pm-bbs-view-openings
   (let* ((gens (mm-commitment-generators *mm-api-id*))
          (full (pm-extracted-bbs-messages proof proof2 values types states))
          (openings (cd10-extract-s (octets-to-proof proof) (octets-to-proof proof2)))
          (ds (ev-at-positions idx c-idx cms))
          (ms-bbs (mm-select full idx))
          (ss-bbs (ev-at-positions idx c-idx openings)))
     (implies (and (pm-bbs-pair-p pk proof proof2 header ph values cms types states)
                   (equal (cadr (mm-disclosure-indexes states (len states))) c-idx)
                   (not (mm-failp gens))
                   (subsetp-equal idx c-idx))
              (and (true-listp ms-bbs)
                   (true-listp ss-bbs)
                   (mm-valid-scalars ms-bbs)
                   (mm-valid-scalars ss-bbs)
                   (mm-in-g1 ds)
                   (pm-commitments-match-p ds ms-bbs ss-bbs (nth 0 gens) (nth 1 gens)))))
   :rule-classes nil
   :hints (("Goal" :induct (ev-at-positions idx c-idx cms)
            :in-theory (enable pm-commitments-match-p))
           ("Subgoal *1/2"
            :use ((:instance pm-bbs-opening-at-index (j (car idx)))
                  (:instance cd3-commitment-generators-facts (api-id *mm-api-id*)))))))

(local
 (defthm pm-accepted-encoding
   (let* ((setup (pm-pseudonym-setup (a7-cv-attribute view) params))
          (pr (pm-parse-proof proof (nth 2 setup)))
          (output (pm-verify ec view params proof own-id)))
     (implies (and (not (mm-failp output))
                   (mm-octetsp proof))
              (equal output (mm-point-to-octets-e1 (nth 1 pr)))))
   :rule-classes nil
   :hints (("Goal" :use (pm-1-setup-shape
                         (:instance pm-6-encode-parse (x proof)
                                    (k (nth 2 (pm-pseudonym-setup (a7-cv-attribute view) params)))))
            :in-theory (e/d (pm-verify mm-failp) (mm-octetsp))))))

;; PM-4 on the verifier's parsed tuples, with the openings from CD-10.
(local
 (defthm pm-view-opening-agreement
   (let* ((setup (pm-pseudonym-setup (a7-cv-attribute view) params))
          (k (nth 2 setup))
          (op (nth 3 setup))
          (z (nth 4 setup))
          (gens (mm-commitment-generators *mm-api-id*))
          (y0 (nth 0 gens))
          (y1 (nth 1 gens))
          (ds (a7-cv-commitments view))
          (pr (pm-parse-proof proof k))
          (pr2 (pm-parse-proof proof2 k)))
     (implies (and (pm-proof-pair-p view params proof proof2)
                   (mm-in-g1 ds)
                   (true-listp ms-bbs) (true-listp ss-bbs)
                   (mm-valid-scalars ms-bbs) (mm-valid-scalars ss-bbs)
                   (pm-commitments-match-p ds ms-bbs ss-bbs y0 y1))
              (or (equal (mm-g1-mul y1 (pm-opening-dlog pr pr2 ms-bbs ss-bbs)) y0)
                  (and (equal (pm-pair-extracted-seeds pr pr2) ms-bbs)
                       (equal (pm-polynomial-point op z ms-bbs) (nth 1 pr))))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance pm-1-setup-shape (attribute (a7-cv-attribute view)))
                  (:instance pm-6-encode-parse
                             (x proof) (k (nth 2 (pm-pseudonym-setup (a7-cv-attribute view) params))))
                  (:instance pm-6-encode-parse
                             (x proof2) (k (nth 2 (pm-pseudonym-setup (a7-cv-attribute view) params))))
                  (:instance cd3-commitment-generators-facts (api-id *mm-api-id*))
                  (:instance pm-4-opening-agreement
                             (y0 (nth 0 (mm-commitment-generators *mm-api-id*)))
                             (y1 (nth 1 (mm-commitment-generators *mm-api-id*)))
                             (ds (a7-cv-commitments view))
                             (op (nth 3 (pm-pseudonym-setup (a7-cv-attribute view) params)))
                             (z (nth 4 (pm-pseudonym-setup (a7-cv-attribute view) params)))
                             (nym (nth 1 (pm-parse-proof proof
                                        (nth 2 (pm-pseudonym-setup (a7-cv-attribute view) params)))))
                             (c (nth 2 (pm-parse-proof proof
                                        (nth 2 (pm-pseudonym-setup (a7-cv-attribute view) params)))))
                             (c2 (nth 2 (pm-parse-proof proof2
                                         (nth 2 (pm-pseudonym-setup (a7-cv-attribute view) params)))))
                             (zm (nth 3 (pm-parse-proof proof
                                         (nth 2 (pm-pseudonym-setup (a7-cv-attribute view) params)))))
                             (zm2 (nth 3 (pm-parse-proof proof2
                                          (nth 2 (pm-pseudonym-setup (a7-cv-attribute view) params)))))
                             (zs (nth 4 (pm-parse-proof proof
                                         (nth 2 (pm-pseudonym-setup (a7-cv-attribute view) params)))))
                             (zs2 (nth 4 (pm-parse-proof proof2
                                          (nth 2 (pm-pseudonym-setup (a7-cv-attribute view) params)))))))
            :in-theory (e/d (pm-proof-pair-p pm-first-message pm-opening-dlog
                             pm-pair-extracted-seeds pm-tuple-p pm-nym-point-p
                             mm-canonical-scalar)
                            (mm-octetsp))))))

(local
 (in-theory (disable pm-proof-pair-p pm-bbs-pair-p pm-first-message
                     pm-extracted-bbs-messages pm-pair-extracted-seeds pm-opening-dlog
                     ev-at-positions mm-select)))

(local
 (defthm pm-top-core
   (let* ((setup (pm-pseudonym-setup (a7-cv-attribute view) params))
          (k (nth 2 setup))
          (op (nth 3 setup))
          (z (nth 4 setup))
          (gens (mm-commitment-generators *mm-api-id*))
          (pr (pm-parse-proof pp k))
          (pr2 (pm-parse-proof pp2 k))
          (mf (pm-extracted-bbs-messages proof proof2 values types states))
          (ms-bbs (mm-select mf idx))
          (ss-bbs (ev-at-positions idx c-idx (cd10-extract-s (octets-to-proof proof)
                                                           (octets-to-proof proof2)))))
     (implies (and (pm-bbs-pair-p pk proof proof2 header ph values cms types states)
                   (pm-proof-pair-p view params pp pp2)
                   (equal (cadr (mm-disclosure-indexes states (len states))) c-idx)
                   (subsetp-equal idx c-idx)
                   (equal (a7-cv-commitments view) (ev-at-positions idx c-idx cms)))
              (and (cd10-alternatives pk proof proof2 header values types states
                                      (dlog2 (mm-octets-to-pubkey pk)))
                   (or (equal (mm-g1-mul (nth 1 gens) (pm-opening-dlog pr pr2 ms-bbs ss-bbs))
                              (nth 0 gens))
                       (and (equal (pm-pair-extracted-seeds pr pr2) ms-bbs)
                            (equal (pm-polynomial-point op z ms-bbs) (nth 1 pr)))))))
   :rule-classes nil
   :hints (("Goal"
            :use (dt-bbs-alternatives pm-bbs-view-openings
                  (:instance pm-view-opening-agreement
                             (proof pp) (proof2 pp2)
                             (ms-bbs (mm-select (pm-extracted-bbs-messages proof proof2 values types states)
                                                idx))
                             (ss-bbs (ev-at-positions idx c-idx
                                      (cd10-extract-s (octets-to-proof proof) (octets-to-proof proof2))))))
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(pm-bbs-pair-p pm-proof-pair-p))))))

(local
 (defthm pm-top-statements-views
   (implies (not (mm-failp (a7-verifier-statements issuers request parsed)))
            (equal (nth 1 (a7-verifier-statements issuers request parsed))
                   (a7-verifier-views (a7-req-plugins request) issuers (nth 0 parsed) request)))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (a7-verifier-statements mm-failp)
                                   (a7-verifier-cstmts a7-request-context a7-envelope-statement
                                    ev-env-is-tr ev-request-context-is-tr))))))

(local
 (defthm pm-top-entry-schema-valid
   (let* ((pes (a7-req-plugins request))
          (pe (nth p pes))
          (k (a7-pe-credential pe)))
     (implies (and (equal (a7-validate-request request issuers) :valid)
                   (natp p) (< p (len pes)))
              (a7-valid-schema (a7-ip-schema (nth k issuers)))))
   :rule-classes nil
   :hints (("Goal"
            :use (ev-validate-facts ev-valid-schemas-of-validate-request
                  (:instance ev-member-nth (l (a7-req-plugins request)))
                  (:instance ev-entry-names-of-member (pe (nth p (a7-req-plugins request)))
                             (pes (a7-req-plugins request)))
                  (:instance ev-plugins-ok-names (pes (a7-req-plugins request)) (prev nil)
                             (k (a7-pe-credential (nth p (a7-req-plugins request))))
                             (name (a7-pe-attribute (nth p (a7-req-plugins request)))))
                  (:instance ev-valid-schemas-nth-any
                             (k (a7-pe-credential (nth p (a7-req-plugins request))))))
            :in-theory (theory 'minimal-theory)))))

(local
 (defthm pm-top-len-states-loop
   (implies (and (natp x) (natp l))
            (equal (len (a7-states-loop x l c d)) (nfix (- l x))))))

(local
 (defthm pm-top-len-disclosure-states
   (equal (len (a7-disclosure-states request k schema))
          (len (a7-schema-message-types schema)))
   :hints (("Goal" :in-theory (e/d (a7-disclosure-states)
                                   (ev-message-indexes-offset-form))))))

(local
 (defthm pm-top-aligned-commitment-indexes
   (let* ((k (a7-pe-credential (nth p (a7-req-plugins request))))
          (schema (a7-ip-schema (nth k issuers)))
          (states (a7-disclosure-states request k schema)))
     (implies (and (equal (a7-validate-request request issuers) :valid)
                   (natp p) (< p (len (a7-req-plugins request))))
              (equal (cadr (mm-disclosure-indexes states (len states)))
                     (nth 0 (a7-message-indexes request k schema)))))
   :rule-classes nil
   :hints (("Goal" :use (pm-top-entry-schema-valid
                         (:instance ev-3-indexes-are-disclosure-indexes
                                    (schema (a7-ip-schema
                                             (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                                  issuers)))
                                    (k (a7-pe-credential (nth p (a7-req-plugins request))))))
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(pm-top-len-disclosure-states car-cons cdr-cons (:e nth)))))))

(local
 (defthm pm-top-wire-view
   (let* ((pe (nth p (a7-req-plugins request)))
          (k (a7-pe-credential pe))
          (schema (a7-ip-schema (nth k issuers)))
          (found (a7-find-attribute schema (a7-pe-attribute pe)))
          (idx (a7-found-idx found))
          (c-idx (nth 0 (a7-message-indexes request k schema)))
          (st (a7-verifier-statements issuers request parsed))
          (view (nth p (nth 1 st)))
          (cms (a7-pc-commitments (nth k (nth 0 parsed)))))
     (implies (and (equal (a7-validate-request request issuers) :valid)
                   (not (mm-failp st))
                   (natp p) (< p (len (a7-req-plugins request))))
              (and (equal (a7-cv-indexes view) idx)
                   (equal (a7-cv-attribute view) (a7-found-attr found))
                   (equal (a7-cv-commitments view) (ev-at-positions idx c-idx cms))
                   (subsetp-equal idx c-idx))))
   :rule-classes nil
   :hints (("Goal" :use (pm-top-statements-views
                         (:instance ev-3-plugin-view (pcs (nth 0 parsed))))
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(ev-accessors-of-lists))))))

(local
 (defthm pm-top-verified-view
   (let* ((setup (pm-pseudonym-setup (a7-cv-attribute view) params))
          (k (nth 2 setup))
          (gens (mm-commitment-generators *mm-api-id*))
          (pr (pm-parse-proof pp k))
          (pr2 (pm-parse-proof pp2 k))
          (mf (pm-extracted-bbs-messages proof proof2 values types states))
          (ms-bbs (mm-select mf idx))
          (ss-bbs (ev-at-positions idx c-idx (cd10-extract-s (octets-to-proof proof)
                                                           (octets-to-proof proof2)))))
     (implies (and (not (mm-failp (pm-verify ec view params pp own-id)))
                   (pm-bbs-pair-p pk proof proof2 header ph values cms types states)
                   (pm-proof-pair-p view params pp pp2)
                   (equal (cadr (mm-disclosure-indexes states (len states))) c-idx)
                   (subsetp-equal idx c-idx)
                   (equal (a7-cv-commitments view) (ev-at-positions idx c-idx cms)))
              (and (cd10-alternatives pk proof proof2 header values types states
                                      (dlog2 (mm-octets-to-pubkey pk)))
                   (or (equal (mm-g1-mul (nth 1 gens) (pm-opening-dlog pr pr2 ms-bbs ss-bbs))
                              (nth 0 gens))
                       (and (equal (pm-pair-extracted-seeds pr pr2) ms-bbs)
                            (equal (pm-verify ec view params pp own-id)
                                   (mm-point-to-octets-e1
                                    (pm-polynomial-point (nth 3 setup) (nth 4 setup) ms-bbs))))))))
   :rule-classes nil
   :hints (("Goal" :use (pm-top-core (:instance pm-accepted-encoding (proof pp)))
            :in-theory (union-theories (theory 'minimal-theory) '(pm-proof-pair-p))))))

(defmacro pm-top-with-entry (&rest forms)
  `(let* ((parsed (a7-parse-presentation presentation issuers request))
          (st (a7-verifier-statements issuers request parsed))
          (pe (nth p (a7-req-plugins request)))
          (view (nth p (nth 1 st)))
          (ec (a7-env-context (a7-req-nonce request) (nth 0 st) p))
          (params (a7-pe-params pe))
          (k (a7-pe-credential pe))
          (ip (nth k issuers))
          (schema (a7-ip-schema ip))
          (pc (nth k (nth 0 parsed)))
          (pk (a7-ip-pk ip))
          (header (a7-credential-header ip))
          (ph (a7-presentation-header request))
          (values (a7-pc-disclosed pc))
          (cms (a7-pc-commitments pc))
          (types (a7-schema-message-types schema))
          (states (a7-disclosure-states request k schema))
          (bbs (a7-pc-bbs-proof pc))
          (pp (nth p (nth 1 parsed))))
     (declare (ignorable parsed st pe view ec params k ip schema pc pk header ph values cms
                         types states bbs pp))
     ,@forms))

;; The joint-extraction premise is on the concrete presentation's own statements.
(defun pm-transcript-pairs-p (issuers request presentation p bbs2 pp2)
  (pm-top-with-entry
   (and (pm-bbs-pair-p pk bbs bbs2 header ph values cms types states)
        (pm-proof-pair-p view params pp pp2))))

(defthm pm-top
  (pm-top-with-entry
   (let* ((answer (pm-verify-presentation registry issuers request presentation own-id))
          (found (a7-find-attribute schema (a7-pe-attribute pe)))
          (idx (a7-found-idx found))
          (c-idx (nth 0 (a7-message-indexes request k schema)))
          (setup (pm-pseudonym-setup (a7-cv-attribute view) params))
          (seed-count (nth 2 setup))
          (gens (mm-commitment-generators *mm-api-id*))
          (mf (pm-extracted-bbs-messages bbs bbs2 values types states))
          (ms-bbs (mm-select mf idx))
          (ss-bbs (ev-at-positions idx c-idx (cd10-extract-s (octets-to-proof bbs)
                                                           (octets-to-proof bbs2))))
          (pr (pm-parse-proof pp seed-count))
          (pr2 (pm-parse-proof pp2 seed-count)))
     (implies (and (not (mm-failp answer))
                   (natp p) (< p (len (a7-req-plugins request)))
                   (equal (a7-pe-plugin-id pe) *pm-plugin-id*)
                   (pm-transcript-pairs-p issuers request presentation p bbs2 pp2))
              (and (equal (a7-cv-indexes view) idx)
                   (cd10-alternatives pk bbs bbs2 header values types states
                                      (dlog2 (mm-octets-to-pubkey pk)))
                   (or (equal (mm-g1-mul (nth 1 gens) (pm-opening-dlog pr pr2 ms-bbs ss-bbs))
                              (nth 0 gens))
                       (and (equal (pm-pair-extracted-seeds pr pr2) ms-bbs)
                            (equal (nth p (nth 1 answer))
                                   (mm-point-to-octets-e1
                                    (pm-polynomial-point (nth 3 setup) (nth 4 setup) ms-bbs)))))))))
  :rule-classes nil
  :hints (("Goal"
           :use (pm-presentation-acceptance pm-presentation-pseudonym-output
                 pm-top-aligned-commitment-indexes
                 (:instance pm-top-wire-view
                            (parsed (a7-parse-presentation presentation issuers request)))
                 (:instance pm-top-verified-view
                            (pk (a7-ip-pk (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                              issuers)))
                            (proof (a7-pc-bbs-proof
                                    (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                         (nth 0 (a7-parse-presentation presentation issuers request)))))
                            (proof2 bbs2)
                            (header (a7-credential-header
                                     (nth (a7-pe-credential (nth p (a7-req-plugins request))) issuers)))
                            (ph (a7-presentation-header request))
                            (values (a7-pc-disclosed
                                     (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                          (nth 0 (a7-parse-presentation presentation issuers request)))))
                            (cms (a7-pc-commitments
                                  (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                       (nth 0 (a7-parse-presentation presentation issuers request)))))
                            (types (a7-schema-message-types
                                    (a7-ip-schema
                                     (nth (a7-pe-credential (nth p (a7-req-plugins request))) issuers))))
                            (states (a7-disclosure-states
                                     request (a7-pe-credential (nth p (a7-req-plugins request)))
                                     (a7-ip-schema
                                      (nth (a7-pe-credential (nth p (a7-req-plugins request))) issuers))))
                            (view (nth p (nth 1 (a7-verifier-statements
                                                issuers request
                                                (a7-parse-presentation presentation issuers request)))))
                            (ec (a7-env-context (a7-req-nonce request)
                                                (nth 0 (a7-verifier-statements
                                                        issuers request
                                                        (a7-parse-presentation presentation issuers request)))
                                                p))
                            (params (a7-pe-params (nth p (a7-req-plugins request))))
                            (pp (nth p (nth 1 (a7-parse-presentation presentation issuers request))))
                            (idx (a7-found-idx
                                  (a7-find-attribute
                                   (a7-ip-schema
                                    (nth (a7-pe-credential (nth p (a7-req-plugins request))) issuers))
                                   (a7-pe-attribute (nth p (a7-req-plugins request))))))
                            (c-idx (nth 0 (a7-message-indexes
                                           request (a7-pe-credential (nth p (a7-req-plugins request)))
                                           (a7-ip-schema
                                            (nth (a7-pe-credential (nth p (a7-req-plugins request))) issuers)))))))
           :in-theory (union-theories (theory 'minimal-theory) '(pm-transcript-pairs-p)))))
