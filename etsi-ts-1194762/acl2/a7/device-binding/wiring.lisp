; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; Device issuance uses the schema's signed message order. In the envelope
; verifier, EV-3 wires each of these positions to the parsed BBS commitment
; delivered to the device plugin, including the per-repetition selector
; of A.7.2.11.1.

(in-package "ETSI-CD")

(include-book "verifier")
(include-book "../socket/premises")

(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/sets" :dir :system))
(local (include-book "kestrel/arithmetic-light/floor" :dir :system))

(local
 (in-theory (disable a7-find-attribute a7-find-attribute-loop a7-index-range
                     a7-issue a7-handler-encode a7-scalars-ok mm-select
                     a7-valid-schema a7-validate-request a7-message-indexes
                     a7-verifier-views a7-verifier-statements a7-parse-presentation
                     a7-verify-bbs-proofs ep-verify-presentation ep-ecdsa-pop-check-request
                     ep-decode-params ep-valid-transfer-config-p ep-limbs-per-coordinate)))

(local
 (defthm ep-length-of-index-range
   (equal (len (a7-index-range o count)) (nfix count))
   :hints (("Goal" :in-theory (enable a7-index-range)))))

(local
 (defun ep-index-range-at-induction (o count j)
   (if (or (zp j) (zp count))
       o
     (ep-index-range-at-induction (1+ o) (1- count) (1- j)))))

(local
 (defthm ep-index-range-at
   (implies (and (acl2-numberp o) (natp j) (< j (nfix count)))
            (equal (nth j (a7-index-range o count)) (+ o j)))
   :hints (("Goal" :induct (ep-index-range-at-induction o count j)
            :in-theory (enable a7-index-range))
           ("Subgoal *1/1" :expand ((a7-index-range o count))))))

(local
 (defthm ep-first-of-index-range
   (implies (posp count)
            (equal (car (a7-index-range o count)) o))
   :hints (("Goal" :expand ((a7-index-range o count))))))

(local
 (defthm ep-find-attribute-loop-block
   (let* ((found (a7-find-attribute-loop attrs name a o))
          (attr (a7-found-attr found))
          (idx (a7-found-idx found)))
     (implies (and (acl2-numberp o) (not (eq found :none)))
              (and (equal (len idx) (nfix (a7-message-count attr)))
                   (implies (and (natp j) (< j (len idx)))
                            (equal (nth j idx) (+ (car idx) j))))))
   :hints (("Goal" :induct (a7-find-attribute-loop attrs name a o)
            :in-theory (e/d (a7-find-attribute-loop) (a7-message-count))))))

(defthm ep-schema-attribute-block
  (let* ((found (a7-find-attribute schema name))
         (attr (a7-found-attr found))
         (idx (a7-found-idx found)))
    (implies (not (eq found :none))
             (and (equal (len idx) (nfix (a7-message-count attr)))
                  (implies (and (natp j) (< j (len idx)))
                           (equal (nth j idx) (+ (car idx) j))))))
  :rule-classes nil
  :hints (("Goal" :use (:instance ep-find-attribute-loop-block
                         (attrs (a7-schema-attributes schema)) (a 0) (o 0))
           :in-theory (e/d (a7-find-attribute) (a7-message-count)))))

(local
 (defthm ep-select-is-nil
   (iff (mm-select messages idx) (consp idx))
   :hints (("Goal" :expand ((mm-select messages idx))))))

(local
 (defthm ep-len-zero-from-empty-selection
   (implies (not (mm-select messages idx))
            (equal (len idx) 0))
   :rule-classes nil
   :hints (("Goal" :use mm-len-of-select :in-theory (disable mm-len-of-select)))))

(defthm ep-issued-device-key-is-signed-block
  (let* ((credential (a7-issue handlers sk ip values))
         (schema (a7-ip-schema ip))
         (found (a7-find-attribute schema name))
         (attr (a7-found-attr found))
         (idx (a7-found-idx found))
         (spec (a7-scalars-spec attr))
         (input (nth (a7-found-pos found) values))
         (limbs (ep-issue-device-key spec input))
         (bits (a7-attr-bits attr))
         (q (ep-point-from-limbs limbs bits)))
    (implies (and (not (mm-failp credential))
                  (not (eq found :none))
                  (eq (a7-attr-kind attr) :scalars)
                  (equal (a7-attr-type-id attr) *ep-device-type-id*)
                  (posp (a7-attr-count attr)))
             (and (not (eq limbs :invalid))
                  (equal (mm-select (a7-cred-messages credential) idx) limbs)
                  (a7-scalars-ok limbs bits)
                  (ep-limb-bits-p bits)
                  (ep-limbs-p limbs bits)
                  (equal (len idx) (* 2 (ep-limbs-per-coordinate bits)))
                  (equal q (ep-p256-decompress (take 33 input)))
                  (ep-p256-point-p q)
                  (natp (car q)) (< (car q) *ep-p256-p*)
                  (natp (cadr q)) (< (cadr q) *ep-p256-p*))))
  :rule-classes nil
  :hints (("Goal"
           :use (sock-4-iss-link
                 (:instance ep-schema-attribute-block (schema (a7-ip-schema ip)) (j 0))
                 (:instance ep-len-zero-from-empty-selection
                            (messages (a7-cred-messages (a7-issue handlers sk ip values)))
                            (idx (a7-found-idx (a7-find-attribute (a7-ip-schema ip) name))))
                 (:instance ep-issue-device-key-shape
                            (spec (a7-scalars-spec
                                   (a7-found-attr (a7-find-attribute (a7-ip-schema ip) name))))
                            (input (nth (a7-found-pos
                                         (a7-find-attribute (a7-ip-schema ip) name)) values)))
                 (:instance ep-issue-device-key-canonical-point
                            (spec (a7-scalars-spec
                                   (a7-found-attr (a7-find-attribute (a7-ip-schema ip) name))))
                            (input (nth (a7-found-pos
                                         (a7-find-attribute (a7-ip-schema ip) name)) values))))
           :in-theory (enable a7-handler-encode))))

(local
 (defthm ep-verifier-statements-views
   (implies (not (mm-failp (a7-verifier-statements issuers request parsed)))
            (equal (nth 1 (a7-verifier-statements issuers request parsed))
                   (a7-verifier-views (a7-req-plugins request) issuers (nth 0 parsed) request)))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (a7-verifier-statements mm-failp)
                                   (a7-verifier-cstmts a7-request-context a7-envelope-statement
                                    ev-env-is-tr ev-request-context-is-tr))))))

(local
 (defthm ep-device-limb-count-is-natural
   (implies (ep-limb-bits-p bits)
            (equal (nfix (* 2 (ep-limbs-per-coordinate bits)))
                   (* 2 (ep-limbs-per-coordinate bits))))
   :hints (("Goal" :in-theory (enable ep-limbs-per-coordinate)))))

(local
 (defthm ep-view-tuple-fields
   (and (equal (a7-cv-attribute (list k attr idx commitments)) attr)
        (equal (a7-cv-indexes (list k attr idx commitments)) idx)
        (equal (a7-cv-commitments (list k attr idx commitments)) commitments))))

(defthm ep-device-presentation-view
  (let* ((answer (ep-verify-presentation registry issuers request presentation))
         (pes (a7-req-plugins request))
         (pe (nth p pes))
         (k (a7-pe-credential pe))
         (schema (a7-ip-schema (nth k issuers)))
         (found (a7-find-attribute schema (a7-pe-attribute pe)))
         (attr (a7-found-attr found))
         (idx (a7-found-idx found))
         (c-idx (nth 0 (a7-message-indexes request k schema)))
         (parsed (a7-parse-presentation presentation issuers request))
         (commitments (a7-pc-commitments (nth k (nth 0 parsed))))
         (view (nth p (nth 1 (a7-verifier-statements issuers request parsed))))
         (bits (ep-ecdsa-pop-check-request attr (a7-pe-params pe))))
    (implies (and (not (mm-failp answer))
                  (natp p) (< p (len pes))
                  (equal (a7-pe-plugin-id pe) *a7-plugin-id-device-binding*))
             (and (not (eq found :none))
                  (equal view (list k attr idx (ev-at-positions idx c-idx commitments)))
                  (subsetp-equal idx c-idx)
                  (not (eq bits :invalid))
                  (equal bits (a7-attr-bits attr))
                  (equal (len idx) (* 2 (ep-limbs-per-coordinate bits)))
                  (equal (len (a7-cv-commitments view)) (len idx)))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-presentation-acceptance ep-presentation-device-output
                 (:instance ep-verifier-statements-views
                            (parsed (a7-parse-presentation presentation issuers request)))
                 (:instance ev-3-plugin-view
                            (pcs (nth 0 (a7-parse-presentation presentation issuers request))))
                 (:instance ep-ecdsa-pop-check-request-shape
                            (attr (a7-found-attr
                                   (a7-find-attribute
                                    (a7-ip-schema
                                     (nth (a7-pe-credential (nth p (a7-req-plugins request))) issuers))
                                    (a7-pe-attribute (nth p (a7-req-plugins request))))))
                            (params (a7-pe-params (nth p (a7-req-plugins request)))))
                 (:instance ep-schema-attribute-block
                            (schema (a7-ip-schema
                                     (nth (a7-pe-credential (nth p (a7-req-plugins request))) issuers)))
                            (name (a7-pe-attribute (nth p (a7-req-plugins request)))) (j 0)))
           :in-theory (union-theories
                       (theory 'minimal-theory)
                       '(a7-message-count ep-view-tuple-fields ep-device-limb-count-is-natural)))))

(local
 (defthm ep-nth-view-commitment
   (implies (and (natp j) (< j (len idx)))
            (equal (nth j (ev-at-positions idx c-idx commitments))
                   (nth (cd7-position c-idx (nth j idx)) commitments)))
   :hints (("Goal" :induct (nth j idx)
            :in-theory (enable ev-at-positions)))))

(local
 (defthm ep-transfer-row-limb-bounds
   (implies (and (natp i) (posp reps) (natp n) (< i (* n reps)))
            (and (natp (floor i reps)) (< (floor i reps) n)))
   :rule-classes nil
   :hints (("Goal" :use ((:instance acl2::<-of-floor-arg1
                                   (acl2::i i) (acl2::j reps) (acl2::k n))
                        (:instance acl2::natp-of-floor (acl2::i i) (acl2::j reps)))
            :in-theory (union-theories (theory 'minimal-theory) '(natp posp))))))

(local
 (defthm ep-checked-repetition-count
   (implies (not (eq (ep-ecdsa-pop-check-request attr params) :invalid))
            (posp (nth 2 (ep-decode-params params))))
   :rule-classes nil
   :hints (("Goal" :use ep-ecdsa-pop-check-request-shape
            :in-theory (enable ep-valid-transfer-config-p)))))

(local
 (defthm ep-commitment-at-position
   (let* ((message-index (nth j idx))
          (b (cd7-position c-idx message-index)))
     (implies (and (subsetp-equal idx c-idx) (natp j) (< j (len idx)))
              (and (< b (len c-idx))
                   (equal (nth b c-idx) message-index)
                   (equal (nth j (ev-at-positions idx c-idx commitments))
                          (nth b commitments)))))
   :rule-classes nil
   :hints (("Goal" :use ((:instance ev-member-nth (p j) (l idx)))
            :in-theory (disable cd7-position ev-at-positions)))))

(defthm ep-device-presentation-coordinate-wiring
  (let* ((answer (ep-verify-presentation registry issuers request presentation))
         (pes (a7-req-plugins request))
         (pe (nth p pes))
         (k (a7-pe-credential pe))
         (schema (a7-ip-schema (nth k issuers)))
         (c-idx (nth 0 (a7-message-indexes request k schema)))
         (parsed (a7-parse-presentation presentation issuers request))
         (commitments (a7-pc-commitments (nth k (nth 0 parsed))))
         (view (nth p (nth 1 (a7-verifier-statements issuers request parsed))))
         (idx (a7-cv-indexes view))
         (message-index (nth j idx))
         (b (cd7-position c-idx message-index)))
    (implies (and (not (mm-failp answer))
                  (natp p) (< p (len pes))
                  (equal (a7-pe-plugin-id pe) *a7-plugin-id-device-binding*)
                  (natp j) (< j (len idx)))
             (and (equal message-index (+ (car idx) j))
                  (< b (len c-idx))
                  (equal (nth b c-idx) message-index)
                  (equal (nth j (a7-cv-commitments view)) (nth b commitments)))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-device-presentation-view
                 (:instance ep-schema-attribute-block
                            (schema (a7-ip-schema
                                     (nth (a7-pe-credential (nth p (a7-req-plugins request))) issuers)))
                            (name (a7-pe-attribute (nth p (a7-req-plugins request)))))
                 (:instance ep-commitment-at-position
                            (idx (a7-found-idx
                                  (a7-find-attribute
                                   (a7-ip-schema
                                    (nth (a7-pe-credential (nth p (a7-req-plugins request))) issuers))
                                   (a7-pe-attribute (nth p (a7-req-plugins request))))))
                            (c-idx (nth 0 (a7-message-indexes
                                          request (a7-pe-credential (nth p (a7-req-plugins request)))
                                          (a7-ip-schema
                                           (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                                issuers)))))
                            (commitments (a7-pc-commitments
                                          (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                               (nth 0 (a7-parse-presentation
                                                       presentation issuers request)))))))
           :in-theory (union-theories
                       (theory 'minimal-theory)
                       '(ep-view-tuple-fields)))))

;; Transfer repeats each limb consecutively. Its i-th row reads the core's
;; commitment at position(c_idx, idx[floor(i / reps)]).
(defthm ep-device-presentation-transfer-wiring
  (let* ((answer (ep-verify-presentation registry issuers request presentation))
         (pes (a7-req-plugins request))
         (pe (nth p pes))
         (k (a7-pe-credential pe))
         (schema (a7-ip-schema (nth k issuers)))
         (c-idx (nth 0 (a7-message-indexes request k schema)))
         (parsed (a7-parse-presentation presentation issuers request))
         (commitments (a7-pc-commitments (nth k (nth 0 parsed))))
         (view (nth p (nth 1 (a7-verifier-statements issuers request parsed))))
         (idx (a7-cv-indexes view))
         (params (a7-pe-params pe))
         (reps (nth 2 (ep-decode-params params)))
         (j (floor i reps))
         (t-index (nth j idx))
         (b (cd7-position c-idx t-index)))
    (implies (and (not (mm-failp answer))
                  (natp p) (< p (len pes))
                  (equal (a7-pe-plugin-id pe) *a7-plugin-id-device-binding*)
                  (natp i) (< i (* (len idx) reps)))
             (and (natp j) (< j (len idx))
                  (equal t-index (+ (car idx) j))
                  (< b (len c-idx))
                  (equal (nth b c-idx) t-index)
                  (equal (nth j (a7-cv-commitments view)) (nth b commitments)))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-device-presentation-view
                 (:instance ep-device-presentation-coordinate-wiring
                            (j (floor i (nth 2 (ep-decode-params
                                               (a7-pe-params (nth p (a7-req-plugins request))))))))
                 (:instance ep-checked-repetition-count
                            (attr (a7-found-attr
                                   (a7-find-attribute
                                    (a7-ip-schema
                                     (nth (a7-pe-credential (nth p (a7-req-plugins request))) issuers))
                                    (a7-pe-attribute (nth p (a7-req-plugins request))))))
                            (params (a7-pe-params (nth p (a7-req-plugins request)))))
                 (:instance ep-transfer-row-limb-bounds
                            (reps (nth 2 (ep-decode-params
                                          (a7-pe-params (nth p (a7-req-plugins request))))))
                            (n (len (a7-cv-indexes
                                     (nth p (nth 1 (a7-verifier-statements
                                                    issuers request
                                                    (a7-parse-presentation
                                                     presentation issuers request)))))))))
           :in-theory (union-theories
                       (theory 'minimal-theory)
                       '(ep-view-tuple-fields natp (:type-prescription len))))))
