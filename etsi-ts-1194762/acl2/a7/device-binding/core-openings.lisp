; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; CD-10 openings of the BBS commitments delivered to the device plugin.
; The two core transcripts are an explicit special-soundness hypothesis.

(in-package "ETSI-CD")

(include-book "wiring")
(include-book "../../cd10/extraction")

(local
 (in-theory (disable a7-find-attribute a7-validate-request a7-message-indexes
                     a7-verifier-views a7-verifier-statements a7-parse-presentation
                     a7-verify-bbs-proofs ep-verify-presentation a7-disclosure-states
                     a7-schema-message-types mm-disclosure-indexes
                     cd10-checks-and-pairing cd10-init-res octets-to-proof)))

(defun ep-device-bbs-pair-p (ip request k pc second-proof)
  (let* ((schema (a7-ip-schema ip))
         (pk (a7-ip-pk ip))
         (header (a7-credential-header ip))
         (ph (a7-presentation-header request))
         (disclosed (a7-pc-disclosed pc))
         (commitments (a7-pc-commitments pc))
         (types (a7-schema-message-types schema))
         (states (a7-disclosure-states request k schema))
         (proof (a7-pc-bbs-proof pc)))
    (and (cd10-checks-and-pairing pk proof header ph disclosed commitments types states)
         (cd10-checks-and-pairing pk second-proof header ph disclosed commitments types states)
         (equal (cd10-init-res pk proof header disclosed types states)
                (cd10-init-res pk second-proof header disclosed types states))
         (not (equal (nth 10 (octets-to-proof proof))
                     (nth 10 (octets-to-proof second-proof)))))))

(defun ep-device-bbs-extracted-scalars (ip request k pc second-proof)
  (let* ((schema (a7-ip-schema ip))
         (states (a7-disclosure-states request k schema))
         (l (len states))
         (d-idx (car (mm-disclosure-indexes states l)))
         (types (a7-schema-message-types schema))
         (ds (mm-messages-to-scalars (a7-pc-disclosed pc) (mm-select types d-idx) *mm-api-id*))
         (pr (octets-to-proof (a7-pc-bbs-proof pc)))
         (pr2 (octets-to-proof second-proof)))
    (cd10-full-scalars ds d-idx (cd10-extract-m pr pr2) l)))

(local
 (defthm ep-entry-schema-valid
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
 (defthm ep-len-states-loop
   (implies (and (natp x) (natp l))
            (equal (len (a7-states-loop x l c d)) (nfix (- l x))))))

(local
 (defthm ep-len-disclosure-states
   (equal (len (a7-disclosure-states request k schema))
          (len (a7-schema-message-types schema)))
   :hints (("Goal" :in-theory (e/d (a7-disclosure-states)
                                   (ev-message-indexes-offset-form))))))

(defthm ep-device-bbs-indexes-aligned
  (let* ((k (a7-pe-credential (nth p (a7-req-plugins request))))
         (schema (a7-ip-schema (nth k issuers)))
         (states (a7-disclosure-states request k schema)))
    (implies (and (equal (a7-validate-request request issuers) :valid)
                  (natp p) (< p (len (a7-req-plugins request))))
             (equal (cadr (mm-disclosure-indexes states (len states)))
                    (nth 0 (a7-message-indexes request k schema)))))
  :rule-classes nil
  :hints (("Goal" :use (ep-entry-schema-valid
                        (:instance ev-3-indexes-are-disclosure-indexes
                                   (schema (a7-ip-schema
                                            (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                                 issuers)))
                                   (k (a7-pe-credential (nth p (a7-req-plugins request))))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(ep-len-disclosure-states car-cons cdr-cons (:e nth))))))

(local
 (defthm ep-device-bbs-opening
   (let* ((schema (a7-ip-schema ip))
          (states (a7-disclosure-states request k schema))
          (c-idx (cadr (mm-disclosure-indexes states (len states))))
          (gens (mm-commitment-generators *mm-api-id*))
          (m (nth (nth b c-idx) (ep-device-bbs-extracted-scalars ip request k pc second-proof)))
          (s (nth b (cd10-extract-s (octets-to-proof (a7-pc-bbs-proof pc))
                                   (octets-to-proof second-proof)))))
     (implies (and (ep-device-bbs-pair-p ip request k pc second-proof)
                   (natp b) (< b (len c-idx)))
              (equal (nth b (a7-pc-commitments pc))
                     (mm-g1-add (mm-g1-mul (nth 0 gens) m)
                                (mm-g1-mul (nth 1 gens) s)))))
   :rule-classes nil
   :hints (("Goal"
            :use (:instance cd10-commitments-open
                            (pk (a7-ip-pk ip))
                            (proof (a7-pc-bbs-proof pc))
                            (proof2 second-proof)
                            (header (a7-credential-header ip))
                            (ph (a7-presentation-header request))
                            (disclosed-messages (a7-pc-disclosed pc))
                            (commitments (a7-pc-commitments pc))
                            (message-types (a7-schema-message-types (a7-ip-schema ip)))
                            (message-disclosures (a7-disclosure-states request k (a7-ip-schema ip))))
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(ep-device-bbs-pair-p ep-device-bbs-extracted-scalars))))))

;; At each of the view's ordered limb positions, the opening comes from the
;; CD-10 extraction for the same BBS proof and commitment vector.
(defthm ep-device-presentation-limb-opening
  (let* ((answer (ep-verify-presentation registry issuers request presentation))
         (pes (a7-req-plugins request))
         (pe (nth p pes))
         (k (a7-pe-credential pe))
         (ip (nth k issuers))
         (schema (a7-ip-schema ip))
         (c-idx (nth 0 (a7-message-indexes request k schema)))
         (parsed (a7-parse-presentation presentation issuers request))
         (pc (nth k (nth 0 parsed)))
         (view (nth p (nth 1 (a7-verifier-statements issuers request parsed))))
         (idx (a7-cv-indexes view))
         (message-index (nth j idx))
         (b (cd7-position c-idx message-index))
         (gens (mm-commitment-generators *mm-api-id*))
         (m (nth message-index (ep-device-bbs-extracted-scalars ip request k pc second-proof)))
         (s (nth b (cd10-extract-s (octets-to-proof (a7-pc-bbs-proof pc))
                                  (octets-to-proof second-proof)))))
    (implies (and (not (mm-failp answer))
                  (natp p) (< p (len pes))
                  (equal (a7-pe-plugin-id pe) *a7-plugin-id-device-binding*)
                  (natp j) (< j (len idx))
                  (ep-device-bbs-pair-p ip request k pc second-proof))
             (equal (nth j (a7-cv-commitments view))
                    (mm-g1-add (mm-g1-mul (nth 0 gens) m)
                               (mm-g1-mul (nth 1 gens) s)))))
  :rule-classes nil
  :hints (("Goal"
           :use (ep-presentation-acceptance ep-device-bbs-indexes-aligned
                 ep-device-presentation-coordinate-wiring
                 (:instance ep-device-bbs-opening
                            (ip (nth (a7-pe-credential (nth p (a7-req-plugins request))) issuers))
                            (k (a7-pe-credential (nth p (a7-req-plugins request))))
                            (pc (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                     (nth 0 (a7-parse-presentation presentation issuers request))))
                            (b (cd7-position
                                (nth 0 (a7-message-indexes
                                        request (a7-pe-credential (nth p (a7-req-plugins request)))
                                        (a7-ip-schema
                                         (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                              issuers))))
                                (nth j (a7-cv-indexes
                                        (nth p (nth 1 (a7-verifier-statements
                                                       issuers request
                                                       (a7-parse-presentation
                                                        presentation issuers request))))))))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(natp (:type-prescription natp-of-cd7-position))))))
