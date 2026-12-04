; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

(in-package "ETSI-CD")
(include-book "socket-public-envelope-rows")

(local
 (defthm ep-public-credentials-have-valid-schemas
   (implies (and (ep-public-credentials-ok sha credentials issuers)
                 (equal (len credentials) (len issuers)))
            (a7-valid-schemas issuers))
   :hints (("Goal" :induct (ep-public-credentials-ok sha credentials issuers)
            :in-theory (union-theories (theory 'ground-zero)
                        '(ep-public-credentials-ok a7-valid-schemas len))))))

(local
 (defthm ep-public-valid-request-has-valid-schemas
   (implies (equal (ep-public-validate-request sha request issuers) :valid)
            (a7-valid-schemas issuers))
   :hints (("Goal" :use (:instance ep-public-credentials-have-valid-schemas
                                  (credentials (a7-req-credentials request)))
            :in-theory (union-theories (theory 'ground-zero) '(ep-public-validate-request))))))

(local
 (defthm ep-verifier-views-not-invalid
   (not (equal (a7-verifier-views entries issuers pcs request) :invalid))
   :hints (("Goal" :expand ((a7-verifier-views entries issuers pcs request))
            :in-theory (theory 'ground-zero)))))

;; The public digest validator has the same plugin-entry checks as the
;; ordinary request validator. The registered layout therefore follows
;; without comparing the public SHA reply with the built-in digest.
(defthm ep-public-validated-plugin-committed-indexes
  (let* ((entries (a7-req-plugins request))
         (entry (nth p entries))
         (k (a7-pe-credential entry))
         (name (a7-pe-attribute entry))
         (schema (a7-ip-schema (nth k issuers)))
         (found (a7-find-attribute schema name))
         (indexes (a7-found-idx found))
         (committed (nth 0 (a7-message-indexes request k schema))))
    (implies (and (equal (ep-public-validate-request sha request issuers) :valid)
                  (natp p) (< p (len entries)))
             (and (< k (len issuers))
                  (not (equal found :none))
                  (subsetp-equal indexes committed))))
  :rule-classes nil
  :hints
  (("Goal" :use
    (ep-public-valid-request-has-valid-schemas
     (:instance ev-member-nth (l (a7-req-plugins request)))
     (:instance ev-entry-names-of-member (pe (nth p (a7-req-plugins request))) (pes (a7-req-plugins request)))
     (:instance ev-plugins-ok-names (pes (a7-req-plugins request)) (prev nil)
                (k (a7-pe-credential (nth p (a7-req-plugins request))))
                (name (a7-pe-attribute (nth p (a7-req-plugins request)))))
     (:instance ev-valid-schemas-nth-any (k (a7-pe-credential (nth p (a7-req-plugins request)))))
     (:instance ev-entry-idx-subset-of-plugins-ok
                (k (a7-pe-credential (nth p (a7-req-plugins request))))
                (name (a7-pe-attribute (nth p (a7-req-plugins request))))))
    :in-theory (union-theories (theory 'ground-zero) '(ep-public-validate-request natp len)))))

;; In the full public-source event, this same selected index vector drives
;; the actual credential view and positions in the original commitment row.
(defthm ep-public-accepted-plugin-layout
  (let* ((parsed (a7-parse-presentation presentation issuers request))
         (pcs (nth 0 parsed))
         (entries (a7-req-plugins request))
         (entry (nth p entries))
         (k (a7-pe-credential entry))
         (pc (nth k pcs))
         (schema (a7-ip-schema (nth k issuers)))
         (found (a7-find-attribute schema (a7-pe-attribute entry)))
         (indexes (a7-found-idx found))
         (committed (nth 0 (a7-message-indexes request k schema)))
         (view (nth p (nth 1 (ep-public-verifier-statements sha issuers request parsed)))))
    (implies (and (ep-public-presentation-accepts sha shake registry issuers request presentation)
                  (natp p) (< p (len entries)))
             (and (< k (len issuers))
                  (not (equal found :none))
                  (subsetp-equal indexes committed)
                  (equal view (list k (a7-found-attr found) indexes
                                    (ev-at-positions indexes committed (a7-pc-commitments pc)))))))
  :rule-classes nil
  :hints
  (("Goal" :use
    (ep-public-validated-plugin-committed-indexes
     (:instance ev-nth-verifier-views (pes (a7-req-plugins request))
                (pcs (nth 0 (a7-parse-presentation presentation issuers request)))))
    :in-theory (union-theories (theory 'ground-zero)
                 '(ep-public-presentation-accepts ep-public-verifier-statements ev-view-of-entry
                   ep-verifier-views-not-invalid ev-view-commitments-when-subset mm-failp)))))
