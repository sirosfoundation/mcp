; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; DR-TOP: age and validity, end to end (Annex A clauses A.7.1.12, A.7.3.2, A.7.3.7),
; conditional on A3b, the named hypothesis a3b-transcript-pairs-p (../envelope/verifier.lisp):
; the pairs of transcripts that joint extraction of the Fiat-Shamir proofs of one presentation
; (open point b) of A.9.5) would provide.
;
; In words: "If the verifier accepts a presentation with a date-range entry, then, given
; the transcript pairs that joint extraction (open point b) of clause A.9.5) would provide,
; either the issuer signed a message vector whose date attribute holds a date in the requested
; range (assumption d) for "holds a date"), or one of the extracted values breaks assumption a)
; or b) of clause A.9.3."
;
; Theorems:
;  dr-top (a): verify_presentation(issuers, request, presentation) accepts (no hypothesis "every
;      schema is valid": verify_presentation runs validate_request, which checks it;
;      ev-valid-schemas-of-validate-request), "date-range/1" is in the registry, and p is a
;      plugin entry with plugin_id "date-range/1", credential k and params; (lo, hi) =
;      date_range_setup(view.attribute, params), j the message index of the entry's attribute
;      (EV-3'), b = position(c_idx, j), D = view.commitments[0]; A3b (a3b-transcript-pairs-p)
;      for two BBS proofs and two range proofs. Then, with x = dlog2(octets_to_pubkey(PK)), mf =
;      cd10-full-scalars(...), s_b and RP-4's extracted digits w:
;      (A) cd10-alternatives with x: (i) A* satisfies CoreVerify's equation on mf, (ii) e = -x
;          mod r, or (iii) P1 + Q_1 domain + sum H_i mf_i = Identity_G1;
;      (B) D = Y0 mf[j] + Y1 s_b, and lo <= mf[j] <= hi, or Y1 x_i = Y0 (rp-bit-dlog w), or
;          Y1 cd3-dlog(mf[j], s_b, lo + v, sum beta_i s_i) = Y0;
;  dr-top-calendar (C): if moreover mf is the scalar vector of the messages of a credential
;      that issue(handlers, SK, issuers[k], values) returned and values[pos] is an octet string
;      (pos the position of the attribute), then values[pos] is the ISO text of a real date d
;      with pack_date(d) = mf[j], and (B) reads: ge <= d (if ge is present) and d <= le (if le
;      is present) in calendar order, or one of the two logarithms;
;  dr-top-validity (b), A.7.3.7.6: two date-range entries p1 (attribute a_last, params
;      encode_date_params(t, NONE)) and p2 (a_first, encode_date_params(NONE, t)) of one
;      credential k (A.7.3.7.6 b) requires the same credential; it is the verifier's
;      obligation and no procedure checks it, so it is a hypothesis), t a date, one BBS pair and
;      two range pairs (A3b for both): (A), and pack_date(t) <= mf[j_last] and
;      mf[j_first] <= pack_date(t), or a logarithm of (B) for one of the two entries;
;  dr-top-validity-calendar: (b) with (C) for both attributes: first <= t <= last as calendar
;      dates, or a logarithm.
; Representation: (A)(ii) keeps CD-10's form e = -x mod r with x = dlog2(W) (W = BP2 x by
; curve-g2-cyclic, G-1's cyclic extension); dr-top-in-range, rp-4-bit-dlog and
; cd3-dlog-alternative are written out in the conclusions; j is the message index of the entry's
; attribute (car of find_attribute's idx, which EV-3' shows is the view's index). Type
; hypotheses (representation): (C) values[pos] is an octet string (A.7.1.5: values is a vector
; of octet strings; without it a non-integer "digit" makes date_from_iso accept a non-ISO
; input); (b) t is a grid date (the type of a bound of encode_date_params, A.7.3.7.3; without it
; encode_date_params(t, NONE) can equal that of another date). Assumptions: G-1 with its cyclic
; extension; A3b only as the named hypothesis; assumptions a), b) and c) of A.9.3 give the
; meaning of the alternatives.

(in-package "ETSI-CD")

(include-book "../envelope/views")
(include-book "../range/extraction")
(include-book "../../cd10/extraction")
(include-book "../../np/provenance")
(include-book "params")
(local (include-book "std/lists/nth" :dir :system))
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
                           a7-cv-credential a7-cv-attribute a7-cv-indexes a7-cv-commitments)))

;; =============================================================================================
;; What acceptance says
;; =============================================================================================

(local
 (defthm dt-check-entries-nth
   (implies (and (equal (a7-check-entries registry issuers pes) :valid)
                 (natp p) (< p (len pes)))
            (let* ((pe (nth p pes))
                   (found (a7-find-attribute (a7-ip-schema (nth (a7-pe-credential pe) issuers))
                                             (a7-pe-attribute pe))))
              (and (member-equal (a7-pe-plugin-id pe) registry)
                   (not (equal (a7-plugin-check-request (a7-pe-plugin-id pe)
                                                        (a7-found-attr found)
                                                        (a7-pe-params pe))
                               :invalid)))))
   :hints (("Goal" :induct (nth p pes)
            :in-theory (e/d (mm-failp) (a7-plugin-check-request a7-find-attribute))))))

(local
 (defthm dt-validate-values
   (or (equal (a7-validate-request request issuers) :valid)
       (equal (a7-validate-request request issuers) :invalid))
   :rule-classes nil))

(local
 (defthm dt-check-entries-values
   (or (equal (a7-check-entries registry issuers pes) :valid)
       (equal (a7-check-entries registry issuers pes) :invalid)
       (equal (a7-check-entries registry issuers pes) :abort))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable a7-plugin-check-request a7-find-attribute)))))

;; verify_presentation accepted: its checks passed, the parse and verifier_statements succeeded.
(local
 (defthm dt-accept-facts
   (let ((parsed (a7-parse-presentation presentation issuers request)))
     (implies (not (mm-failp (a7-verify-presentation registry issuers request presentation)))
              (and (equal (a7-validate-request request issuers) :valid)
                   (equal (a7-check-entries registry issuers (a7-req-plugins request)) :valid)
                   (not (equal parsed :invalid))
                   (not (mm-failp (a7-verifier-statements issuers request parsed))))))
   :rule-classes nil
   :hints (("Goal" :use (dt-validate-values
                         (:instance dt-check-entries-values (pes (a7-req-plugins request))))
            :in-theory (e/d (mm-failp a7-verifier-check-request)
                                   (a7-validate-request a7-check-entries a7-parse-presentation
                                    a7-presentation-header a7-verify-bbs-proofs
                                    a7-verifier-statements a7-verify-plugin-proofs))))))

;; The views of verifier_statements are its second result.
(local
 (defthm dt-statements-views
   (implies (not (mm-failp (a7-verifier-statements issuers request parsed)))
            (equal (nth 1 (a7-verifier-statements issuers request parsed))
                   (a7-verifier-views (a7-req-plugins request) issuers (nth 0 parsed) request)))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (mm-failp) (a7-verifier-cstmts a7-request-context
                                               a7-envelope-statement a7-verifier-views
                                               ev-env-is-tr ev-request-context-is-tr))))))

(local
 (defthm dt-len-states-loop
   (implies (and (natp x) (natp l))
            (equal (len (a7-states-loop x l c d)) (nfix (- l x))))))

(local
 (defthm dt-len-disclosure-states
   (equal (len (a7-disclosure-states request k schema))
          (len (a7-schema-message-types schema)))
   :hints (("Goal" :in-theory (e/d (a7-disclosure-states) (a7-message-indexes
                                                            ev-message-indexes-offset-form))))))

(local
 (defthm dt-true-listp-found-idx-loop
   (true-listp (a7-found-idx (a7-find-attribute-loop attrs name a o)))
   :hints (("Goal" :in-theory (enable a7-found-idx)))))

(local
 (defthm dt-true-listp-found-idx
   (true-listp (a7-found-idx (a7-find-attribute schema name)))
   :hints (("Goal" :in-theory (enable a7-find-attribute)))))

(local
 (defthm dt-setup-bits
   (implies (not (equal (dr-date-range-setup attr params) :invalid))
            (not (equal (dr-date-attribute-bits attr) :invalid)))
   :hints (("Goal" :in-theory (e/d (dr-date-range-setup) (dr-date-attribute-bits
                                                          dr-decode-date-params))))))

(local
 (defthm dt-list-of-car
   (implies (and (true-listp x) (equal (len x) 1))
            (equal (list (car x)) x))))

;; Rewrite forms of dt-statements-views and EV-3' (c).
(local
 (defthm dt-statements-views-rw
   (implies (not (mm-failp (a7-verifier-statements issuers request parsed)))
            (equal (nth 1 (a7-verifier-statements issuers request parsed))
                   (a7-verifier-views (a7-req-plugins request) issuers (nth 0 parsed) request)))
   :hints (("Goal" :use dt-statements-views))))

(local
 (defthm dt-nth-views-rw
   (let* ((pes (a7-req-plugins request))
          (pe (nth p pes))
          (k (a7-pe-credential pe))
          (schema (a7-ip-schema (nth k issuers)))
          (found (a7-find-attribute schema (a7-pe-attribute pe)))
          (idx (a7-found-idx found))
          (c-idx (nth 0 (a7-message-indexes request k schema))))
     (implies (and (equal (a7-validate-request request issuers) :valid)
                   (a7-valid-schemas issuers)
                   (natp p)
                   (< p (len pes)))
              (equal (nth p (a7-verifier-views pes issuers pcs request))
                     (list k (a7-found-attr found) idx
                           (ev-at-positions idx c-idx (a7-pc-commitments (nth k pcs)))))))
   :hints (("Goal" :use ev-3-plugin-view
            :in-theory (theory 'minimal-theory)))))

(local
 (defthm dt-member-car-of-subset
   (implies (and (subsetp-equal x y) (equal (len x) 1))
            (member-equal (car x) y))
   :rule-classes nil))

;; The schema of an entry's credential is valid.
(local
 (defthm dt-entry-schema-valid
   (implies (and (equal (a7-validate-request request issuers) :valid)
                 (a7-valid-schemas issuers)
                 (natp p) (< p (len (a7-req-plugins request))))
            (a7-valid-schema (a7-ip-schema (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                                issuers))))
   :rule-classes nil
   :hints (("Goal"
            :use (ev-validate-facts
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
 (defthm dt-car-at-positions
   (implies (equal (len idx) 1)
            (equal (car (ev-at-positions idx c-idx cms))
                   (nth (cd7-position c-idx (car idx)) cms)))))

;; The view of a date entry p: (k, attr, (j), (D)) with j in c_idx and D the commitment at
;; position(c_idx, j) of credential k's parsed commitments; date_range_setup accepts.
(local
 (defthm dt-view-structure
   (let* ((parsed (a7-parse-presentation presentation issuers request))
          (pe (nth p (a7-req-plugins request)))
          (k (a7-pe-credential pe))
          (schema (a7-ip-schema (nth k issuers)))
          (found (a7-find-attribute schema (a7-pe-attribute pe)))
          (c-idx (nth 0 (a7-message-indexes request k schema)))
          (cms (a7-pc-commitments (nth k (nth 0 parsed))))
          (view (nth p (nth 1 (a7-verifier-statements issuers request parsed))))
          (j (car (a7-found-idx found))))
     (implies (and (not (mm-failp (a7-verify-presentation registry issuers request
                                                          presentation)))
                   (a7-valid-schemas issuers)
                   (natp p) (< p (len (a7-req-plugins request)))
                   (equal (a7-pe-plugin-id pe) *dr-plugin-id*))
              (and (equal (a7-validate-request request issuers) :valid)
                   (a7-valid-schema schema)
                   (equal (a7-cv-attribute view) (a7-found-attr found))
                   (equal (a7-cv-indexes view) (a7-found-idx found))
                   (equal (a7-cv-indexes view) (list j))
                   (member-equal j c-idx)
                   (equal (nth 0 (a7-cv-commitments view)) (nth (cd7-position c-idx j) cms))
                   (not (equal (dr-date-range-setup (a7-cv-attribute view) (a7-pe-params pe))
                               :invalid)))))
   :rule-classes nil
   :hints (("Goal"
            :use (dt-accept-facts
                  dt-entry-schema-valid
                  (:instance dt-check-entries-nth (pes (a7-req-plugins request)))
                  (:instance dt-member-car-of-subset
                             (x (a7-found-idx
                                 (a7-find-attribute
                                  (a7-ip-schema (nth (a7-pe-credential
                                                      (nth p (a7-req-plugins request)))
                                                     issuers))
                                  (a7-pe-attribute (nth p (a7-req-plugins request))))))
                             (y (nth 0 (a7-message-indexes
                                        request
                                        (a7-pe-credential (nth p (a7-req-plugins request)))
                                        (a7-ip-schema
                                         (nth (a7-pe-credential
                                               (nth p (a7-req-plugins request)))
                                              issuers))))))
                  (:instance ev-3-plugin-view
                             (pcs (nth 0 (a7-parse-presentation presentation issuers request)))))
            :in-theory (e/d (a7-plugin-check-request dr-date-range-check-request
                                                     ev-accessors-of-lists)
                            (a7-verify-presentation a7-verifier-statements a7-verifier-views
                             a7-parse-presentation a7-validate-request a7-check-entries
                             a7-find-attribute a7-message-indexes ev-message-indexes-offset-form
                             a7-disclosure-states dr-date-range-setup a7-valid-schemas
                             dr-date-attribute-bits))))))

;; =============================================================================================
;; date_range_setup's bounds
;; =============================================================================================

(local
 (defthm dt-decode-bound-grid
   (implies (and (not (equal (mv-nth 0 (dr-decode-bound present rest)) :invalid))
                 (not (equal (mv-nth 0 (dr-decode-bound present rest)) :none)))
            (dr-grid-date-p (mv-nth 0 (dr-decode-bound present rest))))
   :hints (("Goal" :use (:instance dr-1-from-yyyymmdd-exact
                                   (n (mv-nth 0 (a7-read-u32 rest))))
            :in-theory (e/d (a7-read-u32 a7-read-uint)
                            (dr-date-from-yyyymmdd dr-grid-date-p a7-read))))))

(local
 (defthm dt-decode-params-bounds
   (let ((b (dr-decode-date-params params)))
     (implies (not (equal b :invalid))
              (and (or (equal (nth 0 b) :none) (dr-grid-date-p (nth 0 b)))
                   (or (equal (nth 1 b) :none) (dr-grid-date-p (nth 1 b))))))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d () (dr-decode-bound dr-grid-date-p a7-read-u8 a7-at-end))))))

(local
 (encapsulate
   ()
   (local (include-book "arithmetic-5/top" :dir :system))
   (defthm dt-expt-2-facts
     (implies (and (<= 0 b) (<= b 32))
              (and (integerp (expt 2 b))
                   (<= 1 (expt 2 b))
                   (<= (expt 2 b) (expt 2 32))))
     :rule-classes nil
     :hints (("Goal" :cases ((integerp b)))))))

;; lo and hi are naturals, lo < hi, hi < 2^32 < r.
(defthm dt-setup-range
  (let* ((setup (dr-date-range-setup attr params))
         (lo (nth 0 setup))
         (hi (nth 1 setup)))
    (implies (not (equal setup :invalid))
             (and (natp lo) (natp hi) (< lo hi) (< hi (expt 2 32)) (< hi *mm-r*))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance dt-decode-params-bounds)
                        (:instance dt-expt-2-facts (b (a7-spec-bits (a7-scalars-spec attr))))
                        (:instance dr-1-pack-range (x (nth 0 (dr-decode-date-params params))))
                        (:instance dr-1-pack-range (x (nth 1 (dr-decode-date-params params)))))
           :in-theory (e/d (dr-date-range-setup dr-date-attribute-bits)
                           (dr-decode-date-params dr-encode-date-params dr-grid-date-p
                                                  dr-pack-date-of a7-scalars-spec)))))

;; =============================================================================================
;; The BBS pair: CD-10 on credential k's ProofVerify inputs
;; =============================================================================================

;; What CD-10's hypotheses say about the indexes and the parsed proof.
(local
 (defthm dt-checks-facts
   (let* ((l (len states))
          (indexes (mm-disclosure-indexes states l))
          (pr (octets-to-proof proof)))
     (implies (cd10-checks-and-pairing pk proof header ph values cms types states)
              (and (cd7-verify-checks pk proof header ph values cms types states)
                   (not (equal indexes :invalid))
                   (not (equal (mm-octets-to-pubkey pk) :invalid))
                   (equal (len (nth 6 pr)) (- l (len (car indexes))))
                   (equal (nth 7 pr) (len (cadr indexes)))
                   (equal (nth 8 pr) cms))))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (cd10-checks-and-pairing cd7-verify-checks)
                                   (mm-disclosure-indexes octets-to-proof mm-octets-to-pubkey
                                    cd7-pairing-ok mm-messages-to-scalars mm-select
                                    mm-create-generators mm-commitment-generators))))))

(local
 (defthm dt-integerp-nth-of-integer-listp
   (implies (and (integer-listp x) (natp i) (< i (len x)))
            (integerp (nth i x)))))

(local
 (defthm dt-canonical-of-extract
   (implies (and (integer-listp xs) (integer-listp xs2) (equal (len xs2) (len xs))
                 (natp i) (< i (len xs)))
            (mm-canonical-scalar (nth i (cd10-extract-scalars xs xs2 c c2))))
   :hints (("Goal" :use ((:instance cd10-nth-of-extract-scalars (k i))
                         (:instance cd10-extract-scalar-range (x (nth i xs)) (x2 (nth i xs2))))
            :in-theory (e/d (mm-canonical-scalar)
                            (cd10-extract-scalar cd10-extract-scalars
                             cd10-nth-of-extract-scalars cd10-extract-scalar-range))))))

;; What CD-10's hypotheses give about the two parsed proofs and the indexes.
(defmacro dt-cd10-hyps ()
  '(and (cd10-checks-and-pairing pk proof header ph values cms types states)
        (cd10-checks-and-pairing pk proof2 header ph values cms types states)
        (equal (cd10-init-res pk proof header values types states)
               (cd10-init-res pk proof2 header values types states))))

(local
 (defthm dt-pair-facts
   (let* ((l (len states))
          (indexes (mm-disclosure-indexes states l))
          (pr (octets-to-proof proof))
          (pr2 (octets-to-proof proof2)))
     (implies (dt-cd10-hyps)
              (and (not (equal indexes :invalid))
                   (mm-valid-indexes-loop (car indexes) l)
                   (mm-valid-indexes-loop (cadr indexes) l)
                   (mm-disjoint (car indexes) (cadr indexes))
                   (not (equal (mm-octets-to-pubkey pk) :invalid))
                   (integer-listp (nth 6 pr)) (integer-listp (nth 6 pr2))
                   (integer-listp (nth 9 pr)) (integer-listp (nth 9 pr2))
                   (equal (len (nth 6 pr)) (- l (len (car indexes))))
                   (equal (len (nth 6 pr2)) (- l (len (car indexes))))
                   (equal (len (nth 9 pr)) (len (cadr indexes)))
                   (equal (len (nth 9 pr2)) (len (cadr indexes))))))
   :rule-classes nil
   :hints (("Goal"
            :use (dt-checks-facts
                  (:instance dt-checks-facts (proof proof2))
                  (:instance cd10-two-proofs
                             (disclosed-messages values) (commitments cms) (message-types types)
                             (message-disclosures states))
                  (:instance cd10-proof-tuple-facts (pr (octets-to-proof proof)))
                  (:instance cd10-proof-tuple-facts (pr (octets-to-proof proof2)))
                  (:instance mm-disclosure-indexes-valid (message-disclosures states)
                             (l (len states))))
            :in-theory (union-theories (theory 'minimal-theory) '(mm-valid-indexes))))))

;; (A): CD-10's alternatives with x = dlog2(W).
(defthm dt-bbs-alternatives
  (implies (and (dt-cd10-hyps)
                (not (equal (nth 10 (octets-to-proof proof)) (nth 10 (octets-to-proof proof2)))))
           (cd10-alternatives pk proof proof2 header values types states
                              (dlog2 (mm-octets-to-pubkey pk))))
  :rule-classes nil
  :hints (("Goal"
           :use (dt-pair-facts
                 (:instance cd10-extraction-alternatives
                            (disclosed-messages values) (commitments cms) (message-types types)
                            (message-disclosures states)
                            (x (dlog2 (mm-octets-to-pubkey pk))))
                 (:instance curve-g2-cyclic (w (mm-octets-to-pubkey pk)))
                 (:instance np9-octets-to-pubkey-facts)
                 (:instance curve-dlog2-range (w (mm-octets-to-pubkey pk))))
           :in-theory (union-theories (theory 'minimal-theory) '(natp)))))

;; The commitment at b = position(c_idx, j) opens to mf[j] and s_b.
(defthm dt-bbs-opening
  (let* ((l (len states))
         (indexes (mm-disclosure-indexes states l))
         (d-idx (car indexes))
         (ds (mm-messages-to-scalars values (mm-select types d-idx) *mm-api-id*))
         (pr (octets-to-proof proof))
         (pr2 (octets-to-proof proof2))
         (gens (mm-commitment-generators *mm-api-id*))
         (mf (cd10-full-scalars ds d-idx (cd10-extract-m pr pr2) l))
         (b (cd7-position c-idx j)))
    (implies (and (dt-cd10-hyps)
                  (not (equal (nth 10 pr) (nth 10 pr2)))
                  (equal (cadr indexes) c-idx)
                  (member-equal j c-idx))
             (equal (nth b cms)
                    (mm-g1-add (mm-g1-mul (nth 0 gens) (nth j mf))
                               (mm-g1-mul (nth 1 gens) (nth b (cd10-extract-s pr pr2)))))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance cd10-commitments-open
                            (disclosed-messages values) (commitments cms) (message-types types)
                            (message-disclosures states)
                            (b (cd7-position c-idx j)))
                 (:instance cd7-position-of-member (x j) (i c-idx)))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(natp-of-cd7-position (:t cd7-position) natp
                                        (:compound-recognizer acl2::natp-compound-recognizer))))))

;; s_b is a canonical scalar.
(defthm dt-bbs-s-canonical
  (let* ((l (len states))
         (indexes (mm-disclosure-indexes states l))
         (pr (octets-to-proof proof))
         (pr2 (octets-to-proof proof2)))
    (implies (and (dt-cd10-hyps)
                  (equal (cadr indexes) c-idx)
                  (member-equal j c-idx))
             (mm-canonical-scalar (nth (cd7-position c-idx j) (cd10-extract-s pr pr2)))))
  :rule-classes nil
  :hints (("Goal"
           :use (dt-pair-facts
                 (:instance cd7-position-of-member (x j) (i c-idx))
                 (:instance dt-canonical-of-extract
                            (xs (nth 9 (octets-to-proof proof)))
                            (xs2 (nth 9 (octets-to-proof proof2)))
                            (c (nth 10 (octets-to-proof proof)))
                            (c2 (nth 10 (octets-to-proof proof2)))
                            (i (cd7-position c-idx j))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(cd10-extract-s natp-of-cd7-position natp
                                        (:t cd7-position))))))

;; mf[j] is a canonical scalar: j is undisclosed, so mf[j] is an extracted m.
(defthm dt-bbs-m-canonical
  (let* ((l (len states))
         (indexes (mm-disclosure-indexes states l))
         (d-idx (car indexes))
         (ds (mm-messages-to-scalars values (mm-select types d-idx) *mm-api-id*))
         (pr (octets-to-proof proof))
         (pr2 (octets-to-proof proof2))
         (mf (cd10-full-scalars ds d-idx (cd10-extract-m pr pr2) l)))
    (implies (and (dt-cd10-hyps)
                  (equal (cadr indexes) c-idx)
                  (member-equal j c-idx))
             (mm-canonical-scalar (nth j mf))))
  :rule-classes nil
  :hints (("Goal"
           :use (dt-pair-facts
                 (:instance cd7-position-of-member (x j) (i c-idx))
                 (:instance mm-valid-indexes-loop-nth (idx c-idx) (l (len states))
                            (b (cd7-position c-idx j)))
                 (:instance cd10-not-member-when-disjoint
                            (d (car (mm-disclosure-indexes states (len states))))
                            (ci c-idx) (x j))
                 (:instance mm-complement-member
                            (i (car (mm-disclosure-indexes states (len states))))
                            (l (len states)) (y j))
                 (:instance cd7-position-of-member
                            (x j) (i (mm-complement (car (mm-disclosure-indexes states
                                                                                (len states)))
                                                    (len states))))
                 (:instance cd7-len-complement
                            (d (car (mm-disclosure-indexes states (len states))))
                            (l (len states)))
                 (:instance cd10-nth-of-full-scalars
                            (ds (mm-messages-to-scalars
                                 values
                                 (mm-select types (car (mm-disclosure-indexes states
                                                                              (len states))))
                                 *mm-api-id*))
                            (d-idx (car (mm-disclosure-indexes states (len states))))
                            (m (cd10-extract-m (octets-to-proof proof) (octets-to-proof proof2)))
                            (l (len states)) (y j))
                 (:instance dt-canonical-of-extract
                            (xs (nth 6 (octets-to-proof proof)))
                            (xs2 (nth 6 (octets-to-proof proof2)))
                            (c (nth 10 (octets-to-proof proof)))
                            (c2 (nth 10 (octets-to-proof proof2)))
                            (i (cd7-position (mm-complement
                                              (car (mm-disclosure-indexes states (len states)))
                                              (len states))
                                             j))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(cd10-extract-m natp-of-cd7-position natp
                                        (:t cd7-position) (:t len))))))

;; =============================================================================================
;; The range pair: RP-4 on entry p's statement
;; =============================================================================================

(defthm dt-range-part
  (let* ((gens (mm-commitment-generators *mm-api-id*))
         (y0 (nth 0 gens))
         (y1 (nth 1 gens))
         (n (- hi lo))
         (bs (rp-range-bases n))
         (kk (len bs))
         (t1 (rp-parse-proof rp1 kk))
         (t2 (rp-parse-proof rp2 kk))
         (w (rp-extract (nth 0 t1) (nth 0 t2) (nth 2 t1) (nth 2 t2)))
         (c-prime (mm-g1-sub d (mm-g1-mul y0 lo))))
    (implies (and (rp-checks-but-challenge c-prime n rp1)
                  (rp-checks-but-challenge c-prime n rp2)
                  (equal (nth 1 t1) (nth 1 t2))
                  (equal (rp-recompute-a (nth 1 t1) (nth 2 t1) (nth 0 t1) y0 y1)
                         (rp-recompute-a (nth 1 t2) (nth 2 t2) (nth 0 t2) y0 y1))
                  (equal (rp-recompute-b (nth 1 t1) (nth 2 t1) (nth 0 t1) y1)
                         (rp-recompute-b (nth 1 t2) (nth 2 t2) (nth 0 t2) y1))
                  (not (equal (nth 0 t1) (nth 0 t2)))
                  (natp lo) (natp hi) (< hi *mm-r*)
                  (equal d (mm-g1-add (mm-g1-mul y0 m) (mm-g1-mul y1 s)))
                  (mm-canonical-scalar m)
                  (mm-canonical-scalar s))
             (or (and (<= lo m) (<= m hi))
                 (equal (mm-g1-mul y1 (rp-bit-dlog w)) y0)
                 (equal (mm-g1-mul y1 (cd3-dlog m s (+ lo (rp-v w bs)) (rp-wsum-s w bs))) y0))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance rp-4-extraction
                            (c-prime (mm-g1-sub d (mm-g1-mul (nth 0 (mm-commitment-generators
                                                                     *mm-api-id*))
                                                             lo)))
                            (n (- hi lo)) (proof1 rp1) (proof2 rp2))
                 (:instance rp-4-no-wrap
                            (c-prime (mm-g1-sub d (mm-g1-mul (nth 0 (mm-commitment-generators
                                                                     *mm-api-id*))
                                                             lo)))
                            (n (- hi lo)) (proof1 rp1) (proof2 rp2) (s2 s)))
           :in-theory (disable rp-parse-proof rp-range-bases rp-extract rp-checks-but-challenge
                               rp-recompute-a rp-recompute-b rp-v rp-wsum-s rp-wsum-b
                               rp-bit-dlog cd3-dlog mm-commitment-generators rp-all-bits-p
                               rp-openings-p mm-canonical-scalar))))

;; =============================================================================================
;; DR-TOP (a)
;; =============================================================================================

;; c_idx is the commitment_indexes of disclosure_indexes(states, Length(states)) (EV-3' (b)).
(local
 (defthm dt-commitment-indexes
   (implies (a7-valid-schema schema)
            (let ((states (a7-disclosure-states request k schema)))
              (equal (cadr (mm-disclosure-indexes states (len states)))
                     (nth 0 (a7-message-indexes request k schema)))))
   :rule-classes nil
   :hints (("Goal" :use ev-3-indexes-are-disclosure-indexes
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(dt-len-disclosure-states car-cons cdr-cons))))))

;; The core of (a) on named values: the commitment D of the view is commitments[b], b =
;; position(c_idx, j), j in c_idx; the BBS pair passes CD-10's hypotheses and the range pair
;; RP-4's on C' = D - Y0 lo, n = hi - lo.
(local
 (defthm dt-core
   (let* ((l (len states))
          (indexes (mm-disclosure-indexes states l))
          (d-idx (car indexes))
          (ds (mm-messages-to-scalars values (mm-select types d-idx) *mm-api-id*))
          (pr1 (octets-to-proof bbs1))
          (pr2 (octets-to-proof bbs2))
          (mf (cd10-full-scalars ds d-idx (cd10-extract-m pr1 pr2) l))
          (b (cd7-position c-idx j))
          (s (nth b (cd10-extract-s pr1 pr2)))
          (m (nth j mf))
          (gens (mm-commitment-generators *mm-api-id*))
          (y0 (nth 0 gens))
          (y1 (nth 1 gens))
          (n (- hi lo))
          (bs (rp-range-bases n))
          (kk (len bs))
          (t1 (rp-parse-proof rp1 kk))
          (t2 (rp-parse-proof rp2 kk))
          (w (rp-extract (nth 0 t1) (nth 0 t2) (nth 2 t1) (nth 2 t2)))
          (c-prime (mm-g1-sub d (mm-g1-mul y0 lo))))
     (implies (and (cd10-checks-and-pairing pk bbs1 header ph values cms types states)
                   (cd10-checks-and-pairing pk bbs2 header ph values cms types states)
                   (equal (cd10-init-res pk bbs1 header values types states)
                          (cd10-init-res pk bbs2 header values types states))
                   (not (equal (nth 10 pr1) (nth 10 pr2)))
                   (equal (cadr indexes) c-idx)
                   (member-equal j c-idx)
                   (equal d (nth b cms))
                   (rp-checks-but-challenge c-prime n rp1)
                   (rp-checks-but-challenge c-prime n rp2)
                   (equal (nth 1 t1) (nth 1 t2))
                   (equal (rp-recompute-a (nth 1 t1) (nth 2 t1) (nth 0 t1) y0 y1)
                          (rp-recompute-a (nth 1 t2) (nth 2 t2) (nth 0 t2) y0 y1))
                   (equal (rp-recompute-b (nth 1 t1) (nth 2 t1) (nth 0 t1) y1)
                          (rp-recompute-b (nth 1 t2) (nth 2 t2) (nth 0 t2) y1))
                   (not (equal (nth 0 t1) (nth 0 t2)))
                   (natp lo) (natp hi) (< hi *mm-r*))
              (and (cd10-alternatives pk bbs1 bbs2 header values types states
                                      (dlog2 (mm-octets-to-pubkey pk)))
                   (equal d (mm-g1-add (mm-g1-mul y0 m) (mm-g1-mul y1 s)))
                   (or (and (<= lo m) (<= m hi))
                       (equal (mm-g1-mul y1 (rp-bit-dlog w)) y0)
                       (equal (mm-g1-mul y1 (cd3-dlog m s (+ lo (rp-v w bs)) (rp-wsum-s w bs)))
                              y0)))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance dt-bbs-alternatives (proof bbs1) (proof2 bbs2))
                  (:instance dt-bbs-opening (proof bbs1) (proof2 bbs2))
                  (:instance dt-bbs-s-canonical (proof bbs1) (proof2 bbs2))
                  (:instance dt-bbs-m-canonical (proof bbs1) (proof2 bbs2))
                  (:instance dt-range-part
                             (m (nth j (cd10-full-scalars
                                        (mm-messages-to-scalars
                                         values
                                         (mm-select types (car (mm-disclosure-indexes
                                                                states (len states))))
                                         *mm-api-id*)
                                        (car (mm-disclosure-indexes states (len states)))
                                        (cd10-extract-m (octets-to-proof bbs1)
                                                        (octets-to-proof bbs2))
                                        (len states))))
                             (s (nth (cd7-position c-idx j)
                                     (cd10-extract-s (octets-to-proof bbs1)
                                                     (octets-to-proof bbs2))))))
            :in-theory (theory 'minimal-theory)))))

;; DR-TOP (a).
(local
 (defthm dr-top-of-valid
   (let* ((parsed (a7-parse-presentation presentation issuers request))
          (pe (nth p (a7-req-plugins request)))
          (k (a7-pe-credential pe))
          (ip (nth k issuers))
          (schema (a7-ip-schema ip))
          (pc (nth k (nth 0 parsed)))
          ;; ProofVerify's inputs for credential k (those that the conclusion names)
          (pk (a7-ip-pk ip))
          (header (a7-credential-header ip))
          (values (a7-pc-disclosed pc))
          (types (a7-schema-message-types schema))
          (states (a7-disclosure-states request k schema))
          ;; DateRangeVerify's statement for entry p
          (view (nth p (nth 1 (a7-verifier-statements issuers request parsed))))
          (setup (dr-date-range-setup (a7-cv-attribute view) (a7-pe-params pe)))
          (lo (nth 0 setup))
          (hi (nth 1 setup))
          (d (nth 0 (a7-cv-commitments view)))
          (gens (mm-commitment-generators *mm-api-id*))
          (y0 (nth 0 gens))
          (y1 (nth 1 gens))
          ;; j: the message index of the entry's attribute (EV-3'); b = position(c_idx, j)
          (j (car (a7-found-idx (a7-find-attribute schema (a7-pe-attribute pe)))))
          (c-idx (nth 0 (a7-message-indexes request k schema)))
          (b (cd7-position c-idx j))
          ;; CD-10's extracted values: mf and s_b
          (l (len states))
          (d-idx (car (mm-disclosure-indexes states l)))
          (ds (mm-messages-to-scalars values (mm-select types d-idx) *mm-api-id*))
          (pr1 (octets-to-proof bbs1))
          (pr2 (octets-to-proof bbs2))
          (mf (cd10-full-scalars ds d-idx (cd10-extract-m pr1 pr2) l))
          (m (nth j mf))
          (s (nth b (cd10-extract-s pr1 pr2)))
          ;; RP-4's extracted digits
          (bs (rp-range-bases (- hi lo)))
          (t1 (rp-parse-proof rp1 (len bs)))
          (t2 (rp-parse-proof rp2 (len bs)))
          (w (rp-extract (nth 0 t1) (nth 0 t2) (nth 2 t1) (nth 2 t2))))
     (implies (and (a7-valid-schemas issuers)
                   (member-equal *dr-plugin-id* registry)
                   (not (mm-failp (a7-verify-presentation registry issuers request presentation)))
                   (natp p)
                   (< p (len (a7-req-plugins request)))
                   (equal (a7-pe-plugin-id pe) *dr-plugin-id*)
                   (a3b-transcript-pairs-p issuers request presentation p bbs1 bbs2 rp1 rp2))
              (and
               ;; (A) CD-10's conclusion with x = dlog2(octets_to_pubkey(PK))
               (cd10-alternatives pk bbs1 bbs2 header values types states
                                  (dlog2 (mm-octets-to-pubkey pk)))
               ;; (B) D opens to mf[j], and mf[j] is in [lo, hi] or a logarithm is exposed
               (equal d (mm-g1-add (mm-g1-mul y0 m) (mm-g1-mul y1 s)))
               (or (and (<= lo m) (<= m hi))
                   (equal (mm-g1-mul y1 (rp-bit-dlog w)) y0)
                   (equal (mm-g1-mul y1 (cd3-dlog m s (+ lo (rp-v w bs)) (rp-wsum-s w bs)))
                          y0)))))
   :rule-classes nil
   :hints (("Goal"
            :use (dt-view-structure
                  (:instance dt-commitment-indexes
                             (schema (a7-ip-schema
                                      (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                           issuers)))
                             (k (a7-pe-credential (nth p (a7-req-plugins request)))))
                  (:instance dt-setup-range
                             (attr (a7-cv-attribute
                                    (nth p (nth 1 (a7-verifier-statements
                                                   issuers request
                                                   (a7-parse-presentation presentation issuers
                                                                          request))))))
                             (params (a7-pe-params (nth p (a7-req-plugins request)))))
                  (:instance dt-core
                             (pk (a7-ip-pk (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                                issuers)))
                             (header (a7-credential-header
                                      (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                           issuers)))
                             (ph (a7-presentation-header request))
                             (values (a7-pc-disclosed
                                      (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                           (nth 0 (a7-parse-presentation presentation issuers
                                                                         request)))))
                             (cms (a7-pc-commitments
                                   (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                        (nth 0 (a7-parse-presentation presentation issuers
                                                                      request)))))
                             (types (a7-schema-message-types
                                     (a7-ip-schema
                                      (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                           issuers))))
                             (states (a7-disclosure-states
                                      request
                                      (a7-pe-credential (nth p (a7-req-plugins request)))
                                      (a7-ip-schema
                                       (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                            issuers))))
                             (c-idx (nth 0 (a7-message-indexes
                                            request
                                            (a7-pe-credential (nth p (a7-req-plugins request)))
                                            (a7-ip-schema
                                             (nth (a7-pe-credential
                                                   (nth p (a7-req-plugins request)))
                                                  issuers)))))
                             (j (car (a7-found-idx
                                      (a7-find-attribute
                                       (a7-ip-schema
                                        (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                             issuers))
                                       (a7-pe-attribute (nth p (a7-req-plugins request)))))))
                             (d (nth 0 (a7-cv-commitments
                                        (nth p (nth 1 (a7-verifier-statements
                                                       issuers request
                                                       (a7-parse-presentation presentation
                                                                              issuers
                                                                              request)))))))
                             (lo (nth 0 (dr-date-range-setup
                                         (a7-cv-attribute
                                          (nth p (nth 1 (a7-verifier-statements
                                                         issuers request
                                                         (a7-parse-presentation presentation
                                                                                issuers
                                                                                request)))))
                                         (a7-pe-params (nth p (a7-req-plugins request))))))
                             (hi (nth 1 (dr-date-range-setup
                                         (a7-cv-attribute
                                          (nth p (nth 1 (a7-verifier-statements
                                                         issuers request
                                                         (a7-parse-presentation presentation
                                                                                issuers
                                                                                request)))))
                                         (a7-pe-params (nth p (a7-req-plugins request))))))))
            :in-theory (union-theories (theory 'minimal-theory) '(a3b-transcript-pairs-p))))))

;; dr-top without the hypothesis "every schema valid" (verify_presentation
;; runs validate_request, which checks it, A.7.1.6).
(defthm dr-top
  (let* ((parsed (a7-parse-presentation presentation issuers request))
         (pe (nth p (a7-req-plugins request)))
         (k (a7-pe-credential pe))
         (ip (nth k issuers))
         (schema (a7-ip-schema ip))
         (pc (nth k (nth 0 parsed)))
         ;; ProofVerify's inputs for credential k (those that the conclusion names)
         (pk (a7-ip-pk ip))
         (header (a7-credential-header ip))
         (values (a7-pc-disclosed pc))
         (types (a7-schema-message-types schema))
         (states (a7-disclosure-states request k schema))
         ;; DateRangeVerify's statement for entry p
         (view (nth p (nth 1 (a7-verifier-statements issuers request parsed))))
         (setup (dr-date-range-setup (a7-cv-attribute view) (a7-pe-params pe)))
         (lo (nth 0 setup))
         (hi (nth 1 setup))
         (d (nth 0 (a7-cv-commitments view)))
         (gens (mm-commitment-generators *mm-api-id*))
         (y0 (nth 0 gens))
         (y1 (nth 1 gens))
         ;; j: the message index of the entry's attribute (EV-3'); b = position(c_idx, j)
         (j (car (a7-found-idx (a7-find-attribute schema (a7-pe-attribute pe)))))
         (c-idx (nth 0 (a7-message-indexes request k schema)))
         (b (cd7-position c-idx j))
         ;; CD-10's extracted values: mf and s_b
         (l (len states))
         (d-idx (car (mm-disclosure-indexes states l)))
         (ds (mm-messages-to-scalars values (mm-select types d-idx) *mm-api-id*))
         (pr1 (octets-to-proof bbs1))
         (pr2 (octets-to-proof bbs2))
         (mf (cd10-full-scalars ds d-idx (cd10-extract-m pr1 pr2) l))
         (m (nth j mf))
         (s (nth b (cd10-extract-s pr1 pr2)))
         ;; RP-4's extracted digits
         (bs (rp-range-bases (- hi lo)))
         (t1 (rp-parse-proof rp1 (len bs)))
         (t2 (rp-parse-proof rp2 (len bs)))
         (w (rp-extract (nth 0 t1) (nth 0 t2) (nth 2 t1) (nth 2 t2))))
    (implies (and (member-equal *dr-plugin-id* registry)
                  (not (mm-failp (a7-verify-presentation registry issuers request presentation)))
                  (natp p)
                  (< p (len (a7-req-plugins request)))
                  (equal (a7-pe-plugin-id pe) *dr-plugin-id*)
                  (a3b-transcript-pairs-p issuers request presentation p bbs1 bbs2 rp1 rp2))
             (and
              ;; (A) CD-10's conclusion with x = dlog2(octets_to_pubkey(PK))
              (cd10-alternatives pk bbs1 bbs2 header values types states
                                 (dlog2 (mm-octets-to-pubkey pk)))
              ;; (B) D opens to mf[j], and mf[j] is in [lo, hi] or a logarithm is exposed
              (equal d (mm-g1-add (mm-g1-mul y0 m) (mm-g1-mul y1 s)))
              (or (and (<= lo m) (<= m hi))
                  (equal (mm-g1-mul y1 (rp-bit-dlog w)) y0)
                  (equal (mm-g1-mul y1 (cd3-dlog m s (+ lo (rp-v w bs)) (rp-wsum-s w bs)))
                         y0)))))
  :rule-classes nil
  :hints (("Goal" :use (dr-top-of-valid
                        dt-accept-facts
                        ev-valid-schemas-of-validate-request)
           :in-theory (theory 'minimal-theory))))

;; =============================================================================================
;; DR-TOP (C): the calendar, for a credential that issue returned
;; =============================================================================================

(local
 (defun dt-ind-2 (i n)
   (if (zp i) (list i n) (dt-ind-2 (- i 1) (- n 1)))))

(local
 (defthm dt-len-repeat-scalar
   (equal (len (a7-repeat-scalar n)) (nfix n))))

(local
 (defthm dt-nth-repeat-scalar
   (implies (and (natp i) (< i (nfix n)))
            (equal (nth i (a7-repeat-scalar n)) :scalar))
   :hints (("Goal" :induct (dt-ind-2 i n)))))

(local
 (defthm dt-car-index-range
   (implies (posp n)
            (equal (car (a7-index-range o n)) o))
   :hints (("Goal" :expand ((a7-index-range o n))))))

;; The attribute named NAME: whether there is one, its position and its message offset.
(local
 (defun dt-named-p (attrs name)
   (cond ((endp attrs) nil)
         ((equal (a7-attr-name (car attrs)) name) t)
         (t (dt-named-p (cdr attrs) name)))))

(local
 (defun dt-pos (attrs name)
   (cond ((endp attrs) 0)
         ((equal (a7-attr-name (car attrs)) name) 0)
         (t (+ 1 (dt-pos (cdr attrs) name))))))

(local
 (defun dt-offset (attrs name)
   (cond ((endp attrs) 0)
         ((equal (a7-attr-name (car attrs)) name) 0)
         (t (+ (a7-message-count (car attrs)) (dt-offset (cdr attrs) name))))))

(local
 (defthm dt-find-loop-shape
   (let ((found (a7-find-attribute-loop attrs name a o)))
     (implies (and (acl2-numberp a) (acl2-numberp o))
              (and (iff (equal found :none) (not (dt-named-p attrs name)))
                   (implies (dt-named-p attrs name)
                            (and (equal (a7-found-pos found) (+ a (dt-pos attrs name)))
                                 (equal (a7-found-attr found) (nth (dt-pos attrs name) attrs))
                                 (equal (a7-found-idx found)
                                        (a7-index-range
                                         (+ o (dt-offset attrs name))
                                         (a7-message-count (nth (dt-pos attrs name) attrs)))))))))
   :rule-classes nil
   :hints (("Goal" :induct (a7-find-attribute-loop attrs name a o)
            :in-theory (enable a7-found-pos a7-found-attr a7-found-idx)))))

(local
 (defthm dt-plus-cancel
   (implies (acl2-numberp x)
            (equal (+ c (- c) x) x))))

(local
 (defun dt-layout-ind (attrs values)
   (if (endp attrs)
       values
     (dt-layout-ind (cdr attrs) (cdr values)))))

;; issue's messages and schema_message_types at the first index of a Scalars attribute: the
;; first scalar of its handler's encoding, and SCALAR.
(local
 (defthm dt-issue-layout
   (let* ((i (dt-pos attrs name))
          (x (dt-offset attrs name))
          (attr (nth i attrs))
          (msgs (a7-issue-messages attrs values))
          (scalars (a7-handler-encode (a7-attr-type-id attr) (a7-scalars-spec attr)
                                      (nth i values))))
     (implies (and (dt-named-p attrs name)
                   (not (equal msgs :invalid))
                   (equal (a7-attr-kind attr) :scalars)
                   (posp (a7-attr-count attr)))
              (and (natp x)
                   (not (equal scalars :invalid))
                   (equal (len scalars) (a7-attr-count attr))
                   (a7-scalars-ok scalars (a7-attr-bits attr))
                   (equal (nth x msgs) (car scalars))
                   (equal (nth x (a7-schema-message-types-loop attrs)) :scalar))))
   :rule-classes nil
   :hints (("Goal" :induct (dt-layout-ind attrs values)
            :in-theory (e/d (acl2::nth-of-append) (a7-handler-encode a7-scalars-spec
                                                   a7-scalars-ok))))))

(local
 (defthm dt-nth-messages-to-scalars-loop
   (implies (and (not (mm-failp (mm-messages-to-scalars-loop msgs types dst)))
                 (natp i) (< i (len msgs))
                 (equal (nth i types) :scalar))
            (equal (nth i (mm-messages-to-scalars-loop msgs types dst)) (nth i msgs)))
   :hints (("Goal" :induct (mm-messages-to-scalars-loop msgs types dst)
            :in-theory (e/d (mm-failp) (mm-hash-to-scalar mm-canonical-scalar))
            :expand ((nth i msgs) (nth i types))))))

(local
 (defthm dt-nth-messages-to-scalars
   (implies (and (not (mm-failp (mm-messages-to-scalars msgs types api-id)))
                 (natp i) (< i (len types))
                 (equal (nth i types) :scalar))
            (equal (nth i (mm-messages-to-scalars msgs types api-id)) (nth i msgs)))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (mm-failp) (mm-messages-to-scalars-loop
                                               mm-valid-message-types))))))

(local
 (defthm dt-nth-when-too-large
   (implies (and (natp i) (<= (len l) i))
            (equal (nth i l) nil))))

(local
 (defthm dt-issue-messages
   (let ((cred (a7-issue handlers sk ip values)))
     (implies (not (mm-failp cred))
              (and (equal (a7-cred-messages cred)
                          (a7-issue-messages (a7-schema-attributes (a7-ip-schema ip)) values))
                   (not (equal (a7-issue-messages (a7-schema-attributes (a7-ip-schema ip)) values)
                               :invalid)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (union-theories (theory 'minimal-theory)
                                              '(a7-issue mm-failp (:e mm-failp) eq a7-cred-messages
                                                car-cons cdr-cons nth (:e zp)))))))

;; The attribute facts that date_attribute_bits checks.
(local
 (defthm dt-date-attribute-facts
   (implies (not (equal (dr-date-attribute-bits attr) :invalid))
            (and (equal (a7-attr-kind attr) :scalars)
                 (equal (a7-attr-type-id attr) *dr-type-date*)
                 (equal (a7-attr-count attr) 1)
                 (equal (dr-date-attribute-bits attr) (a7-attr-bits attr))
                 (<= 16 (a7-attr-bits attr))
                 (<= (a7-attr-bits attr) 32)
                 (equal (a7-spec-count (a7-scalars-spec attr)) 1)
                 (equal (a7-spec-bits (a7-scalars-spec attr)) (a7-attr-bits attr))))
   :rule-classes nil
   :hints (("Goal" :in-theory (enable dr-date-attribute-bits a7-scalars-spec)))))

(local
 (defthm dt-scalars-ok-of-singleton
   (implies (and (a7-scalars-ok scalars bits) (equal (len scalars) 1))
            (natp bits))
   :rule-classes nil
   :hints (("Goal" :expand ((a7-scalars-ok scalars bits))
            :in-theory (enable a7-scalar-fits)))))

;; The date at the attribute: values[pos] is the ISO text of a real date d and mf[j] =
;; pack_date(d) for mf the scalars of issue's messages.
(defthm dt-issue-date
  (let* ((schema (a7-ip-schema ip))
         (found (a7-find-attribute schema name))
         (attr (a7-found-attr found))
         (pos (a7-found-pos found))
         (j (car (a7-found-idx found)))
         (cred (a7-issue handlers sk ip values))
         (date (dr-date-from-iso (nth pos values))))
    (implies (and (not (equal found :none))
                  (not (equal (dr-date-attribute-bits attr) :invalid))
                  (not (mm-failp cred))
                  (equal mf (mm-messages-to-scalars (a7-cred-messages cred)
                                                    (a7-schema-message-types schema)
                                                    *mm-api-id*))
                  (true-listp mf)
                  (mm-octetsp (nth pos values)))
             (and (dr-real-date-p date)
                  (equal (nth pos values) (dr-iso-of date))
                  (equal (dr-pack-date-of date) (nth j mf))
                  (natp (a7-attr-bits attr))
                  (< (dr-pack-date-of date) (expt 2 (a7-attr-bits attr))))))
  :rule-classes nil
  :hints (("Goal"
           :use (dt-issue-messages
                 (:instance dt-find-loop-shape (attrs (a7-schema-attributes (a7-ip-schema ip)))
                            (a 0) (o 0))
                 (:instance dt-date-attribute-facts
                            (attr (a7-found-attr (a7-find-attribute (a7-ip-schema ip) name))))
                 (:instance dt-issue-layout (attrs (a7-schema-attributes (a7-ip-schema ip))))
                 (:instance dt-scalars-ok-of-singleton
                            (scalars (dr-date-packed-encode
                                      (a7-scalars-spec (a7-found-attr
                                                        (a7-find-attribute (a7-ip-schema ip)
                                                                           name)))
                                      (nth (a7-found-pos (a7-find-attribute (a7-ip-schema ip)
                                                                            name))
                                           values)))
                            (bits (a7-attr-bits (a7-found-attr
                                                 (a7-find-attribute (a7-ip-schema ip) name)))))
                 (:instance dt-nth-messages-to-scalars
                            (msgs (a7-cred-messages (a7-issue handlers sk ip values)))
                            (types (a7-schema-message-types (a7-ip-schema ip)))
                            (api-id *mm-api-id*)
                            (i (car (a7-found-idx (a7-find-attribute (a7-ip-schema ip) name)))))
                 (:instance dt-nth-when-too-large
                            (l (a7-schema-message-types (a7-ip-schema ip)))
                            (i (car (a7-found-idx (a7-find-attribute (a7-ip-schema ip) name)))))
                 (:instance dr-1-date-packed-encode
                            (spec (a7-scalars-spec (a7-found-attr (a7-find-attribute
                                                                   (a7-ip-schema ip) name))))
                            (input (nth (a7-found-pos (a7-find-attribute (a7-ip-schema ip) name))
                                        values))))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(a7-find-attribute a7-schema-message-types
                                        a7-handler-encode a7-message-count mm-failp (:e mm-failp)
                                        dt-car-index-range car-cons cdr-cons nth (:e zp) posp
                                        natp fix (:e acl2-numberp) unicity-of-0
                                        commutativity-of-+ (:t dt-pos) (:t dt-offset)
                                        (:e expt) (:e len) (:e <) (:e equal) (:e nth)
                                        (:e mm-failp) (:e mm-octetsp))))))

;; In the range: lo <= pack_date(d) <= hi means ge <= d and d <= le in calendar order (DR-1 (e)).
(defthm dt-calendar-order
  (let* ((setup (dr-date-range-setup attr params))
         (lo (nth 0 setup))
         (hi (nth 1 setup))
         (bounds (dr-decode-date-params params))
         (ge (nth 0 bounds))
         (le (nth 1 bounds)))
    (implies (and (not (equal setup :invalid))
                  (dr-real-date-p d)
                  (natp (a7-attr-bits attr))
                  (< (dr-pack-date-of d) (expt 2 (a7-attr-bits attr)))
                  (<= lo (dr-pack-date-of d))
                  (<= (dr-pack-date-of d) hi))
             (and (implies (not (equal ge :none)) (dr-date<= ge d))
                  (implies (not (equal le :none)) (dr-date<= d le)))))
  :rule-classes nil
  :hints (("Goal"
           :use ((:instance dt-decode-params-bounds)
                 (:instance dr-1-clamp (bits (a7-attr-bits attr))
                            (ge (nth 0 (dr-decode-date-params params)))
                            (le (nth 0 (dr-decode-date-params params))))
                 (:instance dr-1-clamp (bits (a7-attr-bits attr))
                            (ge (nth 1 (dr-decode-date-params params)))
                            (le (nth 1 (dr-decode-date-params params)))))
           :in-theory (e/d (dr-date-range-setup dr-date-attribute-bits a7-scalars-spec)
                           (dr-decode-date-params dr-encode-date-params dr-grid-date-p
                                                  dr-real-date-p dr-pack-date-of dr-date<=)))))

;; (C) on named values: attr is the attribute that find_attribute finds, m = mf[j].
(local
 (defthm dt-calendar-core
   (let* ((schema (a7-ip-schema ip))
          (found (a7-find-attribute schema name))
          (pos (a7-found-pos found))
          (cred (a7-issue handlers sk ip values))
          (date (dr-date-from-iso (nth pos values)))
          (setup (dr-date-range-setup attr params))
          (bounds (dr-decode-date-params params))
          (ge (nth 0 bounds))
          (le (nth 1 bounds)))
     (implies (and (equal attr (a7-found-attr found))
                   (not (equal setup :invalid))
                   (not (mm-failp cred))
                   (equal mf (mm-messages-to-scalars (a7-cred-messages cred)
                                                     (a7-schema-message-types schema)
                                                     *mm-api-id*))
                   (true-listp mf)
                   (mm-octetsp (nth pos values))
                   (equal m (nth (car (a7-found-idx found)) mf)))
              (and (dr-real-date-p date)
                   (equal (nth pos values) (dr-iso-of date))
                   (equal (dr-pack-date-of date) m)
                   (implies (and (<= (nth 0 setup) m) (<= m (nth 1 setup)))
                            (and (implies (not (equal ge :none)) (dr-date<= ge date))
                                 (implies (not (equal le :none)) (dr-date<= date le)))))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance dt-setup-bits)
                  (:instance dt-issue-date)
                  (:instance dt-calendar-order
                             (d (dr-date-from-iso
                                 (nth (a7-found-pos (a7-find-attribute (a7-ip-schema ip) name))
                                      values)))))
            :cases ((equal (a7-find-attribute (a7-ip-schema ip) name) :none))
            :in-theory (union-theories (theory 'minimal-theory)
                                       '((:e a7-found-attr) (:e dr-date-attribute-bits)
                                         (:e dr-date-range-setup) dr-date-range-setup
                                         (:e eq) eq))))))

(local
 (defthm dt-calendar-step
  (let* ((parsed (a7-parse-presentation presentation issuers request))
          (pe (nth p (a7-req-plugins request)))
          (k (a7-pe-credential pe))
          (ip (nth k issuers))
          (schema (a7-ip-schema ip))
          (pc (nth k (nth 0 parsed)))
          (values (a7-pc-disclosed pc))
          (types (a7-schema-message-types schema))
          (states (a7-disclosure-states request k schema))
          (view (nth p (nth 1 (a7-verifier-statements issuers request parsed))))
          (setup (dr-date-range-setup (a7-cv-attribute view) (a7-pe-params pe)))
          (lo (nth 0 setup))
          (hi (nth 1 setup))
          (found (a7-find-attribute schema (a7-pe-attribute pe)))
          (pos (a7-found-pos found))
          (j (car (a7-found-idx found)))
          (l (len states))
          (d-idx (car (mm-disclosure-indexes states l)))
          (ds (mm-messages-to-scalars values (mm-select types d-idx) *mm-api-id*))
          (pr1 (octets-to-proof bbs1))
          (pr2 (octets-to-proof bbs2))
          (mf (cd10-full-scalars ds d-idx (cd10-extract-m pr1 pr2) l))
          (m (nth j mf))
          ;; the issued credential and the date of the attribute
          (cred (a7-issue handlers sk ip issued-values))
          (date (dr-date-from-iso (nth pos issued-values)))
          (bounds (dr-decode-date-params (a7-pe-params pe)))
          (ge (nth 0 bounds))
          (le (nth 1 bounds)))
     (implies (and (a7-valid-schemas issuers)
                   (member-equal *dr-plugin-id* registry)
                   (not (mm-failp (a7-verify-presentation registry issuers request presentation)))
                   (natp p)
                   (< p (len (a7-req-plugins request)))
                   (equal (a7-pe-plugin-id pe) *dr-plugin-id*)
                   (a3b-transcript-pairs-p issuers request presentation p bbs1 bbs2 rp1 rp2)
                   ;; mf is the scalar vector of the messages of a credential that issue returned
                   (not (mm-failp cred))
                   (equal mf (mm-messages-to-scalars (a7-cred-messages cred) types *mm-api-id*))
                   ;; values[pos] is an octet string (A.7.1.5; representation)
                   (mm-octetsp (nth pos issued-values)))
               (and (dr-real-date-p date)
                   (equal (nth pos issued-values) (dr-iso-of date))
                   (equal (dr-pack-date-of date) m)
                   (implies (and (<= lo m) (<= m hi))
                            (and (implies (not (equal ge :none)) (dr-date<= ge date))
                                 (implies (not (equal le :none)) (dr-date<= date le)))))))
   :rule-classes nil
   :hints (("Goal"
            :use (dt-view-structure
                 (:instance dt-calendar-core
                            (ip (nth (a7-pe-credential (nth p (a7-req-plugins request))) issuers))
                            (name (a7-pe-attribute (nth p (a7-req-plugins request))))
                            (values issued-values)
                            (attr (a7-cv-attribute
                                   (nth p (nth 1 (a7-verifier-statements
                                                  issuers request
                                                  (a7-parse-presentation presentation issuers
                                                                         request))))))
                            (params (a7-pe-params (nth p (a7-req-plugins request))))
                            (mf (cd10-full-scalars
                                 (mm-messages-to-scalars
                                  (a7-pc-disclosed
                                   (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                        (nth 0 (a7-parse-presentation presentation issuers
                                                                      request))))
                                  (mm-select
                                   (a7-schema-message-types
                                    (a7-ip-schema
                                     (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                          issuers)))
                                   (car (mm-disclosure-indexes
                                         (a7-disclosure-states
                                          request
                                          (a7-pe-credential (nth p (a7-req-plugins request)))
                                          (a7-ip-schema
                                           (nth (a7-pe-credential
                                                 (nth p (a7-req-plugins request)))
                                                issuers)))
                                         (len (a7-disclosure-states
                                               request
                                               (a7-pe-credential
                                                (nth p (a7-req-plugins request)))
                                               (a7-ip-schema
                                                (nth (a7-pe-credential
                                                      (nth p (a7-req-plugins request)))
                                                     issuers)))))))
                                  *mm-api-id*)
                                 (car (mm-disclosure-indexes
                                       (a7-disclosure-states
                                        request
                                        (a7-pe-credential (nth p (a7-req-plugins request)))
                                        (a7-ip-schema
                                         (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                              issuers)))
                                       (len (a7-disclosure-states
                                             request
                                             (a7-pe-credential (nth p (a7-req-plugins request)))
                                             (a7-ip-schema
                                              (nth (a7-pe-credential
                                                    (nth p (a7-req-plugins request)))
                                                   issuers))))))
                                 (cd10-extract-m (octets-to-proof bbs1) (octets-to-proof bbs2))
                                 (len (a7-disclosure-states
                                       request
                                       (a7-pe-credential (nth p (a7-req-plugins request)))
                                       (a7-ip-schema
                                        (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                             issuers))))))
                            (m (nth (car (a7-found-idx
                                          (a7-find-attribute
                                           (a7-ip-schema
                                            (nth (a7-pe-credential
                                                  (nth p (a7-req-plugins request)))
                                                 issuers))
                                           (a7-pe-attribute (nth p (a7-req-plugins request))))))
                                    (cd10-full-scalars
                                     (mm-messages-to-scalars
                                      (a7-pc-disclosed
                                       (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                            (nth 0 (a7-parse-presentation presentation issuers
                                                                          request))))
                                      (mm-select
                                       (a7-schema-message-types
                                        (a7-ip-schema
                                         (nth (a7-pe-credential (nth p (a7-req-plugins request)))
                                              issuers)))
                                       (car (mm-disclosure-indexes
                                             (a7-disclosure-states
                                              request
                                              (a7-pe-credential
                                               (nth p (a7-req-plugins request)))
                                              (a7-ip-schema
                                               (nth (a7-pe-credential
                                                     (nth p (a7-req-plugins request)))
                                                    issuers)))
                                             (len (a7-disclosure-states
                                                   request
                                                   (a7-pe-credential
                                                    (nth p (a7-req-plugins request)))
                                                   (a7-ip-schema
                                                    (nth (a7-pe-credential
                                                          (nth p (a7-req-plugins request)))
                                                         issuers)))))))
                                      *mm-api-id*)
                                     (car (mm-disclosure-indexes
                                           (a7-disclosure-states
                                            request
                                            (a7-pe-credential (nth p (a7-req-plugins request)))
                                            (a7-ip-schema
                                             (nth (a7-pe-credential
                                                   (nth p (a7-req-plugins request)))
                                                  issuers)))
                                           (len (a7-disclosure-states
                                                 request
                                                 (a7-pe-credential
                                                  (nth p (a7-req-plugins request)))
                                                 (a7-ip-schema
                                                  (nth (a7-pe-credential
                                                        (nth p (a7-req-plugins request)))
                                                       issuers))))))
                                     (cd10-extract-m (octets-to-proof bbs1)
                                                     (octets-to-proof bbs2))
                                     (len (a7-disclosure-states
                                           request
                                           (a7-pe-credential (nth p (a7-req-plugins request)))
                                           (a7-ip-schema
                                            (nth (a7-pe-credential
                                                  (nth p (a7-req-plugins request)))
                                                 issuers)))))))))
            :in-theory (union-theories (theory 'minimal-theory)
                                       '(true-listp-of-cd10-full-scalars))))))

;; DR-TOP (C): for a credential that issue returned, the calendar form of (B).
(local
 (defthm dr-top-calendar-of-valid
   (let* ((parsed (a7-parse-presentation presentation issuers request))
          (pe (nth p (a7-req-plugins request)))
          (k (a7-pe-credential pe))
          (ip (nth k issuers))
          (schema (a7-ip-schema ip))
          (pc (nth k (nth 0 parsed)))
          (pk (a7-ip-pk ip))
          (header (a7-credential-header ip))
          (values (a7-pc-disclosed pc))
          (types (a7-schema-message-types schema))
          (states (a7-disclosure-states request k schema))
          (view (nth p (nth 1 (a7-verifier-statements issuers request parsed))))
          (setup (dr-date-range-setup (a7-cv-attribute view) (a7-pe-params pe)))
          (lo (nth 0 setup))
          (hi (nth 1 setup))
          (d (nth 0 (a7-cv-commitments view)))
          (gens (mm-commitment-generators *mm-api-id*))
          (y0 (nth 0 gens))
          (y1 (nth 1 gens))
          (found (a7-find-attribute schema (a7-pe-attribute pe)))
          (pos (a7-found-pos found))
          (j (car (a7-found-idx found)))
          (c-idx (nth 0 (a7-message-indexes request k schema)))
          (b (cd7-position c-idx j))
          (l (len states))
          (d-idx (car (mm-disclosure-indexes states l)))
          (ds (mm-messages-to-scalars values (mm-select types d-idx) *mm-api-id*))
          (pr1 (octets-to-proof bbs1))
          (pr2 (octets-to-proof bbs2))
          (mf (cd10-full-scalars ds d-idx (cd10-extract-m pr1 pr2) l))
          (m (nth j mf))
          (s (nth b (cd10-extract-s pr1 pr2)))
          (bs (rp-range-bases (- hi lo)))
          (t1 (rp-parse-proof rp1 (len bs)))
          (t2 (rp-parse-proof rp2 (len bs)))
          (w (rp-extract (nth 0 t1) (nth 0 t2) (nth 2 t1) (nth 2 t2)))
          ;; the issued credential and the date of the attribute
          (cred (a7-issue handlers sk ip issued-values))
          (date (dr-date-from-iso (nth pos issued-values)))
          (bounds (dr-decode-date-params (a7-pe-params pe)))
          (ge (nth 0 bounds))
          (le (nth 1 bounds)))
     (implies (and (a7-valid-schemas issuers)
                   (member-equal *dr-plugin-id* registry)
                   (not (mm-failp (a7-verify-presentation registry issuers request presentation)))
                   (natp p)
                   (< p (len (a7-req-plugins request)))
                   (equal (a7-pe-plugin-id pe) *dr-plugin-id*)
                   (a3b-transcript-pairs-p issuers request presentation p bbs1 bbs2 rp1 rp2)
                   ;; mf is the scalar vector of the messages of a credential that issue returned
                   (not (mm-failp cred))
                   (equal mf (mm-messages-to-scalars (a7-cred-messages cred) types *mm-api-id*))
                   ;; values[pos] is an octet string (A.7.1.5; representation)
                   (mm-octetsp (nth pos issued-values)))
              (and
               ;; (A)
               (cd10-alternatives pk bbs1 bbs2 header values types states
                                  (dlog2 (mm-octets-to-pubkey pk)))
               ;; values[pos] is the ISO text of a real date d with pack_date(d) = mf[j]
               (dr-real-date-p date)
               (equal (nth pos issued-values) (dr-iso-of date))
               (equal (dr-pack-date-of date) m)
               ;; (B) in calendar form
               (equal d (mm-g1-add (mm-g1-mul y0 m) (mm-g1-mul y1 s)))
               (or (and (implies (not (equal ge :none)) (dr-date<= ge date))
                        (implies (not (equal le :none)) (dr-date<= date le)))
                   (equal (mm-g1-mul y1 (rp-bit-dlog w)) y0)
                   (equal (mm-g1-mul y1 (cd3-dlog m s (+ lo (rp-v w bs)) (rp-wsum-s w bs)))
                          y0)))))
   :rule-classes nil
   :hints (("Goal"
            :use (dr-top dt-calendar-step)
            :in-theory (theory 'minimal-theory)))))

;; dr-top-calendar without the hypothesis "every schema valid" (verify_presentation
;; runs validate_request, which checks it, A.7.1.6).
(defthm dr-top-calendar
  (let* ((parsed (a7-parse-presentation presentation issuers request))
         (pe (nth p (a7-req-plugins request)))
         (k (a7-pe-credential pe))
         (ip (nth k issuers))
         (schema (a7-ip-schema ip))
         (pc (nth k (nth 0 parsed)))
         (pk (a7-ip-pk ip))
         (header (a7-credential-header ip))
         (values (a7-pc-disclosed pc))
         (types (a7-schema-message-types schema))
         (states (a7-disclosure-states request k schema))
         (view (nth p (nth 1 (a7-verifier-statements issuers request parsed))))
         (setup (dr-date-range-setup (a7-cv-attribute view) (a7-pe-params pe)))
         (lo (nth 0 setup))
         (hi (nth 1 setup))
         (d (nth 0 (a7-cv-commitments view)))
         (gens (mm-commitment-generators *mm-api-id*))
         (y0 (nth 0 gens))
         (y1 (nth 1 gens))
         (found (a7-find-attribute schema (a7-pe-attribute pe)))
         (pos (a7-found-pos found))
         (j (car (a7-found-idx found)))
         (c-idx (nth 0 (a7-message-indexes request k schema)))
         (b (cd7-position c-idx j))
         (l (len states))
         (d-idx (car (mm-disclosure-indexes states l)))
         (ds (mm-messages-to-scalars values (mm-select types d-idx) *mm-api-id*))
         (pr1 (octets-to-proof bbs1))
         (pr2 (octets-to-proof bbs2))
         (mf (cd10-full-scalars ds d-idx (cd10-extract-m pr1 pr2) l))
         (m (nth j mf))
         (s (nth b (cd10-extract-s pr1 pr2)))
         (bs (rp-range-bases (- hi lo)))
         (t1 (rp-parse-proof rp1 (len bs)))
         (t2 (rp-parse-proof rp2 (len bs)))
         (w (rp-extract (nth 0 t1) (nth 0 t2) (nth 2 t1) (nth 2 t2)))
         ;; the issued credential and the date of the attribute
         (cred (a7-issue handlers sk ip issued-values))
         (date (dr-date-from-iso (nth pos issued-values)))
         (bounds (dr-decode-date-params (a7-pe-params pe)))
         (ge (nth 0 bounds))
         (le (nth 1 bounds)))
    (implies (and (member-equal *dr-plugin-id* registry)
                  (not (mm-failp (a7-verify-presentation registry issuers request presentation)))
                  (natp p)
                  (< p (len (a7-req-plugins request)))
                  (equal (a7-pe-plugin-id pe) *dr-plugin-id*)
                  (a3b-transcript-pairs-p issuers request presentation p bbs1 bbs2 rp1 rp2)
                  ;; mf is the scalar vector of the messages of a credential that issue returned
                  (not (mm-failp cred))
                  (equal mf (mm-messages-to-scalars (a7-cred-messages cred) types *mm-api-id*))
                  ;; values[pos] is an octet string (A.7.1.5; representation)
                  (mm-octetsp (nth pos issued-values)))
             (and
              ;; (A)
              (cd10-alternatives pk bbs1 bbs2 header values types states
                                 (dlog2 (mm-octets-to-pubkey pk)))
              ;; values[pos] is the ISO text of a real date d with pack_date(d) = mf[j]
              (dr-real-date-p date)
              (equal (nth pos issued-values) (dr-iso-of date))
              (equal (dr-pack-date-of date) m)
              ;; (B) in calendar form
              (equal d (mm-g1-add (mm-g1-mul y0 m) (mm-g1-mul y1 s)))
              (or (and (implies (not (equal ge :none)) (dr-date<= ge date))
                       (implies (not (equal le :none)) (dr-date<= date le)))
                  (equal (mm-g1-mul y1 (rp-bit-dlog w)) y0)
                  (equal (mm-g1-mul y1 (cd3-dlog m s (+ lo (rp-v w bs)) (rp-wsum-s w bs)))
                         y0)))))
  :rule-classes nil
  :hints (("Goal" :use (dr-top-calendar-of-valid
                        dt-accept-facts
                        ev-valid-schemas-of-validate-request)
           :in-theory (theory 'minimal-theory))))

;; =============================================================================================
;; DR-TOP (b): the validity period (A.7.3.7.6)
;; =============================================================================================

;; (a) and (C)'s step with the credential K named (two entries of one credential share it).
(local
 (defthm dt-top-k
   (let* ((parsed (a7-parse-presentation presentation issuers request))
          (pe (nth p (a7-req-plugins request)))
          (ip (nth k issuers))
          (schema (a7-ip-schema ip))
          (pc (nth k (nth 0 parsed)))
          ;; ProofVerify's inputs for credential k (those that the conclusion names)
          (pk (a7-ip-pk ip))
          (header (a7-credential-header ip))
          (values (a7-pc-disclosed pc))
          (types (a7-schema-message-types schema))
          (states (a7-disclosure-states request k schema))
          ;; DateRangeVerify's statement for entry p
          (view (nth p (nth 1 (a7-verifier-statements issuers request parsed))))
          (setup (dr-date-range-setup (a7-cv-attribute view) (a7-pe-params pe)))
          (lo (nth 0 setup))
          (hi (nth 1 setup))
          (d (nth 0 (a7-cv-commitments view)))
          (gens (mm-commitment-generators *mm-api-id*))
          (y0 (nth 0 gens))
          (y1 (nth 1 gens))
          ;; j: the message index of the entry's attribute (EV-3'); b = position(c_idx, j)
          (j (car (a7-found-idx (a7-find-attribute schema (a7-pe-attribute pe)))))
          (c-idx (nth 0 (a7-message-indexes request k schema)))
          (b (cd7-position c-idx j))
          ;; CD-10's extracted values: mf and s_b
          (l (len states))
          (d-idx (car (mm-disclosure-indexes states l)))
          (ds (mm-messages-to-scalars values (mm-select types d-idx) *mm-api-id*))
          (pr1 (octets-to-proof bbs1))
          (pr2 (octets-to-proof bbs2))
          (mf (cd10-full-scalars ds d-idx (cd10-extract-m pr1 pr2) l))
          (m (nth j mf))
          (s (nth b (cd10-extract-s pr1 pr2)))
          ;; RP-4's extracted digits
          (bs (rp-range-bases (- hi lo)))
          (t1 (rp-parse-proof rp1 (len bs)))
          (t2 (rp-parse-proof rp2 (len bs)))
          (w (rp-extract (nth 0 t1) (nth 0 t2) (nth 2 t1) (nth 2 t2))))
     (implies (and (a7-valid-schemas issuers)
                   (equal (a7-pe-credential pe) k)
                   (member-equal *dr-plugin-id* registry)
                   (not (mm-failp (a7-verify-presentation registry issuers request presentation)))
                   (natp p)
                   (< p (len (a7-req-plugins request)))
                   (equal (a7-pe-plugin-id pe) *dr-plugin-id*)
                   (a3b-transcript-pairs-p issuers request presentation p bbs1 bbs2 rp1 rp2))
              (and
               ;; (A) CD-10's conclusion with x = dlog2(octets_to_pubkey(PK))
               (cd10-alternatives pk bbs1 bbs2 header values types states
                                  (dlog2 (mm-octets-to-pubkey pk)))
               ;; (B) D opens to mf[j], and mf[j] is in [lo, hi] or a logarithm is exposed
               (equal d (mm-g1-add (mm-g1-mul y0 m) (mm-g1-mul y1 s)))
               (or (and (<= lo m) (<= m hi))
                   (equal (mm-g1-mul y1 (rp-bit-dlog w)) y0)
                   (equal (mm-g1-mul y1 (cd3-dlog m s (+ lo (rp-v w bs)) (rp-wsum-s w bs)))
                          y0)))))
   :rule-classes nil
   :hints (("Goal" :use dr-top :in-theory (theory 'minimal-theory)))))

(local
(defthm dt-calendar-step-k
  (let* ((parsed (a7-parse-presentation presentation issuers request))
          (pe (nth p (a7-req-plugins request)))
          (ip (nth k issuers))
          (schema (a7-ip-schema ip))
          (pc (nth k (nth 0 parsed)))
          (values (a7-pc-disclosed pc))
          (types (a7-schema-message-types schema))
          (states (a7-disclosure-states request k schema))
          (view (nth p (nth 1 (a7-verifier-statements issuers request parsed))))
          (setup (dr-date-range-setup (a7-cv-attribute view) (a7-pe-params pe)))
          (lo (nth 0 setup))
          (hi (nth 1 setup))
          (found (a7-find-attribute schema (a7-pe-attribute pe)))
          (pos (a7-found-pos found))
          (j (car (a7-found-idx found)))
          (l (len states))
          (d-idx (car (mm-disclosure-indexes states l)))
          (ds (mm-messages-to-scalars values (mm-select types d-idx) *mm-api-id*))
          (pr1 (octets-to-proof bbs1))
          (pr2 (octets-to-proof bbs2))
          (mf (cd10-full-scalars ds d-idx (cd10-extract-m pr1 pr2) l))
          (m (nth j mf))
          ;; the issued credential and the date of the attribute
          (cred (a7-issue handlers sk ip issued-values))
          (date (dr-date-from-iso (nth pos issued-values)))
          (bounds (dr-decode-date-params (a7-pe-params pe)))
          (ge (nth 0 bounds))
          (le (nth 1 bounds)))
     (implies (and (a7-valid-schemas issuers)
                   (equal (a7-pe-credential pe) k)
                   (member-equal *dr-plugin-id* registry)
                   (not (mm-failp (a7-verify-presentation registry issuers request presentation)))
                   (natp p)
                   (< p (len (a7-req-plugins request)))
                   (equal (a7-pe-plugin-id pe) *dr-plugin-id*)
                   (a3b-transcript-pairs-p issuers request presentation p bbs1 bbs2 rp1 rp2)
                   ;; mf is the scalar vector of the messages of a credential that issue returned
                   (not (mm-failp cred))
                   (equal mf (mm-messages-to-scalars (a7-cred-messages cred) types *mm-api-id*))
                   ;; values[pos] is an octet string (A.7.1.5; representation)
                   (mm-octetsp (nth pos issued-values)))
               (and (dr-real-date-p date)
                   (equal (nth pos issued-values) (dr-iso-of date))
                   (equal (dr-pack-date-of date) m)
                   (implies (and (<= lo m) (<= m hi))
                            (and (implies (not (equal ge :none)) (dr-date<= ge date))
                                 (implies (not (equal le :none)) (dr-date<= date le)))))))
   :rule-classes nil
   :hints (("Goal" :use dt-calendar-step :in-theory (theory 'minimal-theory)))))

;; lo of encode_date_params(t, NONE) is pack_date(t); hi of encode_date_params(NONE, t) is at
;; most pack_date(t).
(defthm dt-setup-of-ge
  (implies (and (equal params (dr-encode-date-params tt :none))
                (dr-grid-date-p tt)
                (not (equal (dr-date-range-setup attr params) :invalid)))
           (equal (nth 0 (dr-date-range-setup attr params)) (dr-pack-date-of tt)))
  :rule-classes nil
  :hints (("Goal" :use (:instance dr-2-setup-of-encode (ge tt) (le :none))
           :in-theory (e/d (dr-lo-of dr-bound-p) (dr-date-range-setup dr-encode-date-params
                                                  dr-grid-date-p dr-pack-date-of)))))

(defthm dt-setup-of-le
  (implies (and (equal params (dr-encode-date-params :none tt))
                (dr-grid-date-p tt)
                (not (equal (dr-date-range-setup attr params) :invalid)))
           (<= (nth 1 (dr-date-range-setup attr params)) (dr-pack-date-of tt)))
  :rule-classes nil
  :hints (("Goal" :use (:instance dr-2-setup-of-encode (ge :none) (le tt))
           :in-theory (e/d (dr-hi-of dr-bound-p) (dr-date-range-setup dr-encode-date-params
                                                  dr-grid-date-p dr-pack-date-of)))))

;; Each entry of (b): (A), and its bound on mf[j] or a logarithm of (B).
(local
 (defthm dt-entry-ge
   (let* ((parsed (a7-parse-presentation presentation issuers request))
          (pe (nth p (a7-req-plugins request)))
          (ip (nth k issuers))
          (schema (a7-ip-schema ip))
          (pc (nth k (nth 0 parsed)))
          (pk (a7-ip-pk ip))
          (header (a7-credential-header ip))
          (values (a7-pc-disclosed pc))
          (types (a7-schema-message-types schema))
          (states (a7-disclosure-states request k schema))
          (view (nth p (nth 1 (a7-verifier-statements issuers request parsed))))
          (setup (dr-date-range-setup (a7-cv-attribute view) (a7-pe-params pe)))
          (lo (nth 0 setup))
          (hi (nth 1 setup))
          (gens (mm-commitment-generators *mm-api-id*))
          (y0 (nth 0 gens))
          (y1 (nth 1 gens))
          (j (car (a7-found-idx (a7-find-attribute schema (a7-pe-attribute pe)))))
          (c-idx (nth 0 (a7-message-indexes request k schema)))
          (b (cd7-position c-idx j))
          (l (len states))
          (d-idx (car (mm-disclosure-indexes states l)))
          (ds (mm-messages-to-scalars values (mm-select types d-idx) *mm-api-id*))
          (pr1 (octets-to-proof bbs1))
          (pr2 (octets-to-proof bbs2))
          (mf (cd10-full-scalars ds d-idx (cd10-extract-m pr1 pr2) l))
          (m (nth j mf))
          (s (nth b (cd10-extract-s pr1 pr2)))
          (bs (rp-range-bases (- hi lo)))
          (t1 (rp-parse-proof rp1 (len bs)))
          (t2 (rp-parse-proof rp2 (len bs)))
          (w (rp-extract (nth 0 t1) (nth 0 t2) (nth 2 t1) (nth 2 t2))))
     (implies (and (a7-valid-schemas issuers)
                   (equal (a7-pe-credential pe) k)
                   (member-equal *dr-plugin-id* registry)
                   (not (mm-failp (a7-verify-presentation registry issuers request presentation)))
                   (natp p)
                   (< p (len (a7-req-plugins request)))
                   (equal (a7-pe-plugin-id pe) *dr-plugin-id*)
                   (a3b-transcript-pairs-p issuers request presentation p bbs1 bbs2 rp1 rp2)
                   (dr-grid-date-p tt)
                   (equal (a7-pe-params pe) (dr-encode-date-params tt :none)))
              (and (cd10-alternatives pk bbs1 bbs2 header values types states
                                      (dlog2 (mm-octets-to-pubkey pk)))
                   (or (<= (dr-pack-date-of tt) m)
                       (equal (mm-g1-mul y1 (rp-bit-dlog w)) y0)
                       (equal (mm-g1-mul y1 (cd3-dlog m s (+ lo (rp-v w bs)) (rp-wsum-s w bs)))
                              y0)))))
   :rule-classes nil
   :hints (("Goal"
            :use (dt-top-k
                  (:instance dt-view-structure
                             (registry registry))
                  (:instance dt-setup-of-ge
                             (params (a7-pe-params (nth p (a7-req-plugins request))))
                             (attr (a7-cv-attribute
                                    (nth p (nth 1 (a7-verifier-statements
                                                   issuers request
                                                   (a7-parse-presentation presentation issuers
                                                                          request))))))))
            :in-theory (theory 'minimal-theory)))))

(local
 (defthm dt-entry-le
   (let* ((parsed (a7-parse-presentation presentation issuers request))
          (pe (nth p (a7-req-plugins request)))
          (ip (nth k issuers))
          (schema (a7-ip-schema ip))
          (pc (nth k (nth 0 parsed)))
          (pk (a7-ip-pk ip))
          (header (a7-credential-header ip))
          (values (a7-pc-disclosed pc))
          (types (a7-schema-message-types schema))
          (states (a7-disclosure-states request k schema))
          (view (nth p (nth 1 (a7-verifier-statements issuers request parsed))))
          (setup (dr-date-range-setup (a7-cv-attribute view) (a7-pe-params pe)))
          (lo (nth 0 setup))
          (hi (nth 1 setup))
          (gens (mm-commitment-generators *mm-api-id*))
          (y0 (nth 0 gens))
          (y1 (nth 1 gens))
          (j (car (a7-found-idx (a7-find-attribute schema (a7-pe-attribute pe)))))
          (c-idx (nth 0 (a7-message-indexes request k schema)))
          (b (cd7-position c-idx j))
          (l (len states))
          (d-idx (car (mm-disclosure-indexes states l)))
          (ds (mm-messages-to-scalars values (mm-select types d-idx) *mm-api-id*))
          (pr1 (octets-to-proof bbs1))
          (pr2 (octets-to-proof bbs2))
          (mf (cd10-full-scalars ds d-idx (cd10-extract-m pr1 pr2) l))
          (m (nth j mf))
          (s (nth b (cd10-extract-s pr1 pr2)))
          (bs (rp-range-bases (- hi lo)))
          (t1 (rp-parse-proof rp1 (len bs)))
          (t2 (rp-parse-proof rp2 (len bs)))
          (w (rp-extract (nth 0 t1) (nth 0 t2) (nth 2 t1) (nth 2 t2))))
     (implies (and (a7-valid-schemas issuers)
                   (equal (a7-pe-credential pe) k)
                   (member-equal *dr-plugin-id* registry)
                   (not (mm-failp (a7-verify-presentation registry issuers request presentation)))
                   (natp p)
                   (< p (len (a7-req-plugins request)))
                   (equal (a7-pe-plugin-id pe) *dr-plugin-id*)
                   (a3b-transcript-pairs-p issuers request presentation p bbs1 bbs2 rp1 rp2)
                   (dr-grid-date-p tt)
                   (equal (a7-pe-params pe) (dr-encode-date-params :none tt)))
              (and (cd10-alternatives pk bbs1 bbs2 header values types states
                                      (dlog2 (mm-octets-to-pubkey pk)))
                   (or (<= m (dr-pack-date-of tt))
                       (equal (mm-g1-mul y1 (rp-bit-dlog w)) y0)
                       (equal (mm-g1-mul y1 (cd3-dlog m s (+ lo (rp-v w bs)) (rp-wsum-s w bs)))
                              y0)))))
   :rule-classes nil
   :hints (("Goal"
            :use (dt-top-k
                  (:instance dt-view-structure
                             (registry registry))
                  (:instance dt-setup-of-le
                             (params (a7-pe-params (nth p (a7-req-plugins request))))
                             (attr (a7-cv-attribute
                                    (nth p (nth 1 (a7-verifier-statements
                                                   issuers request
                                                   (a7-parse-presentation presentation issuers
                                                                          request))))))))
            :in-theory (theory 'minimal-theory)))))

;; DR-TOP (b): the validity period; pack_date(t) <= mf[j_last] and mf[j_first] <= pack_date(t),
;; or a logarithm of (B) for one of the two entries.
(local
 (defthm dr-top-validity-of-valid
   (let* ((parsed (a7-parse-presentation presentation issuers request))
          ;; p1: the entry on a_last, params_1 = encode_date_params(t, NONE)
          (pe1 (nth p1 (a7-req-plugins request)))
          ;; p2: the entry on a_first, params_2 = encode_date_params(NONE, t)
          (pe2 (nth p2 (a7-req-plugins request)))
          ;; credential k (A.7.3.7.6 b): both entries name it)
          (ip (nth k issuers))
          (schema (a7-ip-schema ip))
          (pc (nth k (nth 0 parsed)))
          (pk (a7-ip-pk ip))
          (header (a7-credential-header ip))
          (values (a7-pc-disclosed pc))
          (types (a7-schema-message-types schema))
          (states (a7-disclosure-states request k schema))
          (c-idx (nth 0 (a7-message-indexes request k schema)))
          (l (len states))
          (d-idx (car (mm-disclosure-indexes states l)))
          (ds (mm-messages-to-scalars values (mm-select types d-idx) *mm-api-id*))
          (pr1 (octets-to-proof bbs1))
          (pr2 (octets-to-proof bbs2))
          (mf (cd10-full-scalars ds d-idx (cd10-extract-m pr1 pr2) l))
          (gens (mm-commitment-generators *mm-api-id*))
          (y0 (nth 0 gens))
          (y1 (nth 1 gens))
          ;; entry p1 (range pair rp1, rp2)
          (view1 (nth p1 (nth 1 (a7-verifier-statements issuers request parsed))))
          (setup1 (dr-date-range-setup (a7-cv-attribute view1) (a7-pe-params pe1)))
          (lo1 (nth 0 setup1))
          (hi1 (nth 1 setup1))
          (found1 (a7-find-attribute schema (a7-pe-attribute pe1)))
          (j1 (car (a7-found-idx found1)))
          (m1 (nth j1 mf))
          (s1 (nth (cd7-position c-idx j1) (cd10-extract-s pr1 pr2)))
          (bs1 (rp-range-bases (- hi1 lo1)))
          (t11 (rp-parse-proof rp1 (len bs1)))
          (t12 (rp-parse-proof rp2 (len bs1)))
          (w1 (rp-extract (nth 0 t11) (nth 0 t12) (nth 2 t11) (nth 2 t12)))
          ;; entry p2 (range pair rp3, rp4)
          (view2 (nth p2 (nth 1 (a7-verifier-statements issuers request parsed))))
          (setup2 (dr-date-range-setup (a7-cv-attribute view2) (a7-pe-params pe2)))
          (lo2 (nth 0 setup2))
          (hi2 (nth 1 setup2))
          (found2 (a7-find-attribute schema (a7-pe-attribute pe2)))
          (j2 (car (a7-found-idx found2)))
          (m2 (nth j2 mf))
          (s2 (nth (cd7-position c-idx j2) (cd10-extract-s pr1 pr2)))
          (bs2 (rp-range-bases (- hi2 lo2)))
          (t21 (rp-parse-proof rp3 (len bs2)))
          (t22 (rp-parse-proof rp4 (len bs2)))
          (w2 (rp-extract (nth 0 t21) (nth 0 t22) (nth 2 t21) (nth 2 t22))))
     (implies (and (a7-valid-schemas issuers)
                   (member-equal *dr-plugin-id* registry)
                   (not (mm-failp (a7-verify-presentation registry issuers request presentation)))
                   (natp p1)
                   (< p1 (len (a7-req-plugins request)))
                   (natp p2)
                   (< p2 (len (a7-req-plugins request)))
                   (equal (a7-pe-plugin-id pe1) *dr-plugin-id*)
                   (equal (a7-pe-plugin-id pe2) *dr-plugin-id*)
                   (equal (a7-pe-credential pe1) k)
                   (equal (a7-pe-credential pe2) k)
                   ;; t is a date (the type of a bound of encode_date_params)
                   (dr-grid-date-p tt)
                   (equal (a7-pe-params pe1) (dr-encode-date-params tt :none))
                   (equal (a7-pe-params pe2) (dr-encode-date-params :none tt))
                   ;; A3b: one BBS pair, two range pairs
                   (a3b-transcript-pairs-p issuers request presentation p1 bbs1 bbs2 rp1 rp2)
                   (a3b-transcript-pairs-p issuers request presentation p2 bbs1 bbs2 rp3 rp4))
              (and
               ;; (A)
               (cd10-alternatives pk bbs1 bbs2 header values types states
                                  (dlog2 (mm-octets-to-pubkey pk)))
               (or (and (<= (dr-pack-date-of tt) m1) (<= m2 (dr-pack-date-of tt)))
                   (equal (mm-g1-mul y1 (rp-bit-dlog w1)) y0)
                   (equal (mm-g1-mul y1 (cd3-dlog m1 s1 (+ lo1 (rp-v w1 bs1)) (rp-wsum-s w1 bs1)))
                          y0)
                   (equal (mm-g1-mul y1 (rp-bit-dlog w2)) y0)
                   (equal (mm-g1-mul y1 (cd3-dlog m2 s2 (+ lo2 (rp-v w2 bs2)) (rp-wsum-s w2 bs2)))
                          y0)))))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance dt-entry-ge (p p1))
                  (:instance dt-entry-le (p p2) (rp1 rp3) (rp2 rp4)))
            :in-theory (theory 'minimal-theory)))))

;; dr-top-validity without the hypothesis "every schema valid" (verify_presentation
;; runs validate_request, which checks it, A.7.1.6).
(defthm dr-top-validity
  (let* ((parsed (a7-parse-presentation presentation issuers request))
         ;; p1: the entry on a_last, params_1 = encode_date_params(t, NONE)
         (pe1 (nth p1 (a7-req-plugins request)))
         ;; p2: the entry on a_first, params_2 = encode_date_params(NONE, t)
         (pe2 (nth p2 (a7-req-plugins request)))
         ;; credential k (A.7.3.7.6 b): both entries name it)
         (ip (nth k issuers))
         (schema (a7-ip-schema ip))
         (pc (nth k (nth 0 parsed)))
         (pk (a7-ip-pk ip))
         (header (a7-credential-header ip))
         (values (a7-pc-disclosed pc))
         (types (a7-schema-message-types schema))
         (states (a7-disclosure-states request k schema))
         (c-idx (nth 0 (a7-message-indexes request k schema)))
         (l (len states))
         (d-idx (car (mm-disclosure-indexes states l)))
         (ds (mm-messages-to-scalars values (mm-select types d-idx) *mm-api-id*))
         (pr1 (octets-to-proof bbs1))
         (pr2 (octets-to-proof bbs2))
         (mf (cd10-full-scalars ds d-idx (cd10-extract-m pr1 pr2) l))
         (gens (mm-commitment-generators *mm-api-id*))
         (y0 (nth 0 gens))
         (y1 (nth 1 gens))
         ;; entry p1 (range pair rp1, rp2)
         (view1 (nth p1 (nth 1 (a7-verifier-statements issuers request parsed))))
         (setup1 (dr-date-range-setup (a7-cv-attribute view1) (a7-pe-params pe1)))
         (lo1 (nth 0 setup1))
         (hi1 (nth 1 setup1))
         (found1 (a7-find-attribute schema (a7-pe-attribute pe1)))
         (j1 (car (a7-found-idx found1)))
         (m1 (nth j1 mf))
         (s1 (nth (cd7-position c-idx j1) (cd10-extract-s pr1 pr2)))
         (bs1 (rp-range-bases (- hi1 lo1)))
         (t11 (rp-parse-proof rp1 (len bs1)))
         (t12 (rp-parse-proof rp2 (len bs1)))
         (w1 (rp-extract (nth 0 t11) (nth 0 t12) (nth 2 t11) (nth 2 t12)))
         ;; entry p2 (range pair rp3, rp4)
         (view2 (nth p2 (nth 1 (a7-verifier-statements issuers request parsed))))
         (setup2 (dr-date-range-setup (a7-cv-attribute view2) (a7-pe-params pe2)))
         (lo2 (nth 0 setup2))
         (hi2 (nth 1 setup2))
         (found2 (a7-find-attribute schema (a7-pe-attribute pe2)))
         (j2 (car (a7-found-idx found2)))
         (m2 (nth j2 mf))
         (s2 (nth (cd7-position c-idx j2) (cd10-extract-s pr1 pr2)))
         (bs2 (rp-range-bases (- hi2 lo2)))
         (t21 (rp-parse-proof rp3 (len bs2)))
         (t22 (rp-parse-proof rp4 (len bs2)))
         (w2 (rp-extract (nth 0 t21) (nth 0 t22) (nth 2 t21) (nth 2 t22))))
    (implies (and (member-equal *dr-plugin-id* registry)
                  (not (mm-failp (a7-verify-presentation registry issuers request presentation)))
                  (natp p1)
                  (< p1 (len (a7-req-plugins request)))
                  (natp p2)
                  (< p2 (len (a7-req-plugins request)))
                  (equal (a7-pe-plugin-id pe1) *dr-plugin-id*)
                  (equal (a7-pe-plugin-id pe2) *dr-plugin-id*)
                  (equal (a7-pe-credential pe1) k)
                  (equal (a7-pe-credential pe2) k)
                  ;; t is a date (the type of a bound of encode_date_params)
                  (dr-grid-date-p tt)
                  (equal (a7-pe-params pe1) (dr-encode-date-params tt :none))
                  (equal (a7-pe-params pe2) (dr-encode-date-params :none tt))
                  ;; A3b: one BBS pair, two range pairs
                  (a3b-transcript-pairs-p issuers request presentation p1 bbs1 bbs2 rp1 rp2)
                  (a3b-transcript-pairs-p issuers request presentation p2 bbs1 bbs2 rp3 rp4))
             (and
              ;; (A)
              (cd10-alternatives pk bbs1 bbs2 header values types states
                                 (dlog2 (mm-octets-to-pubkey pk)))
              (or (and (<= (dr-pack-date-of tt) m1) (<= m2 (dr-pack-date-of tt)))
                  (equal (mm-g1-mul y1 (rp-bit-dlog w1)) y0)
                  (equal (mm-g1-mul y1 (cd3-dlog m1 s1 (+ lo1 (rp-v w1 bs1)) (rp-wsum-s w1 bs1)))
                         y0)
                  (equal (mm-g1-mul y1 (rp-bit-dlog w2)) y0)
                  (equal (mm-g1-mul y1 (cd3-dlog m2 s2 (+ lo2 (rp-v w2 bs2)) (rp-wsum-s w2 bs2)))
                         y0)))))
  :rule-classes nil
  :hints (("Goal" :use (dr-top-validity-of-valid
                        dt-accept-facts
                        ev-valid-schemas-of-validate-request)
           :in-theory (theory 'minimal-theory))))

;; (C)'s date facts for one entry, the credential K named.
(local
(defthm dt-date-entry-k
  (let* ((parsed (a7-parse-presentation presentation issuers request))
          (pe (nth p (a7-req-plugins request)))
          (ip (nth k issuers))
          (schema (a7-ip-schema ip))
          (pc (nth k (nth 0 parsed)))
          (values (a7-pc-disclosed pc))
          (types (a7-schema-message-types schema))
          (states (a7-disclosure-states request k schema))
          (found (a7-find-attribute schema (a7-pe-attribute pe)))
          (pos (a7-found-pos found))
          (j (car (a7-found-idx found)))
          (l (len states))
          (d-idx (car (mm-disclosure-indexes states l)))
          (ds (mm-messages-to-scalars values (mm-select types d-idx) *mm-api-id*))
          (pr1 (octets-to-proof bbs1))
          (pr2 (octets-to-proof bbs2))
          (mf (cd10-full-scalars ds d-idx (cd10-extract-m pr1 pr2) l))
          (m (nth j mf))
          ;; the issued credential and the date of the attribute
          (cred (a7-issue handlers sk ip issued-values))
          (date (dr-date-from-iso (nth pos issued-values))))
     (implies (and (a7-valid-schemas issuers)
                   (equal (a7-pe-credential pe) k)
                   (member-equal *dr-plugin-id* registry)
                   (not (mm-failp (a7-verify-presentation registry issuers request presentation)))
                   (natp p)
                   (< p (len (a7-req-plugins request)))
                   (equal (a7-pe-plugin-id pe) *dr-plugin-id*)
                   (a3b-transcript-pairs-p issuers request presentation p bbs1 bbs2 rp1 rp2)
                   ;; mf is the scalar vector of the messages of a credential that issue returned
                   (not (mm-failp cred))
                   (equal mf (mm-messages-to-scalars (a7-cred-messages cred) types *mm-api-id*))
                   ;; values[pos] is an octet string (A.7.1.5; representation)
                   (mm-octetsp (nth pos issued-values)))
               (and (dr-real-date-p date)
                   (equal (nth pos issued-values) (dr-iso-of date))
                   (equal (dr-pack-date-of date) m))))
   :rule-classes nil
   :hints (("Goal" :use dt-calendar-step-k :in-theory (theory 'minimal-theory)))))

;; The calendar reading of (b)'s disjunction (DR-1 (a): pack_date is the calendar order).
(local
 (defthm dt-validity-calendar-abstract
   (implies (and (or (and (<= (dr-pack-date-of tt) m1) (<= m2 (dr-pack-date-of tt)))
                     l1 l2 l3 l4)
                 (equal (dr-pack-date-of last) m1)
                 (equal (dr-pack-date-of first) m2)
                 (dr-real-date-p last) (dr-real-date-p first) (dr-grid-date-p tt))
            (or (and (dr-date<= first tt) (dr-date<= tt last))
                l1 l2 l3 l4))
   :rule-classes nil
   :hints (("Goal" :use ((:instance dr-1-pack-order (a first) (b tt))
                         (:instance dr-1-pack-order (a tt) (b last)))
            :in-theory (union-theories (theory 'minimal-theory) '(dr-real-date-p))))))

;; DR-TOP (b) with (C) for both attributes: first <= t <= last as calendar dates, or a
;; logarithm of (B) for one of the two entries.
(local
 (defthm dr-top-validity-calendar-of-valid
   (let* ((parsed (a7-parse-presentation presentation issuers request))
          ;; p1: the entry on a_last, params_1 = encode_date_params(t, NONE)
          (pe1 (nth p1 (a7-req-plugins request)))
          ;; p2: the entry on a_first, params_2 = encode_date_params(NONE, t)
          (pe2 (nth p2 (a7-req-plugins request)))
          ;; credential k (A.7.3.7.6 b): both entries name it)
          (ip (nth k issuers))
          (schema (a7-ip-schema ip))
          (pc (nth k (nth 0 parsed)))
          (pk (a7-ip-pk ip))
          (header (a7-credential-header ip))
          (values (a7-pc-disclosed pc))
          (types (a7-schema-message-types schema))
          (states (a7-disclosure-states request k schema))
          (c-idx (nth 0 (a7-message-indexes request k schema)))
          (l (len states))
          (d-idx (car (mm-disclosure-indexes states l)))
          (ds (mm-messages-to-scalars values (mm-select types d-idx) *mm-api-id*))
          (pr1 (octets-to-proof bbs1))
          (pr2 (octets-to-proof bbs2))
          (mf (cd10-full-scalars ds d-idx (cd10-extract-m pr1 pr2) l))
          (gens (mm-commitment-generators *mm-api-id*))
          (y0 (nth 0 gens))
          (y1 (nth 1 gens))
          ;; entry p1 (range pair rp1, rp2)
          (view1 (nth p1 (nth 1 (a7-verifier-statements issuers request parsed))))
          (setup1 (dr-date-range-setup (a7-cv-attribute view1) (a7-pe-params pe1)))
          (lo1 (nth 0 setup1))
          (hi1 (nth 1 setup1))
          (found1 (a7-find-attribute schema (a7-pe-attribute pe1)))
          (j1 (car (a7-found-idx found1)))
          (m1 (nth j1 mf))
          (s1 (nth (cd7-position c-idx j1) (cd10-extract-s pr1 pr2)))
          (bs1 (rp-range-bases (- hi1 lo1)))
          (t11 (rp-parse-proof rp1 (len bs1)))
          (t12 (rp-parse-proof rp2 (len bs1)))
          (w1 (rp-extract (nth 0 t11) (nth 0 t12) (nth 2 t11) (nth 2 t12)))
          ;; entry p2 (range pair rp3, rp4)
          (view2 (nth p2 (nth 1 (a7-verifier-statements issuers request parsed))))
          (setup2 (dr-date-range-setup (a7-cv-attribute view2) (a7-pe-params pe2)))
          (lo2 (nth 0 setup2))
          (hi2 (nth 1 setup2))
          (found2 (a7-find-attribute schema (a7-pe-attribute pe2)))
          (j2 (car (a7-found-idx found2)))
          (m2 (nth j2 mf))
          (s2 (nth (cd7-position c-idx j2) (cd10-extract-s pr1 pr2)))
          (bs2 (rp-range-bases (- hi2 lo2)))
          (t21 (rp-parse-proof rp3 (len bs2)))
          (t22 (rp-parse-proof rp4 (len bs2)))
          (w2 (rp-extract (nth 0 t21) (nth 0 t22) (nth 2 t21) (nth 2 t22)))
          ;; the issued credential and the dates of the two attributes
          (cred (a7-issue handlers sk ip issued-values))
          (last (dr-date-from-iso (nth (a7-found-pos found1) issued-values)))
          (first (dr-date-from-iso (nth (a7-found-pos found2) issued-values))))
     (implies (and (a7-valid-schemas issuers)
                   (member-equal *dr-plugin-id* registry)
                   (not (mm-failp (a7-verify-presentation registry issuers request presentation)))
                   (natp p1)
                   (< p1 (len (a7-req-plugins request)))
                   (natp p2)
                   (< p2 (len (a7-req-plugins request)))
                   (equal (a7-pe-plugin-id pe1) *dr-plugin-id*)
                   (equal (a7-pe-plugin-id pe2) *dr-plugin-id*)
                   (equal (a7-pe-credential pe1) k)
                   (equal (a7-pe-credential pe2) k)
                   ;; t is a date (the type of a bound of encode_date_params)
                   (dr-grid-date-p tt)
                   (equal (a7-pe-params pe1) (dr-encode-date-params tt :none))
                   (equal (a7-pe-params pe2) (dr-encode-date-params :none tt))
                   ;; A3b: one BBS pair, two range pairs
                   (a3b-transcript-pairs-p issuers request presentation p1 bbs1 bbs2 rp1 rp2)
                   (a3b-transcript-pairs-p issuers request presentation p2 bbs1 bbs2 rp3 rp4)
                   ;; mf is the scalar vector of the messages of a credential that issue returned
                   (not (mm-failp cred))
                   (equal mf (mm-messages-to-scalars (a7-cred-messages cred) types *mm-api-id*))
                   ;; values[pos] is an octet string at both positions (A.7.1.5)
                   (mm-octetsp (nth (a7-found-pos found1) issued-values))
                   (mm-octetsp (nth (a7-found-pos found2) issued-values)))
              (and
               ;; (A)
               (cd10-alternatives pk bbs1 bbs2 header values types states
                                  (dlog2 (mm-octets-to-pubkey pk)))
               ;; (C) for both attributes
               (dr-real-date-p last)
               (equal (nth (a7-found-pos found1) issued-values) (dr-iso-of last))
               (equal (dr-pack-date-of last) m1)
               (dr-real-date-p first)
               (equal (nth (a7-found-pos found2) issued-values) (dr-iso-of first))
               (equal (dr-pack-date-of first) m2)
               (or (and (dr-date<= first tt) (dr-date<= tt last))
                   (equal (mm-g1-mul y1 (rp-bit-dlog w1)) y0)
                   (equal (mm-g1-mul y1 (cd3-dlog m1 s1 (+ lo1 (rp-v w1 bs1)) (rp-wsum-s w1 bs1)))
                          y0)
                   (equal (mm-g1-mul y1 (rp-bit-dlog w2)) y0)
                   (equal (mm-g1-mul y1 (cd3-dlog m2 s2 (+ lo2 (rp-v w2 bs2)) (rp-wsum-s w2 bs2)))
                          y0)))))
   :rule-classes nil
   :hints (("Goal"
            :use (dr-top-validity
                  (:instance dt-date-entry-k (p p1) (rp1 rp1) (rp2 rp2))
                  (:instance dt-date-entry-k (p p2) (rp1 rp3) (rp2 rp4))
                  (:instance dt-validity-calendar-abstract
                             (last (dr-date-from-iso
                                    (nth (a7-found-pos (a7-find-attribute
                                                        (a7-ip-schema (nth k issuers))
                                                        (a7-pe-attribute
                                                         (nth p1 (a7-req-plugins request)))))
                                         issued-values)))
                             (first (dr-date-from-iso
                                     (nth (a7-found-pos (a7-find-attribute
                                                         (a7-ip-schema (nth k issuers))
                                                         (a7-pe-attribute
                                                          (nth p2 (a7-req-plugins request)))))
                                          issued-values)))
                             (m1 (nth (car (a7-found-idx (a7-find-attribute (a7-ip-schema (nth k issuers)) (a7-pe-attribute (nth p1 (a7-req-plugins request)))))) (cd10-full-scalars (mm-messages-to-scalars (a7-pc-disclosed (nth k (nth 0 (a7-parse-presentation presentation issuers request)))) (mm-select (a7-schema-message-types (a7-ip-schema (nth k issuers))) (car (mm-disclosure-indexes (a7-disclosure-states request k (a7-ip-schema (nth k issuers))) (len (a7-disclosure-states request k (a7-ip-schema (nth k issuers))))))) *mm-api-id*) (car (mm-disclosure-indexes (a7-disclosure-states request k (a7-ip-schema (nth k issuers))) (len (a7-disclosure-states request k (a7-ip-schema (nth k issuers)))))) (cd10-extract-m (octets-to-proof bbs1) (octets-to-proof bbs2)) (len (a7-disclosure-states request k (a7-ip-schema (nth k issuers))))))) (m2 (nth (car (a7-found-idx (a7-find-attribute (a7-ip-schema (nth k issuers)) (a7-pe-attribute (nth p2 (a7-req-plugins request)))))) (cd10-full-scalars (mm-messages-to-scalars (a7-pc-disclosed (nth k (nth 0 (a7-parse-presentation presentation issuers request)))) (mm-select (a7-schema-message-types (a7-ip-schema (nth k issuers))) (car (mm-disclosure-indexes (a7-disclosure-states request k (a7-ip-schema (nth k issuers))) (len (a7-disclosure-states request k (a7-ip-schema (nth k issuers))))))) *mm-api-id*) (car (mm-disclosure-indexes (a7-disclosure-states request k (a7-ip-schema (nth k issuers))) (len (a7-disclosure-states request k (a7-ip-schema (nth k issuers)))))) (cd10-extract-m (octets-to-proof bbs1) (octets-to-proof bbs2)) (len (a7-disclosure-states request k (a7-ip-schema (nth k issuers)))))))
                             (l1 (equal (mm-g1-mul (nth 1 (mm-commitment-generators *mm-api-id*)) (rp-bit-dlog (rp-extract (nth 0 (rp-parse-proof rp1 (len (rp-range-bases (- (nth 1 (dr-date-range-setup (a7-cv-attribute (nth p1 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p1 (a7-req-plugins request))))) (nth 0 (dr-date-range-setup (a7-cv-attribute (nth p1 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p1 (a7-req-plugins request)))))))))) (nth 0 (rp-parse-proof rp2 (len (rp-range-bases (- (nth 1 (dr-date-range-setup (a7-cv-attribute (nth p1 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p1 (a7-req-plugins request))))) (nth 0 (dr-date-range-setup (a7-cv-attribute (nth p1 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p1 (a7-req-plugins request)))))))))) (nth 2 (rp-parse-proof rp1 (len (rp-range-bases (- (nth 1 (dr-date-range-setup (a7-cv-attribute (nth p1 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p1 (a7-req-plugins request))))) (nth 0 (dr-date-range-setup (a7-cv-attribute (nth p1 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p1 (a7-req-plugins request)))))))))) (nth 2 (rp-parse-proof rp2 (len (rp-range-bases (- (nth 1 (dr-date-range-setup (a7-cv-attribute (nth p1 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p1 (a7-req-plugins request))))) (nth 0 (dr-date-range-setup (a7-cv-attribute (nth p1 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p1 (a7-req-plugins request))))))))))))) (nth 0 (mm-commitment-generators *mm-api-id*)))) (l2 (equal (mm-g1-mul (nth 1 (mm-commitment-generators *mm-api-id*)) (cd3-dlog (nth (car (a7-found-idx (a7-find-attribute (a7-ip-schema (nth k issuers)) (a7-pe-attribute (nth p1 (a7-req-plugins request)))))) (cd10-full-scalars (mm-messages-to-scalars (a7-pc-disclosed (nth k (nth 0 (a7-parse-presentation presentation issuers request)))) (mm-select (a7-schema-message-types (a7-ip-schema (nth k issuers))) (car (mm-disclosure-indexes (a7-disclosure-states request k (a7-ip-schema (nth k issuers))) (len (a7-disclosure-states request k (a7-ip-schema (nth k issuers))))))) *mm-api-id*) (car (mm-disclosure-indexes (a7-disclosure-states request k (a7-ip-schema (nth k issuers))) (len (a7-disclosure-states request k (a7-ip-schema (nth k issuers)))))) (cd10-extract-m (octets-to-proof bbs1) (octets-to-proof bbs2)) (len (a7-disclosure-states request k (a7-ip-schema (nth k issuers)))))) (nth (cd7-position (nth 0 (a7-message-indexes request k (a7-ip-schema (nth k issuers)))) (car (a7-found-idx (a7-find-attribute (a7-ip-schema (nth k issuers)) (a7-pe-attribute (nth p1 (a7-req-plugins request))))))) (cd10-extract-s (octets-to-proof bbs1) (octets-to-proof bbs2))) (+ (nth 0 (dr-date-range-setup (a7-cv-attribute (nth p1 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p1 (a7-req-plugins request))))) (rp-v (rp-extract (nth 0 (rp-parse-proof rp1 (len (rp-range-bases (- (nth 1 (dr-date-range-setup (a7-cv-attribute (nth p1 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p1 (a7-req-plugins request))))) (nth 0 (dr-date-range-setup (a7-cv-attribute (nth p1 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p1 (a7-req-plugins request)))))))))) (nth 0 (rp-parse-proof rp2 (len (rp-range-bases (- (nth 1 (dr-date-range-setup (a7-cv-attribute (nth p1 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p1 (a7-req-plugins request))))) (nth 0 (dr-date-range-setup (a7-cv-attribute (nth p1 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p1 (a7-req-plugins request)))))))))) (nth 2 (rp-parse-proof rp1 (len (rp-range-bases (- (nth 1 (dr-date-range-setup (a7-cv-attribute (nth p1 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p1 (a7-req-plugins request))))) (nth 0 (dr-date-range-setup (a7-cv-attribute (nth p1 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p1 (a7-req-plugins request)))))))))) (nth 2 (rp-parse-proof rp2 (len (rp-range-bases (- (nth 1 (dr-date-range-setup (a7-cv-attribute (nth p1 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p1 (a7-req-plugins request))))) (nth 0 (dr-date-range-setup (a7-cv-attribute (nth p1 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p1 (a7-req-plugins request))))))))))) (rp-range-bases (- (nth 1 (dr-date-range-setup (a7-cv-attribute (nth p1 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p1 (a7-req-plugins request))))) (nth 0 (dr-date-range-setup (a7-cv-attribute (nth p1 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p1 (a7-req-plugins request))))))))) (rp-wsum-s (rp-extract (nth 0 (rp-parse-proof rp1 (len (rp-range-bases (- (nth 1 (dr-date-range-setup (a7-cv-attribute (nth p1 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p1 (a7-req-plugins request))))) (nth 0 (dr-date-range-setup (a7-cv-attribute (nth p1 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p1 (a7-req-plugins request)))))))))) (nth 0 (rp-parse-proof rp2 (len (rp-range-bases (- (nth 1 (dr-date-range-setup (a7-cv-attribute (nth p1 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p1 (a7-req-plugins request))))) (nth 0 (dr-date-range-setup (a7-cv-attribute (nth p1 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p1 (a7-req-plugins request)))))))))) (nth 2 (rp-parse-proof rp1 (len (rp-range-bases (- (nth 1 (dr-date-range-setup (a7-cv-attribute (nth p1 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p1 (a7-req-plugins request))))) (nth 0 (dr-date-range-setup (a7-cv-attribute (nth p1 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p1 (a7-req-plugins request)))))))))) (nth 2 (rp-parse-proof rp2 (len (rp-range-bases (- (nth 1 (dr-date-range-setup (a7-cv-attribute (nth p1 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p1 (a7-req-plugins request))))) (nth 0 (dr-date-range-setup (a7-cv-attribute (nth p1 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p1 (a7-req-plugins request))))))))))) (rp-range-bases (- (nth 1 (dr-date-range-setup (a7-cv-attribute (nth p1 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p1 (a7-req-plugins request))))) (nth 0 (dr-date-range-setup (a7-cv-attribute (nth p1 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p1 (a7-req-plugins request)))))))))) (nth 0 (mm-commitment-generators *mm-api-id*)))) (l3 (equal (mm-g1-mul (nth 1 (mm-commitment-generators *mm-api-id*)) (rp-bit-dlog (rp-extract (nth 0 (rp-parse-proof rp3 (len (rp-range-bases (- (nth 1 (dr-date-range-setup (a7-cv-attribute (nth p2 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p2 (a7-req-plugins request))))) (nth 0 (dr-date-range-setup (a7-cv-attribute (nth p2 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p2 (a7-req-plugins request)))))))))) (nth 0 (rp-parse-proof rp4 (len (rp-range-bases (- (nth 1 (dr-date-range-setup (a7-cv-attribute (nth p2 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p2 (a7-req-plugins request))))) (nth 0 (dr-date-range-setup (a7-cv-attribute (nth p2 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p2 (a7-req-plugins request)))))))))) (nth 2 (rp-parse-proof rp3 (len (rp-range-bases (- (nth 1 (dr-date-range-setup (a7-cv-attribute (nth p2 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p2 (a7-req-plugins request))))) (nth 0 (dr-date-range-setup (a7-cv-attribute (nth p2 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p2 (a7-req-plugins request)))))))))) (nth 2 (rp-parse-proof rp4 (len (rp-range-bases (- (nth 1 (dr-date-range-setup (a7-cv-attribute (nth p2 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p2 (a7-req-plugins request))))) (nth 0 (dr-date-range-setup (a7-cv-attribute (nth p2 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p2 (a7-req-plugins request))))))))))))) (nth 0 (mm-commitment-generators *mm-api-id*)))) (l4 (equal (mm-g1-mul (nth 1 (mm-commitment-generators *mm-api-id*)) (cd3-dlog (nth (car (a7-found-idx (a7-find-attribute (a7-ip-schema (nth k issuers)) (a7-pe-attribute (nth p2 (a7-req-plugins request)))))) (cd10-full-scalars (mm-messages-to-scalars (a7-pc-disclosed (nth k (nth 0 (a7-parse-presentation presentation issuers request)))) (mm-select (a7-schema-message-types (a7-ip-schema (nth k issuers))) (car (mm-disclosure-indexes (a7-disclosure-states request k (a7-ip-schema (nth k issuers))) (len (a7-disclosure-states request k (a7-ip-schema (nth k issuers))))))) *mm-api-id*) (car (mm-disclosure-indexes (a7-disclosure-states request k (a7-ip-schema (nth k issuers))) (len (a7-disclosure-states request k (a7-ip-schema (nth k issuers)))))) (cd10-extract-m (octets-to-proof bbs1) (octets-to-proof bbs2)) (len (a7-disclosure-states request k (a7-ip-schema (nth k issuers)))))) (nth (cd7-position (nth 0 (a7-message-indexes request k (a7-ip-schema (nth k issuers)))) (car (a7-found-idx (a7-find-attribute (a7-ip-schema (nth k issuers)) (a7-pe-attribute (nth p2 (a7-req-plugins request))))))) (cd10-extract-s (octets-to-proof bbs1) (octets-to-proof bbs2))) (+ (nth 0 (dr-date-range-setup (a7-cv-attribute (nth p2 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p2 (a7-req-plugins request))))) (rp-v (rp-extract (nth 0 (rp-parse-proof rp3 (len (rp-range-bases (- (nth 1 (dr-date-range-setup (a7-cv-attribute (nth p2 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p2 (a7-req-plugins request))))) (nth 0 (dr-date-range-setup (a7-cv-attribute (nth p2 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p2 (a7-req-plugins request)))))))))) (nth 0 (rp-parse-proof rp4 (len (rp-range-bases (- (nth 1 (dr-date-range-setup (a7-cv-attribute (nth p2 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p2 (a7-req-plugins request))))) (nth 0 (dr-date-range-setup (a7-cv-attribute (nth p2 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p2 (a7-req-plugins request)))))))))) (nth 2 (rp-parse-proof rp3 (len (rp-range-bases (- (nth 1 (dr-date-range-setup (a7-cv-attribute (nth p2 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p2 (a7-req-plugins request))))) (nth 0 (dr-date-range-setup (a7-cv-attribute (nth p2 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p2 (a7-req-plugins request)))))))))) (nth 2 (rp-parse-proof rp4 (len (rp-range-bases (- (nth 1 (dr-date-range-setup (a7-cv-attribute (nth p2 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p2 (a7-req-plugins request))))) (nth 0 (dr-date-range-setup (a7-cv-attribute (nth p2 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p2 (a7-req-plugins request))))))))))) (rp-range-bases (- (nth 1 (dr-date-range-setup (a7-cv-attribute (nth p2 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p2 (a7-req-plugins request))))) (nth 0 (dr-date-range-setup (a7-cv-attribute (nth p2 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p2 (a7-req-plugins request))))))))) (rp-wsum-s (rp-extract (nth 0 (rp-parse-proof rp3 (len (rp-range-bases (- (nth 1 (dr-date-range-setup (a7-cv-attribute (nth p2 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p2 (a7-req-plugins request))))) (nth 0 (dr-date-range-setup (a7-cv-attribute (nth p2 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p2 (a7-req-plugins request)))))))))) (nth 0 (rp-parse-proof rp4 (len (rp-range-bases (- (nth 1 (dr-date-range-setup (a7-cv-attribute (nth p2 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p2 (a7-req-plugins request))))) (nth 0 (dr-date-range-setup (a7-cv-attribute (nth p2 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p2 (a7-req-plugins request)))))))))) (nth 2 (rp-parse-proof rp3 (len (rp-range-bases (- (nth 1 (dr-date-range-setup (a7-cv-attribute (nth p2 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p2 (a7-req-plugins request))))) (nth 0 (dr-date-range-setup (a7-cv-attribute (nth p2 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p2 (a7-req-plugins request)))))))))) (nth 2 (rp-parse-proof rp4 (len (rp-range-bases (- (nth 1 (dr-date-range-setup (a7-cv-attribute (nth p2 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p2 (a7-req-plugins request))))) (nth 0 (dr-date-range-setup (a7-cv-attribute (nth p2 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p2 (a7-req-plugins request))))))))))) (rp-range-bases (- (nth 1 (dr-date-range-setup (a7-cv-attribute (nth p2 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p2 (a7-req-plugins request))))) (nth 0 (dr-date-range-setup (a7-cv-attribute (nth p2 (nth 1 (a7-verifier-statements issuers request (a7-parse-presentation presentation issuers request))))) (a7-pe-params (nth p2 (a7-req-plugins request)))))))))) (nth 0 (mm-commitment-generators *mm-api-id*))))))
            :in-theory (theory 'minimal-theory)))))

;; dr-top-validity-calendar without the hypothesis "every schema valid" (verify_presentation
;; runs validate_request, which checks it, A.7.1.6).
(defthm dr-top-validity-calendar
  (let* ((parsed (a7-parse-presentation presentation issuers request))
         ;; p1: the entry on a_last, params_1 = encode_date_params(t, NONE)
         (pe1 (nth p1 (a7-req-plugins request)))
         ;; p2: the entry on a_first, params_2 = encode_date_params(NONE, t)
         (pe2 (nth p2 (a7-req-plugins request)))
         ;; credential k (A.7.3.7.6 b): both entries name it)
         (ip (nth k issuers))
         (schema (a7-ip-schema ip))
         (pc (nth k (nth 0 parsed)))
         (pk (a7-ip-pk ip))
         (header (a7-credential-header ip))
         (values (a7-pc-disclosed pc))
         (types (a7-schema-message-types schema))
         (states (a7-disclosure-states request k schema))
         (c-idx (nth 0 (a7-message-indexes request k schema)))
         (l (len states))
         (d-idx (car (mm-disclosure-indexes states l)))
         (ds (mm-messages-to-scalars values (mm-select types d-idx) *mm-api-id*))
         (pr1 (octets-to-proof bbs1))
         (pr2 (octets-to-proof bbs2))
         (mf (cd10-full-scalars ds d-idx (cd10-extract-m pr1 pr2) l))
         (gens (mm-commitment-generators *mm-api-id*))
         (y0 (nth 0 gens))
         (y1 (nth 1 gens))
         ;; entry p1 (range pair rp1, rp2)
         (view1 (nth p1 (nth 1 (a7-verifier-statements issuers request parsed))))
         (setup1 (dr-date-range-setup (a7-cv-attribute view1) (a7-pe-params pe1)))
         (lo1 (nth 0 setup1))
         (hi1 (nth 1 setup1))
         (found1 (a7-find-attribute schema (a7-pe-attribute pe1)))
         (j1 (car (a7-found-idx found1)))
         (m1 (nth j1 mf))
         (s1 (nth (cd7-position c-idx j1) (cd10-extract-s pr1 pr2)))
         (bs1 (rp-range-bases (- hi1 lo1)))
         (t11 (rp-parse-proof rp1 (len bs1)))
         (t12 (rp-parse-proof rp2 (len bs1)))
         (w1 (rp-extract (nth 0 t11) (nth 0 t12) (nth 2 t11) (nth 2 t12)))
         ;; entry p2 (range pair rp3, rp4)
         (view2 (nth p2 (nth 1 (a7-verifier-statements issuers request parsed))))
         (setup2 (dr-date-range-setup (a7-cv-attribute view2) (a7-pe-params pe2)))
         (lo2 (nth 0 setup2))
         (hi2 (nth 1 setup2))
         (found2 (a7-find-attribute schema (a7-pe-attribute pe2)))
         (j2 (car (a7-found-idx found2)))
         (m2 (nth j2 mf))
         (s2 (nth (cd7-position c-idx j2) (cd10-extract-s pr1 pr2)))
         (bs2 (rp-range-bases (- hi2 lo2)))
         (t21 (rp-parse-proof rp3 (len bs2)))
         (t22 (rp-parse-proof rp4 (len bs2)))
         (w2 (rp-extract (nth 0 t21) (nth 0 t22) (nth 2 t21) (nth 2 t22)))
         ;; the issued credential and the dates of the two attributes
         (cred (a7-issue handlers sk ip issued-values))
         (last (dr-date-from-iso (nth (a7-found-pos found1) issued-values)))
         (first (dr-date-from-iso (nth (a7-found-pos found2) issued-values))))
    (implies (and (member-equal *dr-plugin-id* registry)
                  (not (mm-failp (a7-verify-presentation registry issuers request presentation)))
                  (natp p1)
                  (< p1 (len (a7-req-plugins request)))
                  (natp p2)
                  (< p2 (len (a7-req-plugins request)))
                  (equal (a7-pe-plugin-id pe1) *dr-plugin-id*)
                  (equal (a7-pe-plugin-id pe2) *dr-plugin-id*)
                  (equal (a7-pe-credential pe1) k)
                  (equal (a7-pe-credential pe2) k)
                  ;; t is a date (the type of a bound of encode_date_params)
                  (dr-grid-date-p tt)
                  (equal (a7-pe-params pe1) (dr-encode-date-params tt :none))
                  (equal (a7-pe-params pe2) (dr-encode-date-params :none tt))
                  ;; A3b: one BBS pair, two range pairs
                  (a3b-transcript-pairs-p issuers request presentation p1 bbs1 bbs2 rp1 rp2)
                  (a3b-transcript-pairs-p issuers request presentation p2 bbs1 bbs2 rp3 rp4)
                  ;; mf is the scalar vector of the messages of a credential that issue returned
                  (not (mm-failp cred))
                  (equal mf (mm-messages-to-scalars (a7-cred-messages cred) types *mm-api-id*))
                  ;; values[pos] is an octet string at both positions (A.7.1.5)
                  (mm-octetsp (nth (a7-found-pos found1) issued-values))
                  (mm-octetsp (nth (a7-found-pos found2) issued-values)))
             (and
              ;; (A)
              (cd10-alternatives pk bbs1 bbs2 header values types states
                                 (dlog2 (mm-octets-to-pubkey pk)))
              ;; (C) for both attributes
              (dr-real-date-p last)
              (equal (nth (a7-found-pos found1) issued-values) (dr-iso-of last))
              (equal (dr-pack-date-of last) m1)
              (dr-real-date-p first)
              (equal (nth (a7-found-pos found2) issued-values) (dr-iso-of first))
              (equal (dr-pack-date-of first) m2)
              (or (and (dr-date<= first tt) (dr-date<= tt last))
                  (equal (mm-g1-mul y1 (rp-bit-dlog w1)) y0)
                  (equal (mm-g1-mul y1 (cd3-dlog m1 s1 (+ lo1 (rp-v w1 bs1)) (rp-wsum-s w1 bs1)))
                         y0)
                  (equal (mm-g1-mul y1 (rp-bit-dlog w2)) y0)
                  (equal (mm-g1-mul y1 (cd3-dlog m2 s2 (+ lo2 (rp-v w2 bs2)) (rp-wsum-s w2 bs2)))
                         y0)))))
  :rule-classes nil
  :hints (("Goal" :use (dr-top-validity-calendar-of-valid
                        dt-accept-facts
                        ev-valid-schemas-of-validate-request)
           :in-theory (theory 'minimal-theory))))
