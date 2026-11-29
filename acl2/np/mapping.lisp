; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; NP-3 / MM-6: the gaps of messages_to_scalars (A.6.1.2, gaps a–c) of
; the ETSI profile "BBS with Committed Disclosures" (TS 119 476-2 Annex A): the map is
; pointwise, MM-2 holds at each position separately, and with CD-10 the extracted scalar at a
; position binds the message there, whatever the other positions hold.
;
; The plain-language statement (NP-3 / MM-6):
;   "(i) Pointwise: when messages_to_scalars(messages, message_types, api_id) succeeds, for
;    every i < L its i-th scalar is the one-position map messages_to_scalars((messages[i]),
;    (message_types[i]), api_id), which succeeds: a function of messages[i], message_types[i]
;    and api_id only. (ii) Per position (MM-2 at one index): if two message vectors map
;    successfully under the same message_types and their scalars at i are equal, then
;    messages[i] = messages′[i], or message_types[i] = OCTETS, both are octet strings, they
;    differ, and hash_to_scalar collides on them under map_dst = api_id ‖
;    "MAP_MSG_TO_SCALAR_AS_HASH_", whatever the other positions. (iii) With CD-10: under the
;    hypotheses of cd10-commitments-open (two proofs that pass ProofVerify's checks and pairing
;    check for the same inputs, with the same init_res and c ≠ c′), for every committed position
;    b < N with t = commitment_indexes[b]: commitment b is Y_0·mf[t] + Y_1·s_b with the
;    extracted full scalar vector mf (cd10-full-scalars) and opening s_b, and any two message
;    vectors with the proof's message_types whose maps succeed and whose scalars at t both equal
;    mf[t] agree at t or give (ii)'s explicit collision at t, whatever the values at other
;    positions."
;
; Theorems: np3-pointwise (i), np3-position-binding (ii), np3-extracted-position-binding (iii),
; the conjunction of cd10-commitments-open (cd10/extraction.lisp) and (ii) at t.

(in-package "ETSI-CD")

(include-book "../cd10/extraction")

;; ---------------------------------------------------------------------------------------------
;; Lemmas

;; A successful map is its loop.
(local
 (defthm np3-map-is-loop
   (implies (not (mm-failp (mm-messages-to-scalars messages message-types api-id)))
            (equal (mm-messages-to-scalars messages message-types api-id)
                   (mm-messages-to-scalars-loop messages message-types (mm-map-dst api-id))))
   :rule-classes nil
   :hints (("Goal" :in-theory (enable mm-messages-to-scalars)))))

;; The one-position map of an accepted message.
(local
 (defthm np3-singleton-map
   (implies (and (mm-message-matches-type m ty)
                 (or (not (equal ty :octets))
                     (<= (len (mm-map-dst api-id)) 255)))
            (equal (mm-messages-to-scalars (list m) (list ty) api-id)
                   (list (mm-map-message m ty (mm-map-dst api-id)))))
   :rule-classes nil
   :hints (("Goal" :in-theory (enable mm-messages-to-scalars mm-message-matches-type
                                      mm-map-message mm-valid-message-types)))))

;; (i) The i-th scalar is the one-position map of the i-th message and type.
(defthm np3-pointwise
  (let ((scalars (mm-messages-to-scalars messages message-types api-id)))
    (implies (and (not (mm-failp scalars))
                  (natp i)
                  (< i (len messages)))
             (equal (mm-messages-to-scalars (list (nth i messages)) (list (nth i message-types))
                                            api-id)
                    (list (nth i scalars)))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance mm-messages-to-scalars-nth)
                        np3-map-is-loop
                        (:instance mm-messages-to-scalars-loop-octets-dst
                                   (types message-types) (map-dst (mm-map-dst api-id)))
                        (:instance np3-singleton-map
                                   (m (nth i messages)) (ty (nth i message-types))))
           :in-theory (disable mm-messages-to-scalars-nth mm-messages-to-scalars-loop-octets-dst
                               mm-len-of-map-dst mm-messages-to-scalars
                               mm-messages-to-scalars-loop mm-message-matches-type
                               mm-map-message))))

;; (ii) MM-2 at one position.
(defthm np3-position-binding
  (let ((scalars1 (mm-messages-to-scalars m1 message-types api-id))
        (scalars2 (mm-messages-to-scalars m2 message-types api-id)))
    (implies (and (not (mm-failp scalars1))
                  (not (mm-failp scalars2))
                  (natp i)
                  (< i (len m1))
                  (equal (nth i scalars1) (nth i scalars2)))
             (or (equal (nth i m1) (nth i m2))
                 (and (equal (nth i message-types) :octets)
                      (mm-octetsp (nth i m1))
                      (mm-octetsp (nth i m2))
                      (not (equal (nth i m1) (nth i m2)))
                      (equal (mm-hash-to-scalar (nth i m1) (mm-map-dst api-id))
                             (mm-hash-to-scalar (nth i m2) (mm-map-dst api-id)))))))
  :rule-classes nil
  :hints (("Goal" :use ((:instance mm-messages-to-scalars-nth (messages m1))
                        (:instance mm-messages-to-scalars-nth (messages m2))
                        (:instance mm-messages-to-scalars-shape (messages m1))
                        (:instance mm-messages-to-scalars-shape (messages m2)))
           :in-theory (e/d (mm-message-matches-type mm-map-message)
                           (mm-messages-to-scalars-nth mm-messages-to-scalars-shape
                                                       mm-messages-to-scalars)))))

;; ProofVerify's checks include a valid disclosure pattern.
(local
 (defthm np3-checks-indexes
   (implies (cd10-checks-and-pairing pk proof header ph disclosed-messages commitments
                                     message-types message-disclosures)
            (not (equal (mm-disclosure-indexes message-disclosures (len message-disclosures))
                        :invalid)))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (cd10-checks-and-pairing cd7-verify-checks)
                                   (mm-disclosure-indexes mm-messages-to-scalars
                                    octets-to-proof mm-create-generators
                                    (:e mm-create-generators) mm-commitment-generators
                                    (:e mm-commitment-generators) mm-octets-to-pubkey))))))

;; Under ProofVerify's checks, a commitment index is a natural number.
(local
 (defthm np3-committed-index-natp
   (implies (and (cd10-checks-and-pairing pk proof header ph disclosed-messages commitments
                                          message-types message-disclosures)
                 (natp b)
                 (< b (len (cadr (mm-disclosure-indexes message-disclosures
                                                        (len message-disclosures))))))
            (natp (nth b (cadr (mm-disclosure-indexes message-disclosures
                                                      (len message-disclosures))))))
   :rule-classes nil
   :hints (("Goal" :use (np3-checks-indexes
                         (:instance mm-disclosure-indexes-valid
                                    (l (len message-disclosures)))
                         (:instance mm-valid-indexes-loop-nth
                                    (idx (cadr (mm-disclosure-indexes
                                                message-disclosures
                                                (len message-disclosures))))
                                    (l (len message-disclosures))))
            :in-theory (e/d (mm-valid-indexes)
                            (mm-disclosure-indexes mm-disclosure-indexes-valid
                                                   mm-valid-indexes-loop-nth
                                                   cd10-checks-and-pairing))))))

;; (iii) With CD-10: the commitment at b opens to mf at t = commitment_indexes[b] (CD-10), and
;; the scalar mf[t] binds the message at t (ii).
(defthm np3-extracted-position-binding
  (let* ((l (len message-disclosures))
         (indexes (mm-disclosure-indexes message-disclosures l))
         (disclosed-indexes (car indexes))
         (commitment-indexes (cadr indexes))
         (disclosed-scalars (mm-messages-to-scalars disclosed-messages
                                                    (mm-select message-types disclosed-indexes)
                                                    *mm-api-id*))
         (pr (octets-to-proof proof))
         (pr2 (octets-to-proof proof2))
         (commitment-gens (mm-commitment-generators *mm-api-id*))
         (y0 (nth 0 commitment-gens))
         (y1 (nth 1 commitment-gens))
         ;; the extracted values
         (s (cd10-extract-s pr pr2))
         (mf (cd10-full-scalars disclosed-scalars disclosed-indexes (cd10-extract-m pr pr2) l))
         (tt (nth b commitment-indexes))
         (scalars1 (mm-messages-to-scalars m1 message-types *mm-api-id*))
         (scalars2 (mm-messages-to-scalars m2 message-types *mm-api-id*)))
    (implies (and (cd10-checks-and-pairing pk proof header ph disclosed-messages commitments
                                           message-types message-disclosures)
                  (cd10-checks-and-pairing pk proof2 header ph disclosed-messages commitments
                                           message-types message-disclosures)
                  (equal (cd10-init-res pk proof header disclosed-messages message-types
                                        message-disclosures)
                         (cd10-init-res pk proof2 header disclosed-messages message-types
                                        message-disclosures))
                  (not (equal (nth 10 pr) (nth 10 pr2)))
                  (natp b)
                  (< b (len commitment-indexes)))
             (and
              ;; CD-10: the commitment opens to mf[t]
              (equal (nth b commitments)
                     (mm-g1-add (mm-g1-mul y0 (nth tt mf))
                                (mm-g1-mul y1 (nth b s))))
              ;; (ii) at t: mf[t] binds the message at t
              (implies (and (not (mm-failp scalars1))
                            (not (mm-failp scalars2))
                            (< tt (len m1))
                            (equal (nth tt scalars1) (nth tt mf))
                            (equal (nth tt scalars2) (nth tt mf)))
                       (or (equal (nth tt m1) (nth tt m2))
                           (and (equal (nth tt message-types) :octets)
                                (mm-octetsp (nth tt m1))
                                (mm-octetsp (nth tt m2))
                                (not (equal (nth tt m1) (nth tt m2)))
                                (equal (mm-hash-to-scalar (nth tt m1) (mm-map-dst *mm-api-id*))
                                       (mm-hash-to-scalar (nth tt m2)
                                                          (mm-map-dst *mm-api-id*)))))))))
  :rule-classes nil
  :hints (("Goal" :use (cd10-commitments-open
                        np3-committed-index-natp
                        (:instance np3-position-binding
                                   (i (nth b (cadr (mm-disclosure-indexes
                                                    message-disclosures
                                                    (len message-disclosures)))))
                                   (api-id *mm-api-id*)))
           :in-theory (union-theories (theory 'minimal-theory) '(natp)))))
