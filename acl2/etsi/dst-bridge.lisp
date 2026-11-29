; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; MM-4 bridge: the DSTs and generator inputs that the executable models use are the entries
; of the MM-4 tables (domain-separation.lisp), so the MM-4 distinctness theorems are about
; the tags the models actually hash with.
;
; The models (mm/, SHA-256 suite only) and where their tags are built:
;  - *mm-ciphersuite-id*, *mm-api-id*           mm/hash.lisp        (A.5.1, A.5.2.1)
;  - mm-map-dst                                  mm/messages.lisp    (A.6.1.2)
;  - mm-h2s-dst (CoreSign's e, calculate_domain) mm/core.lisp        (A.5.6.2, A.6.2.3)
;  - mm-create-generators, mm-commitment-generators
;                                                mm/interface.lisp   (A.6.1.1)
; mm-create-generators builds seed_dst, generator_dst and generator_seed from literals inside
; its body; bridge-create-generators-dsts states that the function equals its body with the
; triple create-generators-inputs (domain-separation.lisp) in those roles, for every api_id.
;
; The proof tag proof_challenge_dst = api_id || "COM_DIS_ETSI_PROOF_V1_H2S_" (A.5.2.1) is not
; built by these models: CD-6 (challenge-input.lisp) models c_octs, not the hash call of
; A.5.7.5. Its MM-4 entry is (:etsi-proof-challenge :sha256); cd7/verify.lisp, which models that
; hash call, proves its DST equal to that entry (cd7-proof-dst-is-mm4-entry).

(in-package "ETSI-CD")

(include-book "domain-separation")
(include-book "../mm/interface")

;; The MM-4 entry named NAME.
(defun all-dsts-entry (name)
  (cdr (assoc-equal name *all-dsts*)))

;; A.5.1: the model's ciphersuite_id is the SHA-256 suite's.
(defthm bridge-ciphersuite-id
  (equal *mm-ciphersuite-id* *cs-sha256*)
  :rule-classes nil)

;; A.5.2.1: the model's api_id is this profile's api_id under the SHA-256 suite.
(defthm bridge-api-id
  (equal *mm-api-id* (etsi-api-id *cs-sha256*))
  :rule-classes nil)

;; A.6.1.2: map_dst of the interface, and of BBS's interface (BBS-15 §4.1.2;
;; mm-bbs12-messages-to-scalars, which is mm-bbs15-messages-to-scalars, takes map_dst from
;; mm-map-dst too).
(defthm bridge-map-dst
  (and (equal (mm-map-dst *mm-api-id*)
              (all-dsts-entry '(:etsi-map-msg-to-scalar :sha256)))
       (equal (mm-map-dst (bbs12-api-id *cs-sha256*))
              (all-dsts-entry '(:bbs12-map-msg-to-scalar :sha256))))
  :rule-classes nil)

;; A.5.6.2, A.6.2.3: the DST of CoreSign's e and of calculate_domain.
(defthm bridge-h2s-dst
  (and (equal (mm-h2s-dst *mm-api-id*)
              (all-dsts-entry '(:etsi-h2s :sha256)))
       (equal (mm-h2s-dst (bbs12-api-id *cs-sha256*))
              (all-dsts-entry '(:bbs12-h2s :sha256))))
  :rule-classes nil)

;; A.6.1.1: for every api_id, mm-create-generators uses (seed_dst generator_dst
;; generator_seed) = (create-generators-inputs api_id).
(defthm bridge-create-generators-dsts
  (equal (mm-create-generators count api-id)
         (if (> count (- (expt 2 64) 1))
             :abort
           (let* ((inputs (create-generators-inputs api-id))
                  (seed-dst (first inputs))
                  (generator-dst (second inputs))
                  (generator-seed (third inputs))
                  (v (mm-expand-message-xmd generator-seed seed-dst *mm-expand-len*)))
             (if (eq v :abort)
                 :abort
               (mm-create-generators-loop 1 count v nil seed-dst generator-dst)))))
  :rule-classes nil)

;; A.6.1.1: commitment_generators(api_id) = create_generators(2, "COM_DIS_" || api_id).
(defthm bridge-commitment-generators
  (equal (mm-commitment-generators api-id)
         (mm-create-generators 2 (commitment-api-id api-id)))
  :rule-classes nil)

;; The interface's two derivations (signature generators under *mm-api-id*, commitment
;; generators under "COM_DIS_" || *mm-api-id*) are the MM-4 entries, and their seed_dst and
;; generator_dst are entries of *all-dsts*.
(defthm bridge-generator-inputs
  (let ((sig (create-generators-inputs *mm-api-id*))
        (com (create-generators-inputs (commitment-api-id *mm-api-id*))))
    (and (equal sig (cdr (assoc-equal '(:etsi-signature-generators :sha256)
                                      *generator-derivations*)))
         (equal com (cdr (assoc-equal '(:etsi-commitment-generators :sha256)
                                      *generator-derivations*)))
         (equal (first sig)
                (all-dsts-entry '(:seed-dst (:etsi-signature-generators :sha256))))
         (equal (second sig)
                (all-dsts-entry '(:generator-dst (:etsi-signature-generators :sha256))))
         (equal (first com)
                (all-dsts-entry '(:seed-dst (:etsi-commitment-generators :sha256))))
         (equal (second com)
                (all-dsts-entry '(:generator-dst (:etsi-commitment-generators :sha256))))))
  :rule-classes nil)
