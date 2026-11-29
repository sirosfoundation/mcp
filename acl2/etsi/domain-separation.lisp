; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; MM-4: domain separation of the ETSI profile "BBS with Committed Disclosures"
; (TS 119 476-2 Annex A).
;
; Every domain separation tag (DST) and every create_generators input triple of this profile,
; of BBS-15's interface, of P1's derivation, of KeyGen, of the test-vector streams, and of
; the committed-disclosure plugins (the tags listed in Annex A A.7), under both ciphersuite ids,
; as octet strings (A.2.3: quoted ASCII literals are their raw ASCII octets). The theorems are
; ground facts, proved by evaluation:
;  - mm4-hash-to-scalar-dsts-distinct: the DSTs passed to hash_to_scalar are pairwise
;    distinct;
;  - mm4-generator-inputs-distinct: the (seed_dst, generator_dst, generator_seed) triples of
;    distinct generator derivations are distinct, and so are their generator_seeds;
;  - mm4-all-dsts-coincidences: among all DSTs below (every DST passed to expand_message,
;    hash_to_scalar, hash_to_curve_g1 or a plugin hash), the only equal pairs are P1's and
;    BBS-15's interface's seed_dst and generator_dst, per ciphersuite (BBS-15 §7.2 chose
;    them so; the two derivations differ in generator_seed);
;  - mm4-dst-lengths: every DST has at most 255 octets (A.6.2.2 aborts otherwise);
;  - mm4-generator-seed-lengths: no generator_seed has expand_len + 8 = 56 octets, the
;    length of every later expand_message input of create_generators (v || I2OSP(i, 8)), so
;    under a shared seed_dst no first input equals a later one.

(in-package "ETSI-CD")

(include-book "kestrel/utilities/strings/strings-codes" :dir :system)

;; A.2.3: a quoted ASCII literal is its ASCII octet string.
(defun ascii (str)
  (acl2::string=>nats str))

;; ---------------------------------------------------------------------------------------------
;; Identifiers

;; A.5.1 (= BBS-15 §7.2.2 and §7.2.1): ciphersuite_id of the SHA-256 and SHAKE-256 suites.
(defconst *cs-sha256* (ascii "BBS_BLS12381G1_XMD:SHA-256_SSWU_RO_"))
(defconst *cs-shake256* (ascii "BBS_BLS12381G1_XOF:SHAKE-256_SSWU_RO_"))

;; A.5.2.1: api_id = ciphersuite_id || "H2G_HM2S_S2S_".
(defun etsi-api-id (cs)
  (append cs (ascii "H2G_HM2S_S2S_")))

;; BBS-15 §3.5: the BBS Signatures Interface's api_id = ciphersuite_id || "H2G_HM2S_"
;; (bbs12-api-id: named when the base was BBS-12; the value is unchanged in BBS-15).
(defun bbs12-api-id (cs)
  (append cs (ascii "H2G_HM2S_")))

;; A.5.2.1, A.6.1.1 commitment_generators: the api_id argument "COM_DIS_" || api_id.
(defun commitment-api-id (api-id)
  (append (ascii "COM_DIS_") api-id))

;; ---------------------------------------------------------------------------------------------
;; Generator derivations: (seed_dst generator_dst generator_seed)

;; A.6.1.1 create_generators(count, api_id) (= BBS-15 §4.1.1).
(defun create-generators-inputs (api-id)
  (list (append api-id (ascii "SIG_GENERATOR_SEED_"))      ; seed_dst
        (append api-id (ascii "SIG_GENERATOR_DST_"))       ; generator_dst
        (append api-id (ascii "MESSAGE_GENERATOR_SEED")))) ; generator_seed

;; BBS-15 §7.2: P1 = create_generators(1) with these definitions (A.2.6 pins P1 to it).
(defun p1-generator-inputs (cs)
  (list (append cs (ascii "H2G_HM2S_SIG_GENERATOR_SEED_"))
        (append cs (ascii "H2G_HM2S_SIG_GENERATOR_DST_"))
        (append cs (ascii "H2G_HM2S_BP_MESSAGE_GENERATOR_SEED"))))

(defun generator-derivations (cs suite)
  (declare (ignorable suite))
  (list
   ;; A.5.2.1, A.5.5: signature generators create_generators(L + 1, api_id).
   (cons (list :etsi-signature-generators suite)
         (create-generators-inputs (etsi-api-id cs)))
   ;; A.5.2.1, A.6.1.1: commitment generators create_generators(2, "COM_DIS_" || api_id).
   (cons (list :etsi-commitment-generators suite)
         (create-generators-inputs (commitment-api-id (etsi-api-id cs))))
   ;; BBS-15 §3.5, §4.1.1: BBS-15's interface generators.
   (cons (list :bbs12-generators suite)
         (create-generators-inputs (bbs12-api-id cs)))
   ;; BBS-15 §7.2: P1.
   (cons (list :p1 suite)
         (p1-generator-inputs cs))))

(defconst *generator-derivations*
  (append (generator-derivations *cs-sha256* :sha256)
          (generator-derivations *cs-shake256* :shake256)))

;; ---------------------------------------------------------------------------------------------
;; DSTs passed to hash_to_scalar (A.6.2.2 = BBS-15 §4.2.2)

(defun hash-to-scalar-dsts (cs suite)
  (declare (ignorable suite))
  (list
   ;; A.5.6.2 (CoreSign's e) and A.6.2.3 (calculate_domain): api_id || "H2S_".
   (cons (list :etsi-h2s suite) (append (etsi-api-id cs) (ascii "H2S_")))
   ;; A.6.1.2 messages_to_scalars: map_dst = api_id || "MAP_MSG_TO_SCALAR_AS_HASH_".
   (cons (list :etsi-map-msg-to-scalar suite)
         (append (etsi-api-id cs) (ascii "MAP_MSG_TO_SCALAR_AS_HASH_")))
   ;; A.5.2.1, A.5.7.5: proof_challenge_dst = api_id || "COM_DIS_ETSI_PROOF_V1_H2S_".
   (cons (list :etsi-proof-challenge suite)
         (append (etsi-api-id cs) (ascii "COM_DIS_ETSI_PROOF_V1_H2S_")))
   ;; A.5.4.1 (= BBS-15 §3.4.1) KeyGen's default key_dst = ciphersuite_id || "KEYGEN_DST_",
   ;; shared by both interfaces.
   (cons (list :keygen suite) (append cs (ascii "KEYGEN_DST_")))
   ;; BBS-15 §3.6.1 (e), §3.7.5 (challenge), §4.2.3 (domain): api_id || "H2S_".
   (cons (list :bbs12-h2s suite) (append (bbs12-api-id cs) (ascii "H2S_")))
   ;; BBS-15 §4.1.2: map_dst.
   (cons (list :bbs12-map-msg-to-scalar suite)
         (append (bbs12-api-id cs) (ascii "MAP_MSG_TO_SCALAR_AS_HASH_")))
   ;; BBS-15 §8.3.1, §8.4.1 (key-pair fixtures): key_dst = api_id || "KEYGEN_DST_".
   (cons (list :bbs12-keygen-fixture suite)
         (append (bbs12-api-id cs) (ascii "KEYGEN_DST_")))))

;; Plugins (Annex A A.7; SHA-256 suite only): the DST of the range proofs (A.7.3.5), passed to
;; hash_to_scalar of A.6.2.2 (mod r).
(defconst *plugin-hash-to-scalar-dsts*
  (list (cons :date-range-challenge-h2s (ascii "ETSI-TS-119-476-2/BBS-CD/1/date-range/challenge-h2s"))))

(defconst *hash-to-scalar-dsts*
  (append (hash-to-scalar-dsts *cs-sha256* :sha256)
          (hash-to-scalar-dsts *cs-shake256* :shake256)
          *plugin-hash-to-scalar-dsts*))

;; ---------------------------------------------------------------------------------------------
;; Other DSTs

;; Test-vector streams, expand_message(SEED || ..., dst, count * expand_len):
;; Annex A A.8.2 (api_id || "COM_DIS_MOCK_RANDOM_SCALARS_DST_") and BBS-15 §8.3.5, §8.4.5
;; (api_id || "MOCK_RANDOM_SCALARS_DST_").
(defun mock-dsts (cs suite)
  (declare (ignorable suite))
  (list (cons (list :etsi-mock-random-scalars suite)
              (append (etsi-api-id cs) (ascii "COM_DIS_MOCK_RANDOM_SCALARS_DST_")))
        (cons (list :bbs12-mock-random-scalars suite)
              (append (bbs12-api-id cs) (ascii "MOCK_RANDOM_SCALARS_DST_")))))

;; Plugins (Annex A A.7): the DSTs of the ECDSA-PoP plugin's hash_to_fp (A.7.2.2):
;; hash_to_fp(octets, dst) = OS2IP(expand_message(octets, dst, 48)) mod p, with p the group
;; order of Tom-256 (the base-field prime of P-256) and expand_message that of A.2.8 for the
;; SHA-256 suite (expand_message_xmd with SHA-256, RFC 9380), so these DSTs share
;; expand_message and expand_len with hash_to_scalar.
(defconst *plugin-hash-to-field-dsts*
  (list (cons :ecdsa-pop-pa-challenge-h2f (ascii "ETSI-TS-119-476-2/BBS-CD/1/ecdsa-pop/pa-challenge-h2f"))
        (cons :ecdsa-pop-on-curve-challenge-h2f (ascii "ETSI-TS-119-476-2/BBS-CD/1/ecdsa-pop/on-curve-challenge-h2f"))
        (cons :ecdsa-pop-link-challenge-h2f (ascii "ETSI-TS-119-476-2/BBS-CD/1/ecdsa-pop/link-challenge-h2f"))))


;; Plugins (Annex A A.7): the domain separation tags of the transcript Tr (A.7.1.2) used by the
;; plugin framework, the range proofs and the ECDSA-PoP plugin.
(defconst *plugin-transcript-dsts*
  (list (cons :plugins-schema (ascii "ETSI-TS-119-476-2/BBS-CD/1/schema"))
        (cons :plugins-credential-header (ascii "ETSI-TS-119-476-2/BBS-CD/1/credential-header"))
        (cons :plugins-request-context (ascii "ETSI-TS-119-476-2/BBS-CD/1/request-context"))
        (cons :plugins-presentation-header (ascii "ETSI-TS-119-476-2/BBS-CD/1/presentation-header"))
        (cons :plugins-credential-statement (ascii "ETSI-TS-119-476-2/BBS-CD/1/credential-statement"))
        (cons :plugins-envelope-statement (ascii "ETSI-TS-119-476-2/BBS-CD/1/envelope-statement"))
        (cons :date-range-challenge (ascii "ETSI-TS-119-476-2/BBS-CD/1/date-range/challenge"))
        (cons :ecdsa-pop-statement (ascii "ETSI-TS-119-476-2/BBS-CD/1/ecdsa-pop/statement"))
        (cons :ecdsa-pop-device-message (ascii "ETSI-TS-119-476-2/BBS-CD/1/ecdsa-pop/device-message"))
        (cons :ecdsa-pop-hashed-binding-challenge
              (ascii "ETSI-TS-119-476-2/BBS-CD/1/ecdsa-pop/hashed-binding-challenge"))
        (cons :ecdsa-pop-transfer-challenge (ascii "ETSI-TS-119-476-2/BBS-CD/1/ecdsa-pop/transfer-challenge"))
        (cons :ecdsa-pop-sm-bits (ascii "ETSI-TS-119-476-2/BBS-CD/1/ecdsa-pop/sm-bits"))
        (cons :ecdsa-pop-pa-challenge (ascii "ETSI-TS-119-476-2/BBS-CD/1/ecdsa-pop/pa-challenge"))
        (cons :ecdsa-pop-on-curve-challenge (ascii "ETSI-TS-119-476-2/BBS-CD/1/ecdsa-pop/on-curve-challenge"))
        (cons :ecdsa-pop-link-challenge (ascii "ETSI-TS-119-476-2/BBS-CD/1/ecdsa-pop/link-challenge"))))

;; The DSTs of the generator derivations: seed_dst (expand_message) and generator_dst
;; (hash_to_curve_g1); generator_seed is a message, not a DST.
(defun generator-dsts (derivations)
  (if (endp derivations)
      nil
    (let ((name (car (car derivations)))
          (triple (cdr (car derivations))))
      (list* (cons (list :seed-dst name) (first triple))
             (cons (list :generator-dst name) (second triple))
             (generator-dsts (cdr derivations))))))

(defconst *all-dsts*
  (append *hash-to-scalar-dsts*
          (generator-dsts *generator-derivations*)
          (mock-dsts *cs-sha256* :sha256)
          (mock-dsts *cs-shake256* :shake256)
          *plugin-hash-to-field-dsts*
          *plugin-transcript-dsts*))

;; ---------------------------------------------------------------------------------------------
;; Checks

;; The pairs (name1 name2) of entries of an alist with equal values, name1 before name2.
(defun coincidences-with (entry alist)
  (if (endp alist)
      nil
    (if (equal (cdr entry) (cdr (car alist)))
        (cons (list (car entry) (car (car alist)))
              (coincidences-with entry (cdr alist)))
      (coincidences-with entry (cdr alist)))))

(defun coincidences (alist)
  (if (endp alist)
      nil
    (append (coincidences-with (car alist) (cdr alist))
            (coincidences (cdr alist)))))

(defun all-lengths-at-most (n alist)
  (if (endp alist)
      t
    (and (<= (len (cdr (car alist))) n)
         (all-lengths-at-most n (cdr alist)))))

(defun no-length (n alist)
  (if (endp alist)
      t
    (and (not (equal (len (cdr (car alist))) n))
         (no-length n (cdr alist)))))

(defun generator-seeds (derivations)
  (if (endp derivations)
      nil
    (cons (cons (car (car derivations)) (third (cdr (car derivations))))
          (generator-seeds (cdr derivations)))))

;; ---------------------------------------------------------------------------------------------
;; MM-4 theorems (ground facts)

;; 15 DSTs passed to hash_to_scalar, pairwise distinct.
(defthm mm4-hash-to-scalar-dsts-distinct
  (and (equal (len *hash-to-scalar-dsts*) 15)
       (no-duplicatesp-equal (strip-cdrs *hash-to-scalar-dsts*)))
  :rule-classes nil)

;; 8 generator derivations; their input triples, and their generator_seeds, are distinct.
(defthm mm4-generator-inputs-distinct
  (and (equal (len *generator-derivations*) 8)
       (no-duplicatesp-equal (strip-cdrs *generator-derivations*))
       (no-duplicatesp-equal (strip-cdrs (generator-seeds *generator-derivations*))))
  :rule-classes nil)

;; Among all 53 DSTs, the only equal pairs.
(defthm mm4-all-dsts-coincidences
  (and (equal (len *all-dsts*) 53)
       (equal (coincidences *all-dsts*)
              '(((:seed-dst (:bbs12-generators :sha256)) (:seed-dst (:p1 :sha256)))
                ((:generator-dst (:bbs12-generators :sha256)) (:generator-dst (:p1 :sha256)))
                ((:seed-dst (:bbs12-generators :shake256)) (:seed-dst (:p1 :shake256)))
                ((:generator-dst (:bbs12-generators :shake256))
                 (:generator-dst (:p1 :shake256))))))
  :rule-classes nil)

;; A.6.2.2: hash_to_scalar aborts when Length(dst) > 255 (also RFC 9380's limit).
(defthm mm4-dst-lengths
  (all-lengths-at-most 255 *all-dsts*)
  :rule-classes nil)

;; A.6.1.1: later expand_message inputs of create_generators are v || I2OSP(i, 8), 48 + 8
;; octets; no generator_seed has that length.
(defthm mm4-generator-seed-lengths
  (no-length (+ 48 8) (generator-seeds *generator-derivations*))
  :rule-classes nil)
