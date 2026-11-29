; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; NP-6: the generators of the ETSI profile "BBS with Committed
; Disclosures" (TS 119 476-2 Annex A, A.6.1.1) against BBS-15 (draft-irtf-cfrg-bbs-signatures-15):
; create_generators (BBS-15 §4.1.1), P1's derivation inputs (BBS-15 §7.2) and the commitment
; generators (A.6.1.1).
;
; The plain-language statement (NP-6):
;   "(i) A transcription of BBS-15 §4.1.1 create_generators(count, api_id) (no checks; ABORT if
;    count > 2^64 − 1; expand_message's ABORT propagates), with the model's abstract
;    hash_to_curve_g1 and the SHA-256 suite's expand_message_xmd (the model's); the profile's
;    create_generators is a refinement of it: on every
;    input it equals BBS-15's, except that it returns INVALID where BBS-15's output contains
;    Identity_G1, P1 or a repeated point (it ABORTs exactly where BBS-15's does); so whenever it
;    returns generators they are BBS-15's. This is A.6.1.1's claim [...] (ii) P1's derivation
;    inputs (p1-generator-inputs) are BBS-15 §7.2's, for both ciphersuite ids [...], and the
;    interface's are BBS-15 §4.1.1's (19, 18 and 22 octets). (iii) commitment_generators(api_id) =
;    create_generators(2, "COM_DIS_" ‖ api_id), so with (i) BBS-15's create_generators(2,
;    "COM_DIS_" ‖ api_id) whenever it succeeds. Scope: the model's create_generators uses the
;    SHA-256 suite's expand_message_xmd; the SHAKE-256 suite's uses expand_message_xof, for
;    which the model has no create_generators."
;
; Theorems:
; (i):   np6-create-generators-vs-bbs15: on every input, the profile's create_generators is
;        BBS-15's output, except ABORT where BBS-15 aborts and INVALID where BBS-15's output
;        contains Identity_G1 or P1 or a repeated point;
;        np6-create-generators-refines-bbs15: whenever the profile's create_generators returns
;        generators, they are BBS-15's.
;        ("Equal on all inputs" is not a theorem of the model: an interpretation in which
;        hash_to_curve_g1 returns P1 on every input satisfies every constraint, and there the
;        profile's create_generators(1, api_id) is INVALID while BBS-15's is (P1).)
; (ii):  np6-p1-generator-inputs-bbs15, np6-create-generators-inputs-bbs15,
;        np6-ciphersuite-ids-bbs15.
; (iii): np6-commitment-generators, np6-commitment-generators-refine-bbs15.

(in-package "ETSI-CD")

(include-book "../etsi/dst-bridge")

;; ---------------------------------------------------------------------------------------------
;; BBS-15 §4.1.1 create_generators

;; BBS-15 §4.1.1, procedure steps 2-4 for i = I, ..., count:
;;   v = expand_message(v || I2OSP(i, 8), seed_dst, expand_len)
;;   generator_i = hash_to_curve_g1(v, generator_dst)
;; returns (generator_I, ..., generator_count), or ABORT when expand_message aborts.
(defun mm-bbs15-create-generators-loop (i count v seed-dst generator-dst)
  (declare (xargs :measure (nfix (- (+ 1 (nfix count)) (nfix i)))))
  (if (or (not (natp i)) (not (natp count)) (> i count))
      nil
    (let ((v (mm-expand-message-xmd (append v (mm-i2osp i 8)) seed-dst *mm-expand-len*)))
      (if (eq v :abort)
          :abort
        (let ((rest (mm-bbs15-create-generators-loop (+ 1 i) count v seed-dst generator-dst)))
          (if (eq rest :abort)
              :abort
            (cons (mm-hash-to-curve-g1 v generator-dst) rest)))))))

;; BBS-15 §4.1.1 create_generators(count, api_id), with the SHA-256 suite's expand_message
;; (expand_message_xmd, mm/hash.lisp) and expand_len = 48, hash_to_curve_g1 abstract
;; (mm/group.lisp):
;;   Definitions: seed_dst = api_id || "SIG_GENERATOR_SEED_",
;;                generator_dst = api_id || "SIG_GENERATOR_DST_",
;;                generator_seed = api_id || "MESSAGE_GENERATOR_SEED".
;;   ABORT if: count > 2^64 - 1.
;;   1. v = expand_message(generator_seed, seed_dst, expand_len)
;;   2.-5. (the loop) return (generator_1, ..., generator_count)
(defun mm-bbs15-create-generators (count api-id)
  (if (> count (- (expt 2 64) 1))
      :abort
    (let* ((seed-dst (append api-id (mm-ascii "SIG_GENERATOR_SEED_")))
           (generator-dst (append api-id (mm-ascii "SIG_GENERATOR_DST_")))
           (generator-seed (append api-id (mm-ascii "MESSAGE_GENERATOR_SEED")))
           (v (mm-expand-message-xmd generator-seed seed-dst *mm-expand-len*)))
      (if (eq v :abort)
          :abort
        (mm-bbs15-create-generators-loop 1 count v seed-dst generator-dst)))))

;; ---------------------------------------------------------------------------------------------
;; (i) The profile's create_generators against BBS-15's (a refinement)

;; Lemmas. With expand_len = 48, expand_message_xmd aborts exactly when Length(seed_dst) > 255
;; (mm-expand-message-xmd-48-abort), the same for every call of one create_generators.

(local
 (defthm np6-bbs15-loop-shape
   (implies (<= (len seed-dst) 255)
            (and (not (equal (mm-bbs15-create-generators-loop i count v seed-dst generator-dst)
                             :abort))
                 (true-listp (mm-bbs15-create-generators-loop i count v seed-dst
                                                              generator-dst))))))

(local
 (defthm np6-intersectp-singleton
   (equal (intersectp-equal x (list g))
          (if (member-equal g x) t nil))))

(local
 (defthm np6-intersectp-of-append-singleton
   (equal (intersectp-equal (append x (list g)) y)
          (or (intersectp-equal x y)
              (if (member-equal g y) t nil)))))

(local
 (defthm np6-intersectp-of-cons-right
   (equal (intersectp-equal x (cons g y))
          (or (if (member-equal g x) t nil)
              (intersectp-equal x y)))))

(local
 (defthm np6-append-of-append-singleton
   (equal (append (append x (list g)) y)
          (append x (cons g y)))))

;; The loops: with the generators GENS appended so far, the profile's loop returns INVALID
;; exactly when BBS-15's remaining generators contain Identity_G1, P1, a repeated point or a
;; point of GENS, and GENS followed by them otherwise.
(local
 (defthm np6-loop-vs-bbs15-loop
   (implies (and (<= (len seed-dst) 255)
                 (true-listp gens))
            (equal (mm-create-generators-loop i count v gens seed-dst generator-dst)
                   (let ((g (mm-bbs15-create-generators-loop i count v seed-dst
                                                             generator-dst)))
                     (if (or (member-equal (mm-g1-identity) g)
                             (member-equal (mm-g1-p1) g)
                             (not (no-duplicatesp-equal g))
                             (intersectp-equal gens g))
                         :invalid
                       (append gens g)))))
   :hints (("Goal" :induct (mm-create-generators-loop i count v gens seed-dst
                                                      generator-dst)
            :expand ((mm-bbs15-create-generators-loop i count v seed-dst generator-dst)
                     (mm-create-generators-loop i count v gens seed-dst generator-dst))
            :in-theory (enable mm-disjoint)))))


(defthm np6-create-generators-vs-bbs15
  (equal (mm-create-generators count api-id)
         (let ((g (mm-bbs15-create-generators count api-id)))
           (cond ((eq g :abort) :abort)
                 ((or (member-equal (mm-g1-identity) g)
                      (member-equal (mm-g1-p1) g)
                      (not (no-duplicatesp-equal g)))
                  :invalid)
                 (t g))))
  :rule-classes nil
  :hints (("Goal" :use (:instance np6-loop-vs-bbs15-loop
                                  (i 1) (gens nil)
                                  (seed-dst (append api-id (mm-ascii "SIG_GENERATOR_SEED_")))
                                  (generator-dst (append api-id (mm-ascii "SIG_GENERATOR_DST_")))
                                  (v (mm-expand-message-xmd
                                      (append api-id (mm-ascii "MESSAGE_GENERATOR_SEED"))
                                      (append api-id (mm-ascii "SIG_GENERATOR_SEED_"))
                                      *mm-expand-len*)))
           :in-theory (e/d (mm-create-generators mm-bbs15-create-generators)
                           (np6-loop-vs-bbs15-loop mm-create-generators-loop
                                                   mm-bbs15-create-generators-loop
                                                   (:e mm-ascii))))))

(defthm np6-create-generators-refines-bbs15
  (implies (not (mm-failp (mm-create-generators count api-id)))
           (equal (mm-create-generators count api-id)
                  (mm-bbs15-create-generators count api-id)))
  :rule-classes nil
  :hints (("Goal" :use np6-create-generators-vs-bbs15
           :in-theory (disable mm-create-generators mm-bbs15-create-generators))))

;; ---------------------------------------------------------------------------------------------
;; (ii) The Definitions of BBS-15 §4.1.1 and §7.2, and the ciphersuite ids of BBS-15 §7.2.1, §7.2.2

;; BBS-15 §4.1.1 Definitions: (seed_dst generator_dst generator_seed) for api_id; the text
;; gives the literals' lengths: 19, 18 and 22 bytes.
(defun mm-bbs15-create-generators-definitions (api-id)
  (list (append api-id (mm-ascii "SIG_GENERATOR_SEED_"))
        (append api-id (mm-ascii "SIG_GENERATOR_DST_"))
        (append api-id (mm-ascii "MESSAGE_GENERATOR_SEED"))))

;; BBS-15 §7.2: P1 is create_generators with count = 1, no api_id, and the Definitions
;;   seed_dst = ciphersuite_id || "H2G_HM2S_SIG_GENERATOR_SEED_" (28 bytes),
;;   generator_dst = ciphersuite_id || "H2G_HM2S_SIG_GENERATOR_DST_" (27 bytes),
;;   generator_seed = ciphersuite_id || "H2G_HM2S_BP_MESSAGE_GENERATOR_SEED" (34 bytes).
(defun mm-bbs15-p1-definitions (ciphersuite-id)
  (list (append ciphersuite-id (mm-ascii "H2G_HM2S_SIG_GENERATOR_SEED_"))
        (append ciphersuite-id (mm-ascii "H2G_HM2S_SIG_GENERATOR_DST_"))
        (append ciphersuite-id (mm-ascii "H2G_HM2S_BP_MESSAGE_GENERATOR_SEED"))))

;; The P1 inputs of MM-4 (domain-separation.lisp) are BBS-15 §7.2's, for every ciphersuite_id,
;; and the literals have the lengths the text gives.
(defthm np6-p1-generator-inputs-bbs15
  (and (equal (p1-generator-inputs cs) (mm-bbs15-p1-definitions cs))
       (equal (len (mm-ascii "H2G_HM2S_SIG_GENERATOR_SEED_")) 28)
       (equal (len (mm-ascii "H2G_HM2S_SIG_GENERATOR_DST_")) 27)
       (equal (len (mm-ascii "H2G_HM2S_BP_MESSAGE_GENERATOR_SEED")) 34))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable p1-generator-inputs ascii))))

;; The interface's inputs of MM-4 and those mm-create-generators uses are BBS-15 §4.1.1's.
(defthm np6-create-generators-inputs-bbs15
  (and (equal (create-generators-inputs api-id)
              (mm-bbs15-create-generators-definitions api-id))
       (equal (len (mm-ascii "SIG_GENERATOR_SEED_")) 19)
       (equal (len (mm-ascii "SIG_GENERATOR_DST_")) 18)
       (equal (len (mm-ascii "MESSAGE_GENERATOR_SEED")) 22))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable create-generators-inputs ascii))))

;; BBS-15 §7.2.1 and §7.2.2: the ciphersuite ids of MM-4 and of the model (*mm-ciphersuite-id*
;; is the SHA-256 suite's, bridge-ciphersuite-id).
(defthm np6-ciphersuite-ids-bbs15
  (and (equal *cs-shake256* (mm-ascii "BBS_BLS12381G1_XOF:SHAKE-256_SSWU_RO_"))
       (equal *cs-sha256* (mm-ascii "BBS_BLS12381G1_XMD:SHA-256_SSWU_RO_"))
       (equal *mm-ciphersuite-id* *cs-sha256*))
  :rule-classes nil)

;; ---------------------------------------------------------------------------------------------
;; (iii) commitment_generators (A.6.1.1)

(defthm np6-commitment-generators
  (equal (mm-commitment-generators api-id)
         (mm-create-generators 2 (append (mm-ascii "COM_DIS_") api-id)))
  :rule-classes nil
  :hints (("Goal" :in-theory (e/d (mm-commitment-generators) (mm-create-generators)))))

;; With (i): when it succeeds, (Y_0, Y_1) is BBS-15's create_generators(2, "COM_DIS_" || api_id).
(defthm np6-commitment-generators-refine-bbs15
  (implies (not (mm-failp (mm-commitment-generators api-id)))
           (equal (mm-commitment-generators api-id)
                  (mm-bbs15-create-generators 2 (append (mm-ascii "COM_DIS_") api-id))))
  :rule-classes nil
  :hints (("Goal" :use (np6-commitment-generators
                        (:instance np6-create-generators-refines-bbs15
                                   (count 2) (api-id (append (mm-ascii "COM_DIS_") api-id))))
           :in-theory (disable mm-commitment-generators mm-create-generators
                               mm-bbs15-create-generators (:e mm-ascii)))))
