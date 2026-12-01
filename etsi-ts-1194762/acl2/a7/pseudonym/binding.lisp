; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; PM-7: challenge binding and domain separation of the pseudonym plugin "pseudonym/1"
; (Annex A clauses A.7.4.1, A.7.4.4, A.7.1.9 rules a) and b)); RP-7 and MM-4 analogue.
;
; Statements:
;  (a) pm-7-transcript-injective: on valid challenge inputs (pm-binding-ok), equal challenge
;      transcripts pm-challenge-input imply equal (plugin_index, name, params, SHA256(env),
;      nonce, D, nym, T1, T2);
;  (b) pm-7-dsts-distinct: the OP and z derivation DSTs and the two challenge DSTs have
;      lengths in [1, 255], are pairwise distinct, and are disjoint from every DST of BBS-15, Annex A
;      core, the presentation envelope (Table A.7.1.3-1), device binding and date-range.

(in-package "ETSI-CD")

(include-book "extraction")
(include-book "../../etsi/domain-separation")
(include-book "../date/encode")

(local (include-book "std/lists/append" :dir :system))
(local (include-book "kestrel/bv-lists/unsigned-byte-listp" :dir :system))
(local (include-book "kestrel/bv/bvchop" :dir :system))

;; ---------------------------------------------------------------------------------------------
;; Statement helpers

(defun pm-binding-ok (ec name params ds nym t1 t2)
  (and (natp (a7-ec-plugin-index ec))
       (< (a7-ec-plugin-index ec) (expt 2 16))
       (mm-octetsp (a7-ec-nonce ec))
       (< (len (a7-ec-nonce ec)) (expt 2 32))
       (mm-octetsp (a7-ec-env ec))
       (mm-octetsp name)
       (< (len name) (expt 2 32))
       (mm-octetsp params)
       (< (len params) (expt 2 32))
       (true-listp ds) (mm-in-g1 ds) (<= (len ds) *pm-max-seed-count*)
       (mm-g1p nym)
       (true-listp t1) (mm-in-g1 t1) (<= (len t1) *pm-max-seed-count*)
       (mm-g1p t2)))

(defun pm-transcript-fields (ec name params ds nym t1 t2)
  (list (a7-ec-plugin-index ec)
        name
        params
        (a7-env-digest ec)
        (a7-ec-nonce ec)
        ds
        nym
        t1
        t2))

;; ---------------------------------------------------------------------------------------------
;; Local injectivity lemmas for G1 point encodings and serialize(mm-g1-fields pts)

(local
 (defthm pm-point-encode-injective
   (implies (and (mm-g1p p1) (mm-g1p p2)
                 (equal (mm-point-to-octets-e1 p1) (mm-point-to-octets-e1 p2)))
            (equal p1 p2))
   :rule-classes nil
   :hints (("Goal" :use ((:instance curve-g1-decode-encode (p p1))
                         (:instance curve-g1-decode-encode (p p2)))))))

(local
 (defthm pm-u16-injective
   (implies (and (natp a) (< a (expt 2 16))
                 (natp b) (< b (expt 2 16))
                 (equal (a7-u16 a) (a7-u16 b)))
            (equal a b))
   :rule-classes nil
   :hints (("Goal" :use ((:instance ev-os2ip-of-i2osp (x a) (n 2))
                         (:instance ev-os2ip-of-i2osp (x b) (n 2)))
            :in-theory (e/d (a7-u16 a7-uint) (ev-os2ip-of-i2osp))))))

(local
 (defthm pm-serialize-g1-len
   (implies (mm-in-g1 pts)
            (and (mm-octetsp (mm-serialize (mm-g1-fields pts)))
                 (equal (len (mm-serialize (mm-g1-fields pts)))
                        (* *mm-p-len* (len pts)))))
   :hints (("Goal" :induct (mm-in-g1 pts)
            :in-theory (enable mm-serialize mm-g1-fields ev-octetsp-of-append)))))

(local
 (defun pm-g1-list-ind (a b)
   (if (or (endp a) (endp b))
       (list a b)
     (pm-g1-list-ind (cdr a) (cdr b)))))

(local
 (defthm pm-append-eq-same-len
   (implies (and (true-listp a1) (true-listp a2)
                 (equal (len a1) (len a2))
                 (equal (append a1 b1) (append a2 b2)))
            (and (equal a1 a2) (equal b1 b2)))
   :rule-classes nil
   :hints (("Goal" :induct (pm-g1-list-ind a1 a2)))))

(local
 (defthm pm-serialize-g1-injective
   (implies (and (true-listp ps1) (mm-in-g1 ps1)
                 (true-listp ps2) (mm-in-g1 ps2)
                 (equal (mm-serialize (mm-g1-fields ps1))
                        (mm-serialize (mm-g1-fields ps2))))
            (equal ps1 ps2))
   :rule-classes nil
   :hints (("Goal" :induct (pm-g1-list-ind ps1 ps2)
            :in-theory (enable mm-serialize mm-g1-fields))
           ("Subgoal *1/2"
            :use ((:instance pm-append-eq-same-len
                             (a1 (mm-point-to-octets-e1 (car ps1)))
                             (b1 (mm-serialize (mm-g1-fields (cdr ps1))))
                             (a2 (mm-point-to-octets-e1 (car ps2)))
                             (b2 (mm-serialize (mm-g1-fields (cdr ps2)))))
                  (:instance pm-point-encode-injective (p1 (car ps1)) (p2 (car ps2)))))
           ("Subgoal *1/1"
            :use ((:instance pm-serialize-g1-len (pts ps1))
                  (:instance pm-serialize-g1-len (pts ps2)))))))

(local
 (defthm pm-true-listp-of-sha-256-bytes
   (true-listp (sha2::sha-256-bytes x))
   :hints (("Goal" :in-theory (enable sha2::sha-256-bytes sha2::sha-256)))))

(local
 (defthm pm-octetsp-when-all-unsigned-byte-p
   (implies (and (acl2::all-unsigned-byte-p 8 x) (true-listp x))
            (mm-octetsp x))
   :hints (("Goal" :in-theory (enable mm-octetsp acl2::all-unsigned-byte-p
                                      acl2::unsigned-byte-listp)))))

(local
 (defthm pm-sha256-octetsp-and-len
   (implies (mm-octetsp x)
            (and (mm-octetsp (a7-sha256 x))
                 (equal (len (a7-sha256 x)) 32)))
   :hints (("Goal" :in-theory (e/d (a7-sha256) (mm-octetsp))
            :use ((:instance sha2::all-unsigned-byte-p-of-sha-256-bytes (sha2::bytes x))
                  (:instance pm-octetsp-when-all-unsigned-byte-p (x (sha2::sha-256-bytes x))))))))

;; ---------------------------------------------------------------------------------------------
;; PM-7 (a): Transcript injectivity

(local
 (defun pm-tr-fields (ec name params ds nym t1 t2)
   (list (list (mm-ascii "plugin") *pm-plugin-id*)
         (list (mm-ascii "plugin_index") (a7-u16 (a7-ec-plugin-index ec)))
         (list (mm-ascii "attribute") name)
         (list (mm-ascii "params") params)
         (list (mm-ascii "env") (a7-env-digest ec))
         (list (mm-ascii "nonce") (a7-ec-nonce ec))
         (list (mm-ascii "D") (mm-serialize (mm-g1-fields ds)))
         (list (mm-ascii "nym") (mm-point-to-octets-e1 nym))
         (list (mm-ascii "T1") (mm-serialize (mm-g1-fields t1)))
         (list (mm-ascii "T2") (mm-point-to-octets-e1 t2)))))

(local
 (defthm pm-challenge-input-as-tr
   (equal (pm-challenge-input ec name params ds nym t1 t2)
          (a7-tr *pm-dst-challenge* (pm-tr-fields ec name params ds nym t1 t2)))
   :hints (("Goal" :in-theory (enable pm-challenge-input pm-tr-fields)))))

(local
 (defthm pm-a7-u16-octetsp-and-len
   (implies (and (natp x) (< x (expt 2 16)))
            (and (mm-octetsp (a7-u16 x))
                 (equal (len (a7-u16 x)) 2)))
   :hints (("Goal" :in-theory (e/d (a7-u16 a7-uint ev-uint-ok) (mm-octetsp))))))

(local
 (defthm pm-tr-fields-ok-cons
   (implies (and (mm-octetsp k) (<= (len k) 255)
                 (mm-octetsp v) (< (len v) (expt 2 32))
                 (a7-tr-fields-ok rest))
            (a7-tr-fields-ok (cons (list k v) rest)))
   :hints (("Goal" :in-theory (e/d (a7-tr-fields-ok) (mm-octetsp))))))

(local
 (defthm pm-tr-args-ok-of-binding
   (implies (pm-binding-ok ec name params ds nym t1 t2)
            (a7-tr-args-ok *pm-dst-challenge*
                           (pm-tr-fields ec name params ds nym t1 t2)))
   :hints (("Goal" :in-theory (e/d (pm-binding-ok pm-tr-fields a7-tr-args-ok a7-env-digest)
                                   (mm-octetsp a7-tr-fields-ok a7-u16 a7-sha256 mm-serialize mm-g1-fields))))))

(local
 (defthm pm-equal-tr-equal-tr-fields
   (implies (and (pm-binding-ok ec1 name1 params1 ds1 nym1 t11 t21)
                 (pm-binding-ok ec2 name2 params2 ds2 nym2 t12 t22)
                 (equal (pm-challenge-input ec1 name1 params1 ds1 nym1 t11 t21)
                        (pm-challenge-input ec2 name2 params2 ds2 nym2 t12 t22)))
            (equal (pm-tr-fields ec1 name1 params1 ds1 nym1 t11 t21)
                   (pm-tr-fields ec2 name2 params2 ds2 nym2 t12 t22)))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance ev-2-tr-injective
                             (d1 *pm-dst-challenge*)
                             (d2 *pm-dst-challenge*)
                             (f1 (pm-tr-fields ec1 name1 params1 ds1 nym1 t11 t21))
                             (f2 (pm-tr-fields ec2 name2 params2 ds2 nym2 t12 t22)))
                  (:instance pm-tr-args-ok-of-binding
                             (ec ec1) (name name1) (params params1) (ds ds1)
                             (nym nym1) (t1 t11) (t2 t21))
                  (:instance pm-tr-args-ok-of-binding
                             (ec ec2) (name name2) (params params2) (ds ds2)
                             (nym nym2) (t1 t12) (t2 t22)))
            :in-theory (e/d (pm-challenge-input-as-tr)
                            (pm-challenge-input pm-tr-fields pm-binding-ok
                             a7-tr a7-tr-args-ok pm-tr-args-ok-of-binding))))))

(local
 (defthm pm-equal-tr-fields-equal-fields
   (implies (and (pm-binding-ok ec1 name1 params1 ds1 nym1 t11 t21)
                 (pm-binding-ok ec2 name2 params2 ds2 nym2 t12 t22)
                 (equal (pm-tr-fields ec1 name1 params1 ds1 nym1 t11 t21)
                        (pm-tr-fields ec2 name2 params2 ds2 nym2 t12 t22)))
            (equal (pm-transcript-fields ec1 name1 params1 ds1 nym1 t11 t21)
                   (pm-transcript-fields ec2 name2 params2 ds2 nym2 t12 t22)))
   :rule-classes nil
   :hints (("Goal"
            :use ((:instance pm-u16-injective
                             (a (a7-ec-plugin-index ec1))
                             (b (a7-ec-plugin-index ec2)))
                  (:instance pm-serialize-g1-injective (ps1 ds1) (ps2 ds2))
                  (:instance pm-point-encode-injective (p1 nym1) (p2 nym2))
                  (:instance pm-serialize-g1-injective (ps1 t11) (ps2 t12))
                  (:instance pm-point-encode-injective (p1 t21) (p2 t22)))
            :in-theory (e/d (pm-tr-fields pm-transcript-fields pm-binding-ok)
                            (mm-octetsp mm-g1-fields a7-u16 a7-env-digest a7-sha256 mm-serialize))))))

(local
 (defthm pm-equal-fields-equal-tr-fields
   (implies (equal (pm-transcript-fields ec1 name1 params1 ds1 nym1 t11 t21)
                   (pm-transcript-fields ec2 name2 params2 ds2 nym2 t12 t22))
            (equal (pm-tr-fields ec1 name1 params1 ds1 nym1 t11 t21)
                   (pm-tr-fields ec2 name2 params2 ds2 nym2 t12 t22)))
   :rule-classes nil
   :hints (("Goal" :in-theory (e/d (pm-tr-fields pm-transcript-fields)
                                   (mm-octetsp mm-g1-fields a7-u16 a7-env-digest a7-sha256 mm-serialize))))))

(defthm pm-7-transcript-injective
  (implies (and (pm-binding-ok ec1 name1 params1 ds1 nym1 t11 t21)
                (pm-binding-ok ec2 name2 params2 ds2 nym2 t12 t22))
           (equal (equal (pm-challenge-input ec1 name1 params1 ds1 nym1 t11 t21)
                         (pm-challenge-input ec2 name2 params2 ds2 nym2 t12 t22))
                  (equal (pm-transcript-fields ec1 name1 params1 ds1 nym1 t11 t21)
                         (pm-transcript-fields ec2 name2 params2 ds2 nym2 t12 t22))))
  :hints (("Goal"
           :use (pm-equal-tr-equal-tr-fields
                 pm-equal-tr-fields-equal-fields
                 pm-equal-fields-equal-tr-fields)
           :in-theory (e/d (pm-challenge-input-as-tr)
                           (pm-challenge-input pm-tr-fields pm-transcript-fields
                            pm-binding-ok a7-tr)))))

;; ---------------------------------------------------------------------------------------------
;; PM-7 (b): Domain separation tags (disjoint from all BBS-15, Annex A core, envelope,
;; device-binding and date-range DSTs)

(defconst *pm-all-dsts*
  (list *pm-nym-api-id* *pm-dst-z* *pm-dst-challenge* *pm-dst-challenge-h2s*))

(defconst *pm-other-a7-dsts*
  (list *a7-framework-id*
        *a7-dst-schema*
        *a7-dst-hdr*
        *a7-dst-ctx*
        *a7-dst-ph*
        *a7-dst-cstmt*
        *a7-dst-env*
        *a7-magic*
        *dr-dst-challenge*
        *dr-dst-challenge-h2s*))

(defun pm-dst-lengths-ok (xs)
  (if (endp xs)
      t
    (and (mm-octetsp (car xs))
         (<= 1 (len (car xs)))
         (<= (len (car xs)) 255)
         (pm-dst-lengths-ok (cdr xs)))))

(defun pm-disjoint-lists (xs ys)
  (if (endp xs)
      t
    (and (not (member-equal (car xs) ys))
         (pm-disjoint-lists (cdr xs) ys))))

(defthm pm-7-dsts-distinct
  (let ((existing-dsts (strip-cdrs *all-dsts*)))
    (and (pm-dst-lengths-ok *pm-all-dsts*)
         (no-duplicatesp-equal *pm-all-dsts*)
         (equal (len existing-dsts) 53)
         (pm-dst-lengths-ok existing-dsts)
         (pm-disjoint-lists *pm-all-dsts* *pm-other-a7-dsts*)
         (pm-disjoint-lists *pm-all-dsts* existing-dsts)
         (not (equal *pm-plugin-id* *a7-plugin-id-device-binding*))
         (not (equal *pm-plugin-id* *a7-plugin-id-date-range*))))
  :rule-classes nil)
