; Copyright (c) 2026 The SIROS Foundation
; SPDX-License-Identifier: Apache-2.0

; A verified normalizer for identities in the Z_r-module of module.lisp: a meta rule that
; proves (equal X Y) when X - Y, written as a linear combination of atomic points with
; polynomial coefficients over Z_r, has every coefficient 0 mod r.
;
; How it works. The metafunction mlc-meta parses X and Y:
;  - point terms: (M-ID), (M-ADD P Q), (M-NEG P), (M-SMUL P S); any other term is an atomic
;    point (a variable, (m-dot ...), (nth k gens), ...);
;  - scalar terms (the S of M-SMUL): integer constants, (binary-+ s t), (binary-* s t),
;    (unary-- s), (mod s r) (transparent: r is *m-r*), (ifix s); any other term is an atomic
;    scalar. An atomic scalar of the form (INV u), INV the inverse of the instance (zr-inv
;    here), cancels against u in a product: u * INV(u) = 1 when u != 0 mod r.
; It collects X - Y as sum_i A_i * c_i (A_i distinct atomic points, by syntax), brings each
; polynomial c_i to a canonical form (monomials sorted by lexorder, coefficients mod r, zero
; monomials dropped), and, when every c_i is the zero polynomial, rewrites (equal X Y) to
; (if H 't (equal X Y)), where H says
;  - every atomic point A_i satisfies M-P,
;  - every atomic scalar is an integer,
;  - every u cancelled against INV(u) is an integer and u != 0 mod r.
; ACL2 treats H as an implicit hypothesis (:doc meta-implicit-hypothesis): the rule applies
; only when the rewriter proves H in the current context. The rule is sound for every
; context, so it never makes a goal false; when a coefficient does not vanish it does
; nothing (the equation is then not a polynomial identity of the atoms).
;
; Structure. The parser and the canonical forms are syntactic and take the instance's
; function symbols as data, SYMS = (P ID ADD NEG SMUL INV). The correctness theorem
; mlc-meta-correct-generic is proved once, for an abstract evaluator mlc-ev (encapsulate)
; whose constraints say how it evaluates calls of the symbols (mlc-syms). An instance gets
; its meta rule by functional instantiation (def-module-theory, module-transfer.lisp); this
; book makes the instance for m-p, ..., m-smul, zr-inv: the meta rule m-lc-meta-correct, with
; the evaluator m-mev.
;
; Usage: include this book; the rule is enabled. (equal X Y) between module terms is then
; proved when it is an identity of the atoms and the side conditions H hold, e.g.
;   (implies (and (m-p a) (m-p d) (integerp e) (integerp c) ...)
;            (equal (m-add (m-smul (m-add (m-smul d r1) (m-neg (m-smul a e))) c) ...) ...))
; If the module rewrite rules first bring a goal into an unhelpful shape, one hint suffices:
;   :in-theory (disable m-algebra-rules)
; (m-normalize-theory, the rule and the closure facts H needs, stays enabled).
;
; Limits (by design; all are sound failures, the rule just does not fire):
;  - it does not use hypotheses: an equation U = V in the context is used through
;    defthm-m-lincomb (module-transfer.lisp), or by substituting a variable (ACL2 does that
;    for a hypothesis (equal var term));
;  - atoms are syntactic: two different terms with equal values are different atoms, and
;    (M-SMUL A S) needs (M-P A) for its atom A, so a term whose point argument is not known
;    to be a point (e.g. (M-SMUL (NTH I H) X) without (M-P (NTH I H))) blocks it;
;  - no division: INV(u) cancels only against the same atomic u (not against a sum such as
;    c - c'; divide with m-solve-smul instead); no expt, no other scalar functions (they are
;    atoms, which must be integers);
;  - every atomic scalar must be provably an integer in the context.

(in-package "ETSI-CD")

(include-book "module")

;; =============================================================================================
;; Syntax
;; =============================================================================================

;; SYMS = (P ID ADD NEG SMUL INV)
(defmacro mlc-p-sym (syms) `(nth 0 ,syms))
(defmacro mlc-id-sym (syms) `(nth 1 ,syms))
(defmacro mlc-add-sym (syms) `(nth 2 ,syms))
(defmacro mlc-neg-sym (syms) `(nth 3 ,syms))
(defmacro mlc-smul-sym (syms) `(nth 4 ,syms))
(defmacro mlc-inv-sym (syms) `(nth 5 ,syms))

;; ---------------------------------------------------------------------------------------------
;; Polynomials over the integers in atomic scalar terms. A monomial is (C . VARS), the
;; integer C times the product of the atoms VARS; a polynomial is a list of monomials, their
;; sum. Constructors fix coefficients with ifix, so the semantics needs no invariant.

(defun mlc-mono-mul (m1 m2)
  (cons (* (ifix (car m1)) (ifix (car m2)))
        (append (cdr m1) (cdr m2))))

(defun mlc-mono-poly-mul (m p)
  (if (endp p)
      nil
    (cons (mlc-mono-mul m (car p))
          (mlc-mono-poly-mul m (cdr p)))))

(defun mlc-poly-mul (p q)
  (if (endp p)
      nil
    (append (mlc-mono-poly-mul (car p) q)
            (mlc-poly-mul (cdr p) q))))

;; The polynomial of a scalar term.
(defun mlc-spoly (x)
  (cond ((atom x) (list (cons 1 (list x))))
        ((eq (car x) 'quote)
         (if (integerp (cadr x))
             (list (cons (cadr x) nil))
           (list (cons 1 (list x)))))
        ((eq (car x) 'binary-+)
         (append (mlc-spoly (cadr x)) (mlc-spoly (caddr x))))
        ((eq (car x) 'binary-*)
         (mlc-poly-mul (mlc-spoly (cadr x)) (mlc-spoly (caddr x))))
        ((eq (car x) 'unary--)
         (mlc-mono-poly-mul '(-1) (mlc-spoly (cadr x))))
        ((and (eq (car x) 'mod)
              (equal (caddr x) (list 'quote *m-r*)))
         (mlc-spoly (cadr x)))
        ((eq (car x) 'ifix)
         (mlc-spoly (cadr x)))
        (t (list (cons 1 (list x))))))

;; The atomic scalars of a scalar term (the leaves of mlc-spoly's monomials).
(defun mlc-satoms (x)
  (cond ((atom x) (list x))
        ((eq (car x) 'quote)
         (if (integerp (cadr x))
             nil
           (list x)))
        ((or (eq (car x) 'binary-+)
             (eq (car x) 'binary-*))
         (append (mlc-satoms (cadr x)) (mlc-satoms (caddr x))))
        ((eq (car x) 'unary--)
         (mlc-satoms (cadr x)))
        ((and (eq (car x) 'mod)
              (equal (caddr x) (list 'quote *m-r*)))
         (mlc-satoms (cadr x)))
        ((eq (car x) 'ifix)
         (mlc-satoms (cadr x)))
        (t (list x))))

;; ---------------------------------------------------------------------------------------------
;; Canonical polynomials: sort the atoms of each monomial (lexorder), cancel u * INV(u),
;; merge monomials with the same atoms, reduce coefficients mod r, drop zeros.

(defun mlc-insert-var (v vars)
  (cond ((endp vars) (list v))
        ((lexorder v (car vars)) (cons v vars))
        (t (cons (car vars) (mlc-insert-var v (cdr vars))))))

(defun mlc-sort-vars (vars)
  (if (endp vars)
      nil
    (mlc-insert-var (car vars) (mlc-sort-vars (cdr vars)))))

;; The first V of VS of the form (INV U) with U a member of ALL other than V, or nil.
(defun mlc-find-inv-pair (vs all inv)
  (cond ((endp vs) nil)
        ((and (consp (car vs))
              (equal (car (car vs)) inv)
              (consp (cdr (car vs)))
              (not (equal (cadr (car vs)) (car vs)))
              (member-equal (cadr (car vs)) all))
         (car vs))
        (t (mlc-find-inv-pair (cdr vs) all inv))))

;; Cancels pairs U, (INV U) (N bounds the steps; N = (len vars) suffices).
(defun mlc-cancel-vars (vars inv n)
  (declare (xargs :measure (nfix n)))
  (if (zp n)
      vars
    (let ((v (mlc-find-inv-pair vars vars inv)))
      (if v
          (mlc-cancel-vars (remove1-equal (cadr v) (remove1-equal v vars)) inv (- n 1))
        vars))))

;; The U's that mlc-cancel-vars cancels.
(defun mlc-cancel-conds (vars inv n)
  (declare (xargs :measure (nfix n)))
  (if (zp n)
      nil
    (let ((v (mlc-find-inv-pair vars vars inv)))
      (if v
          (cons (cadr v)
                (mlc-cancel-conds (remove1-equal (cadr v) (remove1-equal v vars)) inv (- n 1)))
        nil))))

(defun mlc-norm-mono-vars (vars inv)
  (let ((s (mlc-sort-vars vars)))
    (mlc-cancel-vars s inv (len s))))

(defun mlc-norm-mono-conds (vars inv)
  (let ((s (mlc-sort-vars vars)))
    (mlc-cancel-conds s inv (len s))))

(defun mlc-norm-monos (p inv)
  (if (endp p)
      nil
    (cons (cons (ifix (caar p)) (mlc-norm-mono-vars (cdar p) inv))
          (mlc-norm-monos (cdr p) inv))))

(defun mlc-norm-conds (p inv)
  (if (endp p)
      nil
    (append (mlc-norm-mono-conds (cdar p) inv)
            (mlc-norm-conds (cdr p) inv))))

(defun mlc-insert-mono (m p)
  (cond ((endp p) (list m))
        ((equal (cdr m) (cdar p))
         (cons (cons (+ (ifix (car m)) (ifix (caar p))) (cdr m)) (cdr p)))
        ((lexorder (cdr m) (cdar p)) (cons m p))
        (t (cons (car p) (mlc-insert-mono m (cdr p))))))

(defun mlc-merge-monos (p)
  (if (endp p)
      nil
    (mlc-insert-mono (car p) (mlc-merge-monos (cdr p)))))

(defun mlc-reduce-coefs (p)
  (cond ((endp p) nil)
        ((equal (mod (ifix (caar p)) *m-r*) 0) (mlc-reduce-coefs (cdr p)))
        (t (cons (cons (mod (ifix (caar p)) *m-r*) (cdar p))
                 (mlc-reduce-coefs (cdr p))))))

(defun mlc-canon (p inv)
  (mlc-reduce-coefs (mlc-merge-monos (mlc-norm-monos p inv))))

;; ---------------------------------------------------------------------------------------------
;; Linear combinations of atomic points: a list of (ATOM . POLY), the sum of ATOM * POLY.

(defun mlc-lc-scale (lc q)
  (if (endp lc)
      nil
    (cons (cons (caar lc) (mlc-poly-mul (cdar lc) q))
          (mlc-lc-scale (cdr lc) q))))

;; The linear combination of a point term.
(defun mlc-lc (x syms)
  (cond ((atom x) (list (cons x '((1)))))
        ((equal (car x) (mlc-id-sym syms)) nil)
        ((equal (car x) (mlc-add-sym syms))
         (append (mlc-lc (cadr x) syms) (mlc-lc (caddr x) syms)))
        ((equal (car x) (mlc-neg-sym syms))
         (mlc-lc-scale (mlc-lc (cadr x) syms) '((-1))))
        ((equal (car x) (mlc-smul-sym syms))
         (mlc-lc-scale (mlc-lc (cadr x) syms) (mlc-spoly (caddr x))))
        (t (list (cons x '((1)))))))

;; The atomic scalars of the multipliers in a point term.
(defun mlc-lc-satoms (x syms)
  (cond ((atom x) nil)
        ((equal (car x) (mlc-id-sym syms)) nil)
        ((equal (car x) (mlc-add-sym syms))
         (append (mlc-lc-satoms (cadr x) syms) (mlc-lc-satoms (caddr x) syms)))
        ((equal (car x) (mlc-neg-sym syms))
         (mlc-lc-satoms (cadr x) syms))
        ((equal (car x) (mlc-smul-sym syms))
         (append (mlc-lc-satoms (cadr x) syms) (mlc-satoms (caddr x))))
        (t nil)))

;; X - Y.
(defun mlc-diff (x y syms)
  (append (mlc-lc x syms)
          (mlc-lc-scale (mlc-lc y syms) '((-1)))))

;; Collecting the terms of the same atom (syntactic equality).
(defun mlc-group-insert (atom p acc)
  (cond ((endp acc) (list (cons atom p)))
        ((equal atom (caar acc))
         (cons (cons atom (append p (cdar acc))) (cdr acc)))
        (t (cons (car acc) (mlc-group-insert atom p (cdr acc))))))

(defun mlc-group (lc acc)
  (if (endp lc)
      acc
    (mlc-group (cdr lc) (mlc-group-insert (caar lc) (cdar lc) acc))))

(defun mlc-all-zero (g inv)
  (if (endp g)
      t
    (and (null (mlc-canon (cdar g) inv))
         (mlc-all-zero (cdr g) inv))))

(defun mlc-all-conds (g inv)
  (if (endp g)
      nil
    (append (mlc-norm-conds (cdar g) inv)
            (mlc-all-conds (cdr g) inv))))

;; ---------------------------------------------------------------------------------------------
;; The side conditions, as a term

(defun mlc-conj (lst)
  (if (endp lst)
      ''t
    (list 'if (car lst) (mlc-conj (cdr lst)) ''nil)))

(defun mlc-p-hyps (atoms psym)
  (if (endp atoms)
      nil
    (cons (list psym (car atoms))
          (mlc-p-hyps (cdr atoms) psym))))

(defun mlc-int-hyps (atoms)
  (if (endp atoms)
      nil
    (cons (list 'integerp (car atoms))
          (mlc-int-hyps (cdr atoms)))))

(defun mlc-nz-hyps (us)
  (if (endp us)
      nil
    (cons (list 'if (list 'integerp (car us))
                (list 'not (list 'equal (list 'mod (car us) (list 'quote *m-r*)) ''0))
                ''nil)
          (mlc-nz-hyps (cdr us)))))

(defun mlc-module-termp (x syms)
  (and (consp x)
       (or (equal (car x) (mlc-id-sym syms))
           (equal (car x) (mlc-add-sym syms))
           (equal (car x) (mlc-neg-sym syms))
           (equal (car x) (mlc-smul-sym syms)))))

(defun mlc-hyp-term (x y syms)
  (let* ((d (mlc-diff x y syms))
         (g (mlc-group d nil)))
    (mlc-conj (append (mlc-p-hyps (remove-duplicates-equal (strip-cars d)) (mlc-p-sym syms))
                      (mlc-int-hyps (remove-duplicates-equal
                                     (append (mlc-lc-satoms x syms) (mlc-lc-satoms y syms))))
                      (mlc-nz-hyps (mlc-all-conds g (mlc-inv-sym syms)))))))

;; The metafunction: (equal X Y) with X or Y a module term, X - Y = 0 as a linear
;; combination  ==>  (if H 't (equal X Y)).
(defun mlc-meta (x syms)
  (if (and (consp x)
           (eq (car x) 'equal)
           (consp (cdr x))
           (consp (cddr x))
           (or (mlc-module-termp (cadr x) syms)
               (mlc-module-termp (caddr x) syms))
           (mlc-all-zero (mlc-group (mlc-diff (cadr x) (caddr x) syms) nil)
                         (mlc-inv-sym syms)))
      (list 'if (mlc-hyp-term (cadr x) (caddr x) syms) ''t x)
    x))

;; =============================================================================================
;; Semantics: an abstract evaluator
;; =============================================================================================

;; The evaluator of the m-* instance (also the witness of the abstract one).
(defevaluator m-mev m-mev-list
  ((m-p x) (m-id) (m-add x y) (m-neg x) (m-smul x y) (zr-inv x)
   (binary-+ x y) (binary-* x y) (unary-- x) (mod x y) (ifix x) (integerp x)
   (if x y z) (equal x y) (not x)))

;; (mlc-syms): the symbols (P ID ADD NEG SMUL INV) of an instance; (mlc-ev x a) evaluates
;; their calls with m-p, ..., m-smul and the inverse mlc-inv, and the scalar operations.
(encapsulate
  (((mlc-ev * *) => *)
   ((mlc-inv *) => *)
   ((mlc-syms) => *))

  (local (defun mlc-ev (x a) (m-mev x a)))
  (local (defun mlc-inv (x) (zr-inv x)))
  (local (defun mlc-syms () '(m-p m-id m-add m-neg m-smul zr-inv)))

  (defthm consp-of-mlc-syms
    (consp (mlc-syms))
    :rule-classes :type-prescription)

  (defthm integerp-of-mlc-inv
    (integerp (mlc-inv x))
    :rule-classes :type-prescription)

  (defthm mlc-inv-correct
    (implies (and (integerp x)
                  (not (equal (mod x *m-r*) 0)))
             (equal (mod (* x (mlc-inv x)) *m-r*) 1)))

  (defthm mlc-ev-of-quote
    (implies (and (consp x) (equal (car x) 'quote))
             (equal (mlc-ev x a) (cadr x))))

  (defthm mlc-ev-of-p-call
    (implies (and (consp x) (equal (car x) (nth 0 (mlc-syms))))
             (equal (mlc-ev x a) (m-p (mlc-ev (cadr x) a)))))

  (defthm mlc-ev-of-id-call
    (implies (and (consp x) (equal (car x) (nth 1 (mlc-syms))))
             (equal (mlc-ev x a) (m-id))))

  (defthm mlc-ev-of-add-call
    (implies (and (consp x) (equal (car x) (nth 2 (mlc-syms))))
             (equal (mlc-ev x a) (m-add (mlc-ev (cadr x) a) (mlc-ev (caddr x) a)))))

  (defthm mlc-ev-of-neg-call
    (implies (and (consp x) (equal (car x) (nth 3 (mlc-syms))))
             (equal (mlc-ev x a) (m-neg (mlc-ev (cadr x) a)))))

  (defthm mlc-ev-of-smul-call
    (implies (and (consp x) (equal (car x) (nth 4 (mlc-syms))))
             (equal (mlc-ev x a) (m-smul (mlc-ev (cadr x) a) (mlc-ev (caddr x) a)))))

  (defthm mlc-ev-of-inv-call
    (implies (and (consp x) (equal (car x) (nth 5 (mlc-syms))))
             (equal (mlc-ev x a) (mlc-inv (mlc-ev (cadr x) a)))))

  (defthm mlc-ev-of-binary-+-call
    (implies (and (consp x) (equal (car x) 'binary-+))
             (equal (mlc-ev x a) (+ (mlc-ev (cadr x) a) (mlc-ev (caddr x) a)))))

  (defthm mlc-ev-of-binary-*-call
    (implies (and (consp x) (equal (car x) 'binary-*))
             (equal (mlc-ev x a) (* (mlc-ev (cadr x) a) (mlc-ev (caddr x) a)))))

  (defthm mlc-ev-of-unary---call
    (implies (and (consp x) (equal (car x) 'unary--))
             (equal (mlc-ev x a) (- (mlc-ev (cadr x) a)))))

  (defthm mlc-ev-of-mod-call
    (implies (and (consp x) (equal (car x) 'mod))
             (equal (mlc-ev x a) (mod (mlc-ev (cadr x) a) (mlc-ev (caddr x) a)))))

  (defthm mlc-ev-of-ifix-call
    (implies (and (consp x) (equal (car x) 'ifix))
             (equal (mlc-ev x a) (ifix (mlc-ev (cadr x) a)))))

  (defthm mlc-ev-of-integerp-call
    (implies (and (consp x) (equal (car x) 'integerp))
             (equal (mlc-ev x a) (integerp (mlc-ev (cadr x) a)))))

  (defthm mlc-ev-of-if-call
    (implies (and (consp x) (equal (car x) 'if))
             (equal (mlc-ev x a) (if (mlc-ev (cadr x) a)
                                     (mlc-ev (caddr x) a)
                                   (mlc-ev (cadddr x) a)))))

  (defthm mlc-ev-of-equal-call
    (implies (and (consp x) (equal (car x) 'equal))
             (equal (mlc-ev x a) (equal (mlc-ev (cadr x) a) (mlc-ev (caddr x) a)))))

  (defthm mlc-ev-of-not-call
    (implies (and (consp x) (equal (car x) 'not))
             (equal (mlc-ev x a) (not (mlc-ev (cadr x) a))))))

;; ---------------------------------------------------------------------------------------------
;; Values

(defun mlc-vars-eval (vars a)
  (if (endp vars)
      1
    (* (ifix (mlc-ev (car vars) a))
       (mlc-vars-eval (cdr vars) a))))

(defun mlc-peval (p a)
  (if (endp p)
      0
    (+ (* (ifix (caar p)) (mlc-vars-eval (cdar p) a))
       (mlc-peval (cdr p) a))))

(defun mlc-lc-eval (lc a)
  (if (endp lc)
      (m-id)
    (m-add (m-smul (mlc-ev (caar lc) a) (mlc-peval (cdar lc) a))
           (mlc-lc-eval (cdr lc) a))))

(defun mlc-all-ints (lst a)
  (if (endp lst)
      t
    (and (integerp (mlc-ev (car lst) a))
         (mlc-all-ints (cdr lst) a))))

(defun mlc-all-points (lst a)
  (if (endp lst)
      t
    (and (m-p (mlc-ev (car lst) a))
         (mlc-all-points (cdr lst) a))))

(defun mlc-all-nz (lst a)
  (if (endp lst)
      t
    (and (integerp (mlc-ev (car lst) a))
         (not (equal (mod (mlc-ev (car lst) a) *m-r*) 0))
         (mlc-all-nz (cdr lst) a))))

(defun mlc-all-true (lst a)
  (if (endp lst)
      t
    (and (mlc-ev (car lst) a)
         (mlc-all-true (cdr lst) a))))

;; ---------------------------------------------------------------------------------------------
;; Integer arithmetic. The arithmetic library is used only in this encapsulate, for ring
;; identities; the structural proofs below run in the default theory.

(local
 (encapsulate
   ()
   (local (include-book "arithmetic-5/top" :dir :system))

   (defthm mlc-plus-mod-mod
     (implies (and (integerp a) (integerp b))
              (equal (mod (+ (mod a *m-r*) (mod b *m-r*)) *m-r*)
                     (mod (+ a b) *m-r*)))
     :rule-classes nil)

   (defthm mlc-times-mod-mod
     (implies (and (integerp a) (integerp b))
              (equal (mod (* (mod a *m-r*) (mod b *m-r*)) *m-r*)
                     (mod (* a b) *m-r*)))
     :rule-classes nil)

   (defthm mlc-mod-mod
     (implies (integerp a)
              (equal (mod (mod a *m-r*) *m-r*)
                     (mod a *m-r*))))

   (defthm mlc-integerp-mod
     (implies (integerp a)
              (integerp (mod a *m-r*)))
     :rule-classes :type-prescription)

   (defthm mlc-times-minus-one
     (equal (* -1 x) (- x)))

   (defthm mlc-times-zero
     (equal (* 0 x) 0))

   (defthm mlc-mod-one
     (equal (mod 1 *m-r*) 1))

   (defthm integerp-of-mlc-vars-eval
     (integerp (mlc-vars-eval vars a))
     :rule-classes :type-prescription)

   (defthm integerp-of-mlc-peval
     (integerp (mlc-peval p a))
     :rule-classes :type-prescription)

   (defthm mlc-vars-eval-of-append
     (equal (mlc-vars-eval (append v1 v2) a)
            (* (mlc-vars-eval v1 a) (mlc-vars-eval v2 a))))

   (defthm mlc-peval-of-append
     (equal (mlc-peval (append p q) a)
            (+ (mlc-peval p a) (mlc-peval q a))))

   (defthm mlc-peval-of-mono-poly-mul
     (equal (mlc-peval (mlc-mono-poly-mul m p) a)
            (* (ifix (car m)) (mlc-vars-eval (cdr m) a) (mlc-peval p a))))

   (defthm mlc-peval-of-poly-mul
     (equal (mlc-peval (mlc-poly-mul p q) a)
            (* (mlc-peval p a) (mlc-peval q a))))

   (defthm mlc-vars-eval-of-insert-var
     (equal (mlc-vars-eval (mlc-insert-var v vars) a)
            (* (ifix (mlc-ev v a)) (mlc-vars-eval vars a))))

   (defthm mlc-vars-eval-of-sort-vars
     (equal (mlc-vars-eval (mlc-sort-vars vars) a)
            (mlc-vars-eval vars a)))

   (defthm mlc-vars-eval-of-remove1
     (implies (member-equal v vars)
              (equal (mlc-vars-eval vars a)
                     (* (ifix (mlc-ev v a)) (mlc-vars-eval (remove1-equal v vars) a))))
     :rule-classes nil)

   ;; VARS = V U REST  ==>  value(VARS) = (u v) value(REST)
   (defthm mlc-vars-eval-of-remove1-2
     (implies (and (member-equal v vars)
                   (member-equal u (remove1-equal v vars)))
              (equal (mlc-vars-eval vars a)
                     (* (* (ifix (mlc-ev u a)) (ifix (mlc-ev v a)))
                        (mlc-vars-eval (remove1-equal u (remove1-equal v vars)) a))))
     :rule-classes nil
     :hints (("Goal" :use (mlc-vars-eval-of-remove1
                           (:instance mlc-vars-eval-of-remove1
                                      (v u) (vars (remove1-equal v vars)))))))

   (defthm mlc-peval-of-insert-mono
     (equal (mlc-peval (mlc-insert-mono m p) a)
            (+ (* (ifix (car m)) (mlc-vars-eval (cdr m) a))
               (mlc-peval p a))))

   (defthm mlc-peval-of-merge-monos
     (equal (mlc-peval (mlc-merge-monos p) a)
            (mlc-peval p a)))))

(local
 (defthm mlc-mod-plus-congruence
   (implies (and (integerp a) (integerp a2) (integerp b) (integerp b2)
                 (equal (mod a *m-r*) (mod a2 *m-r*))
                 (equal (mod b *m-r*) (mod b2 *m-r*)))
            (equal (mod (+ a b) *m-r*) (mod (+ a2 b2) *m-r*)))
   :rule-classes nil
   :hints (("Goal" :use ((:instance mlc-plus-mod-mod (a a) (b b))
                         (:instance mlc-plus-mod-mod (a a2) (b b2)))
            :in-theory (theory 'minimal-theory)))))

(local
 (defthm mlc-mod-times-congruence
   (implies (and (integerp a) (integerp a2) (integerp b) (integerp b2)
                 (equal (mod a *m-r*) (mod a2 *m-r*))
                 (equal (mod b *m-r*) (mod b2 *m-r*)))
            (equal (mod (* a b) *m-r*) (mod (* a2 b2) *m-r*)))
   :rule-classes nil
   :hints (("Goal" :use ((:instance mlc-times-mod-mod (a a) (b b))
                         (:instance mlc-times-mod-mod (a a2) (b b2)))
            :in-theory (theory 'minimal-theory)))))

;; ---------------------------------------------------------------------------------------------
;; The polynomial of a scalar term has its value mod r

(local
 (defthm mlc-all-ints-of-append
   (equal (mlc-all-ints (append x y) a)
          (and (mlc-all-ints x a) (mlc-all-ints y a)))))

(local
 (defthm mlc-spoly-correct
   (implies (mlc-all-ints (mlc-satoms x) a)
            (and (integerp (mlc-ev x a))
                 (equal (mod (mlc-peval (mlc-spoly x) a) *m-r*)
                        (mod (mlc-ev x a) *m-r*))))
   :hints (("Goal" :induct (mlc-spoly x))
           (and stable-under-simplificationp
                '(:use ((:instance mlc-mod-plus-congruence
                                   (a (mlc-peval (mlc-spoly (cadr x)) a))
                                   (a2 (mlc-ev (cadr x) a))
                                   (b (mlc-peval (mlc-spoly (caddr x)) a))
                                   (b2 (mlc-ev (caddr x) a)))
                        (:instance mlc-mod-times-congruence
                                   (a (mlc-peval (mlc-spoly (cadr x)) a))
                                   (a2 (mlc-ev (cadr x) a))
                                   (b (mlc-peval (mlc-spoly (caddr x)) a))
                                   (b2 (mlc-ev (caddr x) a)))
                        (:instance mlc-mod-times-congruence
                                   (a -1) (a2 -1)
                                   (b (mlc-peval (mlc-spoly (cadr x)) a))
                                   (b2 (mlc-ev (cadr x) a)))))))))

;; ---------------------------------------------------------------------------------------------
;; Canonical polynomials have the value mod r

(local
 (defthm mlc-find-inv-pair-shape
   (let ((v (mlc-find-inv-pair vs all inv)))
     (implies v
              (and (member-equal v vs)
                   (consp v)
                   (equal (car v) inv)
                   (not (equal (cadr v) v))
                   (member-equal (cadr v) all))))))

(local
 (defthm mlc-member-of-remove1
   (implies (and (member-equal u vars)
                 (not (equal u v)))
            (member-equal u (remove1-equal v vars)))))

;; One cancellation: vars = V U REST with V = (INV U).
(local
 (defthm mlc-cancel-one
   (implies (and (member-equal v vars)
                 (consp v)
                 (equal (car v) (nth 5 (mlc-syms)))
                 (not (equal (cadr v) v))
                 (member-equal (cadr v) vars)
                 (integerp (mlc-ev (cadr v) a))
                 (not (equal (mod (mlc-ev (cadr v) a) *m-r*) 0)))
            (equal (mod (mlc-vars-eval vars a) *m-r*)
                   (mod (mlc-vars-eval (remove1-equal (cadr v) (remove1-equal v vars)) a)
                        *m-r*)))
   :hints (("Goal" :use ((:instance mlc-vars-eval-of-remove1-2 (v v) (u (cadr v)) (vars vars))
                         (:instance mlc-ev-of-inv-call (x v))
                         (:instance mlc-inv-correct (x (mlc-ev (cadr v) a)))
                         (:instance mlc-mod-times-congruence
                                    (a (* (mlc-ev (cadr v) a) (mlc-inv (mlc-ev (cadr v) a))))
                                    (a2 1)
                                    (b (mlc-vars-eval (remove1-equal (cadr v)
                                                                     (remove1-equal v vars))
                                                      a))
                                    (b2 (mlc-vars-eval (remove1-equal (cadr v)
                                                                      (remove1-equal v vars))
                                                       a))))
            :in-theory (disable mlc-inv-correct mlc-ev-of-inv-call)))))

(local
 (defthm mlc-cancel-vars-correct
   (implies (and (equal inv (nth 5 (mlc-syms)))
                 (mlc-all-nz (mlc-cancel-conds vars inv n) a))
            (equal (mod (mlc-vars-eval (mlc-cancel-vars vars inv n) a) *m-r*)
                   (mod (mlc-vars-eval vars a) *m-r*)))
   :hints (("Goal" :induct (mlc-cancel-vars vars inv n)
            :in-theory (disable mlc-find-inv-pair))
           (and stable-under-simplificationp
                '(:use ((:instance mlc-cancel-one
                                   (v (mlc-find-inv-pair vars vars (nth 5 (mlc-syms)))))
                        (:instance mlc-find-inv-pair-shape (vs vars) (all vars)
                                   (inv (nth 5 (mlc-syms)))))
                  :in-theory (disable mlc-cancel-one mlc-find-inv-pair-shape
                                      mlc-find-inv-pair))))))

(local
 (defthm mlc-all-nz-of-append
   (equal (mlc-all-nz (append x y) a)
          (and (mlc-all-nz x a) (mlc-all-nz y a)))))

(local
 (defthm mlc-peval-of-norm-monos
   (implies (and (equal inv (nth 5 (mlc-syms)))
                 (mlc-all-nz (mlc-norm-conds p inv) a))
            (equal (mod (mlc-peval (mlc-norm-monos p inv) a) *m-r*)
                   (mod (mlc-peval p a) *m-r*)))
   :hints (("Goal" :induct (mlc-norm-monos p inv)
            :in-theory (disable mlc-norm-mono-vars mlc-norm-mono-conds))
           (and stable-under-simplificationp
                '(:use ((:instance mlc-cancel-vars-correct
                                   (inv (nth 5 (mlc-syms)))
                                   (vars (mlc-sort-vars (cdar p)))
                                   (n (len (mlc-sort-vars (cdar p)))))
                        (:instance mlc-mod-plus-congruence
                                   (a (* (ifix (caar p))
                                         (mlc-vars-eval (mlc-norm-mono-vars (cdar p)
                                                                            (nth 5 (mlc-syms)))
                                                        a)))
                                   (a2 (* (ifix (caar p)) (mlc-vars-eval (cdar p) a)))
                                   (b (mlc-peval (mlc-norm-monos (cdr p) (nth 5 (mlc-syms)))
                                                 a))
                                   (b2 (mlc-peval (cdr p) a)))
                        (:instance mlc-mod-times-congruence
                                   (a (ifix (caar p))) (a2 (ifix (caar p)))
                                   (b (mlc-vars-eval (mlc-norm-mono-vars (cdar p)
                                                                         (nth 5 (mlc-syms)))
                                                     a))
                                   (b2 (mlc-vars-eval (cdar p) a))))
                  :in-theory (e/d (mlc-norm-mono-vars mlc-norm-mono-conds)
                                  (mlc-cancel-vars-correct)))))))

(local
 (defthm mlc-peval-of-reduce-coefs
   (equal (mod (mlc-peval (mlc-reduce-coefs p) a) *m-r*)
          (mod (mlc-peval p a) *m-r*))
   :hints (("Goal" :induct (mlc-reduce-coefs p))
           (and stable-under-simplificationp
                '(:use ((:instance mlc-mod-plus-congruence
                                   (a (* (mod (ifix (caar p)) *m-r*) (mlc-vars-eval (cdar p) a)))
                                   (a2 (* (ifix (caar p)) (mlc-vars-eval (cdar p) a)))
                                   (b (mlc-peval (mlc-reduce-coefs (cdr p)) a))
                                   (b2 (mlc-peval (cdr p) a)))
                        (:instance mlc-mod-times-congruence
                                   (a (mod (ifix (caar p)) *m-r*)) (a2 (ifix (caar p)))
                                   (b (mlc-vars-eval (cdar p) a)) (b2 (mlc-vars-eval (cdar p) a)))
                        (:instance mlc-mod-plus-congruence
                                   (a 0)
                                   (a2 (* (ifix (caar p)) (mlc-vars-eval (cdar p) a)))
                                   (b (mlc-peval (mlc-reduce-coefs (cdr p)) a))
                                   (b2 (mlc-peval (cdr p) a)))
                        (:instance mlc-mod-times-congruence
                                   (a 0) (a2 (ifix (caar p)))
                                   (b (mlc-vars-eval (cdar p) a))
                                   (b2 (mlc-vars-eval (cdar p) a)))))))))

;; A polynomial whose canonical form is empty is 0 mod r.
(local
 (defthm mlc-canon-nil-correct
   (implies (and (equal inv (nth 5 (mlc-syms)))
                 (mlc-all-nz (mlc-norm-conds p inv) a)
                 (not (mlc-canon p inv)))
            (equal (mod (mlc-peval p a) *m-r*) 0))
   :hints (("Goal" :use ((:instance mlc-peval-of-reduce-coefs
                                    (p (mlc-merge-monos (mlc-norm-monos p inv))))
                         mlc-peval-of-norm-monos)
            :in-theory (disable mlc-peval-of-reduce-coefs mlc-peval-of-norm-monos)))))

;; ---------------------------------------------------------------------------------------------
;; Linear combinations

(local
 (defthm m-p-of-mlc-lc-eval
   (m-p (mlc-lc-eval lc a))))

(local
 (defthm strip-cars-of-append
   (equal (strip-cars (append x y))
          (append (strip-cars x) (strip-cars y)))))

(local
 (defthm mlc-lc-eval-of-append
   (equal (mlc-lc-eval (append l1 l2) a)
          (m-add (mlc-lc-eval l1 a) (mlc-lc-eval l2 a)))))

(local
 (defthm mlc-all-points-of-append
   (equal (mlc-all-points (append x y) a)
          (and (mlc-all-points x a) (mlc-all-points y a)))))

(local
 (defthm strip-cars-of-mlc-lc-scale
   (equal (strip-cars (mlc-lc-scale lc q))
          (strip-cars lc))))

(local
 (defthm mlc-lc-eval-of-lc-scale
   (implies (mlc-all-points (strip-cars lc) a)
            (equal (mlc-lc-eval (mlc-lc-scale lc q) a)
                   (m-smul (mlc-lc-eval lc a) (mlc-peval q a))))))

(local
 (defthm mlc-lc-correct
   (implies (and (equal syms (mlc-syms))
                 (mlc-all-points (strip-cars (mlc-lc x syms)) a)
                 (mlc-all-ints (mlc-lc-satoms x syms) a))
            (and (m-p (mlc-ev x a))
                 (equal (mlc-ev x a)
                        (mlc-lc-eval (mlc-lc x syms) a))))
   ;; Induction cases (mlc-lc's scheme): *1/1 atom, *1/2 ID, *1/3 ADD, *1/4 NEG,
   ;; *1/5 SMUL, *1/6 other.
   :hints (("Goal" :induct (mlc-lc x syms)
            :in-theory (disable m-smul-equal-id m-smul-injective-point
                                m-smul-injective-scalar))
           ("Subgoal *1/5"
            :use ((:instance m-smul-mod-equal
                             (p (mlc-ev (cadr x) a))
                             (a (mlc-ev (caddr x) a))
                             (b (mlc-peval (mlc-spoly (caddr x)) a)))
                  (:instance mlc-spoly-correct (x (caddr x))))
            :in-theory (disable m-smul-equal-id m-smul-injective-point
                                m-smul-injective-scalar mlc-spoly-correct)))))

;; Grouping
(local
 (defthm mlc-group-insert-correct
   (implies (and (m-p (mlc-ev atom a))
                 (mlc-all-points (strip-cars acc) a))
            (and (equal (mlc-lc-eval (mlc-group-insert atom p acc) a)
                        (m-add (m-smul (mlc-ev atom a) (mlc-peval p a))
                               (mlc-lc-eval acc a)))
                 (mlc-all-points (strip-cars (mlc-group-insert atom p acc)) a)))))

(local
 (defthm mlc-group-correct
   (implies (and (mlc-all-points (strip-cars lc) a)
                 (mlc-all-points (strip-cars acc) a))
            (and (equal (mlc-lc-eval (mlc-group lc acc) a)
                        (m-add (mlc-lc-eval lc a) (mlc-lc-eval acc a)))
                 (mlc-all-points (strip-cars (mlc-group lc acc)) a)))))

(local
 (defthm mlc-all-zero-correct
   (implies (and (equal inv (nth 5 (mlc-syms)))
                 (mlc-all-zero g inv)
                 (mlc-all-points (strip-cars g) a)
                 (mlc-all-nz (mlc-all-conds g inv) a))
            (equal (mlc-lc-eval g a) (m-id)))
   :hints (("Goal" :induct (mlc-all-zero g inv))
           ("Subgoal *1/2" :use ((:instance mlc-canon-nil-correct (p (cdar g)))
                                 (:instance m-smul-mod-equal
                                            (p (mlc-ev (caar g) a))
                                            (a (mlc-peval (cdar g) a))
                                            (b 0)))
            :in-theory (disable mlc-canon-nil-correct)))))

;; ---------------------------------------------------------------------------------------------
;; The side conditions

(local
 (defthm mlc-all-true-of-append
   (equal (mlc-all-true (append x y) a)
          (and (mlc-all-true x a) (mlc-all-true y a)))))

(local
 (defthm mlc-ev-of-conj
   (iff (mlc-ev (mlc-conj lst) a)
        (mlc-all-true lst a))))

(local
 (defthm mlc-ev-of-p-hyp
   (equal (mlc-ev (list (car (mlc-syms)) u) a)
          (m-p (mlc-ev u a)))
   :hints (("Goal" :use (:instance mlc-ev-of-p-call (x (list (car (mlc-syms)) u)))
            :in-theory (disable mlc-ev-of-p-call)))))

(local
 (defthm mlc-all-true-of-p-hyps
   (equal (mlc-all-true (mlc-p-hyps atoms (car (mlc-syms))) a)
          (mlc-all-points atoms a))))

(local
 (defthm mlc-all-true-of-int-hyps
   (equal (mlc-all-true (mlc-int-hyps atoms) a)
          (mlc-all-ints atoms a))))

(local
 (defthm mlc-all-true-of-nz-hyps
   (equal (mlc-all-true (mlc-nz-hyps us) a)
          (mlc-all-nz us a))))

(local
 (defthm mlc-all-points-member
   (implies (and (mlc-all-points lst a) (member-equal x lst))
            (m-p (mlc-ev x a)))))

(local
 (defthm mlc-all-points-of-remove-duplicates
   (equal (mlc-all-points (remove-duplicates-equal lst) a)
          (mlc-all-points lst a))))

(local
 (defthm mlc-all-ints-member
   (implies (and (mlc-all-ints lst a) (member-equal x lst))
            (integerp (mlc-ev x a)))))

(local
 (defthm mlc-all-ints-of-remove-duplicates
   (equal (mlc-all-ints (remove-duplicates-equal lst) a)
          (mlc-all-ints lst a))))

(local
 (defthm mlc-all-nz-member
   (implies (and (mlc-all-nz lst a) (member-equal x lst))
            (and (integerp (mlc-ev x a))
                 (not (equal (mod (mlc-ev x a) *m-r*) 0))))))

;; ---------------------------------------------------------------------------------------------
;; Correctness

;; The side conditions H give the hypotheses of the lemmas above.
(local
 (defthm mlc-hyp-term-facts
   (implies (mlc-ev (mlc-hyp-term x y (mlc-syms)) a)
            (and (mlc-all-points (strip-cars (mlc-lc x (mlc-syms))) a)
                 (mlc-all-points (strip-cars (mlc-lc y (mlc-syms))) a)
                 (mlc-all-ints (mlc-lc-satoms x (mlc-syms)) a)
                 (mlc-all-ints (mlc-lc-satoms y (mlc-syms)) a)
                 (mlc-all-nz (mlc-all-conds (mlc-group (mlc-diff x y (mlc-syms)) nil)
                                            (nth 5 (mlc-syms)))
                             a)))
   :rule-classes nil
   :hints (("Goal" :in-theory (disable mlc-group mlc-all-conds mlc-lc mlc-lc-satoms
                                       mlc-lc-scale)))))

;; The value of X - Y.
(local
 (defthm mlc-diff-correct
   (implies (and (mlc-all-points (strip-cars (mlc-lc x (mlc-syms))) a)
                 (mlc-all-points (strip-cars (mlc-lc y (mlc-syms))) a)
                 (mlc-all-ints (mlc-lc-satoms x (mlc-syms)) a)
                 (mlc-all-ints (mlc-lc-satoms y (mlc-syms)) a))
            (and (equal (mlc-lc-eval (mlc-diff x y (mlc-syms)) a)
                        (m-add (mlc-ev x a) (m-neg (mlc-ev y a))))
                 (mlc-all-points (strip-cars (mlc-diff x y (mlc-syms))) a)))
   :rule-classes nil
   :hints (("Goal" :use ((:instance mlc-lc-correct (x x) (syms (mlc-syms)))
                         (:instance mlc-lc-correct (x y) (syms (mlc-syms))))
            :in-theory (disable mlc-lc-correct mlc-lc mlc-lc-satoms mlc-lc-scale)))))

(local
 (defthm mlc-hyp-term-correct
   (implies (and (mlc-ev (mlc-hyp-term x y (mlc-syms)) a)
                 (mlc-all-zero (mlc-group (mlc-diff x y (mlc-syms)) nil) (nth 5 (mlc-syms))))
            (equal (mlc-ev x a) (mlc-ev y a)))
   :hints (("Goal" :use (mlc-hyp-term-facts
                         mlc-diff-correct
                         (:instance mlc-lc-correct (x x) (syms (mlc-syms)))
                         (:instance mlc-lc-correct (x y) (syms (mlc-syms)))
                         (:instance mlc-group-correct (lc (mlc-diff x y (mlc-syms))) (acc nil))
                         (:instance mlc-all-zero-correct
                                    (g (mlc-group (mlc-diff x y (mlc-syms)) nil))
                                    (inv (nth 5 (mlc-syms))))
                         (:instance m-equal-iff-difference (x (mlc-ev x a)) (y (mlc-ev y a))))
            :in-theory (disable mlc-lc-correct mlc-group-correct mlc-all-zero-correct
                                mlc-hyp-term mlc-diff mlc-group mlc-all-zero mlc-all-conds
                                mlc-lc mlc-lc-satoms mlc-lc-scale)))))

(defthm mlc-meta-correct-generic
  (equal (mlc-ev x a)
         (mlc-ev (mlc-meta x (mlc-syms)) a))
  :hints (("Goal" :use ((:instance mlc-hyp-term-correct (x (cadr x)) (y (caddr x))))
           :in-theory (disable mlc-hyp-term-correct mlc-hyp-term mlc-diff mlc-group
                               mlc-all-zero mlc-module-termp))))

;; =============================================================================================
;; The instance for m-p, m-id, m-add, m-neg, m-smul, zr-inv
;; =============================================================================================

(defun m-lc-meta (x)
  (mlc-meta x '(m-p m-id m-add m-neg m-smul zr-inv)))

(defthm m-lc-meta-correct
  (equal (m-mev x a)
         (m-mev (m-lc-meta x) a))
  :hints (("Goal" :use ((:functional-instance mlc-meta-correct-generic
                                              (mlc-ev m-mev)
                                              (mlc-inv zr-inv)
                                              (mlc-syms (lambda ()
                                                          '(m-p m-id m-add m-neg m-smul
                                                                zr-inv)))))))
  :rule-classes ((:meta :trigger-fns (equal))))

;; The normalizer and the facts its side conditions need (closure, the type of zr-inv).
;; Enabled by default. For a goal whose module terms the algebra rules would rewrite into an
;; unhelpful shape: :in-theory (e/d (m-normalize-theory) (m-algebra-rules)).
(deftheory m-normalize-theory
  '(m-lc-meta-correct m-p-booleanp m-p-of-m-id m-p-of-m-add m-p-of-m-neg m-p-of-m-smul
    (:type-prescription natp-of-zr-inv)))
