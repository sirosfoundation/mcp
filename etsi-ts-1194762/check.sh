#!/usr/bin/env bash
# Copyright (c) 2026 The SIROS Foundation
# SPDX-License-Identifier: Apache-2.0
#
# Certifies every ACL2 book of this package from source and loads them all in one ACL2
# session. Exit 0 only when every step passes.
#   1. scan: no ACL2 source uses skip-proofs, defaxiom, defttag, set-ld-skip-proofsp, program
#      mode, set-guard-checking or defattach; and every source file (.lisp, .acl2, .lsp, .sh)
#      carries the Apache-2.0 SPDX line and the copyright line in its first five lines;
#   2. ACL2: $ACL2_DIR/saved_acl2 is ACL2 Version 8.7 (else the script refuses to run); the
#      commit of $ACL2_DIR is printed when it is a git checkout;
#   3. certification: the sources (acl2/) are copied to a new temporary directory, which holds
#      no certificate, and every book is certified there with cert.pl of the community books;
#   4. one session: all books are included, certified, in one ACL2 session.
# Variables:
#   ACL2_DIR  ACL2 8.7 and its community books (default ~/acl2): $ACL2_DIR/saved_acl2 and
#             $ACL2_DIR/books/build/cert.pl;
#   JOBS      parallel certification jobs (default 2);
#   KEEP      if set, keep the temporary directory (it is also kept when a step fails).
set -euo pipefail

PKG="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ACL2_DIR="${ACL2_DIR:-$HOME/acl2}"
JOBS="${JOBS:-2}"
ACL2="$ACL2_DIR/saved_acl2"
CERT_PL="$ACL2_DIR/books/build/cert.pl"
export ACL2_CUSTOMIZATION=NONE    # no personal customization file
export ACL2_BOOK_HASH_ALISTP=NIL  # certificates record checksums of the books, not write dates
start=$SECONDS
ok=""
RUN=""

die() { echo "FAIL: $*" >&2; exit 1; }
cleanup() {
  [ -n "$RUN" ] || return 0
  if [ -n "$ok" ] && [ -z "${KEEP:-}" ]; then rm -rf -- "$RUN"
  else echo "   temporary directory kept: $RUN" >&2; fi
}
trap cleanup EXIT

echo "== 1. scan"
rc=0
hits=$(grep -rniE --include='*.lisp' --include='*.acl2' --include='*.lsp' \
         'skip-proofs|defaxiom|defttag|set-ld-skip-proofsp|:program([^a-z0-9-]|$)|\(program\)|set-guard-checking|defattach' \
         "$PKG/acl2") || rc=$?
case $rc in
  0) echo "$hits" >&2; die "escape hatch in the ACL2 sources" ;;
  1) echo "   no escape hatch in $(find "$PKG/acl2" -name '*.lisp' | wc -l) books" ;;
  *) die "scan failed (grep exit $rc)" ;;
esac
missing=""
while IFS= read -r -d '' f; do
  head -5 "$f" | grep -q 'SPDX-License-Identifier: Apache-2.0' \
    && head -5 "$f" | grep -q 'Copyright (c) 2026 The SIROS Foundation' \
    || missing="$missing ${f#"$PKG"/}"
done < <(find "$PKG" -path "$PKG/.git" -prune -o -type f \( -name '*.lisp' -o -name '*.acl2' -o -name '*.lsp' -o -name '*.sh' \) -print0)
[ -z "$missing" ] || die "missing Apache-2.0 SPDX or copyright header in:$missing"
echo "   every source file has the Apache-2.0 SPDX line and the copyright line"

echo "== 2. ACL2"
[ -x "$ACL2" ] || die "no ACL2 at $ACL2 (set ACL2_DIR)"
[ -f "$CERT_PL" ] || die "no cert.pl at $CERT_PL (the community books belong in \$ACL2_DIR/books)"
vlog=$(echo '(cw "~%ACL2-VERSION: ~s0~%" (f-get-global (quote acl2-version) state)) (good-bye)' \
         | "$ACL2" 2>&1 || true)
version=$(printf '%s\n' "$vlog" | sed -n 's/^ACL2-VERSION: //p' | head -1)
[ "$version" = "ACL2 Version 8.7" ] \
  || die "$ACL2 is \"${version:-not ACL2}\"; this package needs ACL2 Version 8.7"
lisp=$(printf '%s\n' "$vlog" | grep -m1 -oE '^This is [A-Za-z]+ [^ ,]+' || true)
echo "   $ACL2: $version${lisp:+ on ${lisp#This is }}"
if git -C "$ACL2_DIR" rev-parse --is-inside-work-tree >/dev/null 2>&1; then
  commit=$(git -C "$ACL2_DIR" rev-parse HEAD)
  changed=$(git -C "$ACL2_DIR" status --porcelain --untracked-files=no | head -1)
  echo "   community books: git commit $commit${changed:+ (with local changes)}"
else
  echo "   community books: $ACL2_DIR is not a git checkout"
fi

echo "== 3. certification (JOBS=$JOBS)"
RUN=$(mktemp -d -t etsi-annexA-proofs.XXXXXX)
(cd "$PKG" && find acl2 -type f \( -name '*.lisp' -o -name '*.acl2' -o -name '*.lsp' \) -print0 \
   | tar --null -cf - -T -) | (cd "$RUN" && tar -xf -)
[ "$(find "$RUN" -name '*.cert' | wc -l)" -eq 0 ] || die "certificates in the temporary copy"
# Certificates name the books by a project keyword (:doc project-dir-alist).
printf ':ETSI-CD "acl2"\n' > "$RUN/acl2-projects"
export ACL2_PROJECTS="$RUN/acl2-projects"
mapfile -t books < <(cd "$RUN/acl2" && find . -name '*.lisp' | sed 's|^\./||; s|\.lisp$||' | sort)
echo "   ${#books[@]} books copied to $RUN (no certificate)"
log="$RUN/cert.log"
t0=$SECONDS
if ! (cd "$RUN/acl2" && "$CERT_PL" --acl2 "$ACL2" -j "$JOBS" "${books[@]/#/$RUN/acl2/}") \
       > "$log" 2>&1; then
  tail -40 "$log" >&2
  die "certification (log $log)"
fi
missing=0
for b in "${books[@]}"; do
  [ -f "$RUN/acl2/$b.cert" ] || { echo "   not certified: $b" >&2; missing=1; }
done
[ $missing = 0 ] || die "certification (log $log)"
built=$(grep -cF "Built $RUN/" "$log" || true)
other=$(grep -F 'Built ' "$log" | grep -vcF "Built $RUN/" || true)
echo "   ${#books[@]} books certified: $built certificates built in $((SECONDS - t0)) s" \
     "(community books built: $other)"

echo "== 4. one session"
slog="$RUN/session.log"
{ printf '(ld "%s/acl2/package.lsp")\n' "$RUN"
  for b in "${books[@]}"; do printf '(include-book "%s/acl2/%s")\n' "$RUN" "$b"; done
  printf '(cw "~%%ALL-BOOKS-INCLUDED~%%")\n(good-bye)\n'; } | "$ACL2" > "$slog" 2>&1 || true
if grep -qE 'ACL2 Error|Warning \[(Uncertified|Skip-proofs|Defaxioms)\]|TTAG NOTE' "$slog" \
     || ! grep -q '^ALL-BOOKS-INCLUDED' "$slog"; then
  tail -30 "$slog" >&2
  die "the books do not load certified in one session (log $slog)"
fi
echo "   ${#books[@]} books included, certified, in one session"

ok=1
echo "OK: ${#books[@]} books certified from source and loaded in one session ($((SECONDS - start)) s)"
