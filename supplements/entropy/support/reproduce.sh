#!/bin/sh
# Run from any directory in the source tree or in the standalone archive.
set -eu
here=$(CDPATH='' cd -- "$(dirname "$0")" && pwd)
cd "$here/../lean"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
./run env lean --version
if [ -f "$here/audit.txt" ]; then
    ./run build Amplify Amplify.Universality Amplify.UCSignSyntax Amplify.UTwoValues Amplify.UNamed
else
    ./run build Amplify.Universality Amplify.UTwoValues Amplify.UNamed
fi
out=$(mktemp -d "${TMPDIR:-/tmp}/amplify-check.XXXXXXXX")
trap 'rm -rf "$out"' EXIT HUP INT TERM

audit() {
    auditname=$1
    report=$2
    ./run env lean "$auditname.lean" > "$out/$report" || { cat "$out/$report"; exit 1; }
    python3 "$here/audit.py" "$auditname.lean" "$out/$report"
    if [ -f "$here/$report" ]; then
        diff -u "$here/$report" "$out/$report"
    fi
}
if [ -f "$here/audit.txt" ]; then
    audit Audit audit.txt
    audit ExtensionAudit extension-audit.txt
    audit HorizonAudit horizon-audit.txt
    audit SignAudit sign-axioms.txt
fi
audit LocalAudit lemma2-axioms.txt
audit VectorAudit lemma3-axioms.txt
audit ImageAudit exact-axioms.txt
audit SectionAudit section-axioms.txt
audit RevisionAudit revision-axioms.txt
printf '%s\n' 'All Lean checks passed.'
