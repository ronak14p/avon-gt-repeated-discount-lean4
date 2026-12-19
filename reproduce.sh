#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
source env.sh
export TZ=UTC SOURCE_DATE_EPOCH=1797638400
mkdir -p .lake
lake build --offline > .lake/build-receipt.log 2>&1 || { tail -80 .lake/build-receipt.log; exit 1; }
python3 audit.py .lake/build-receipt.log > .lake/audit.txt
cp .lake/audit.txt lean_check.log
head -2 lean_check.log
python3 verify.py > verification.txt
cat verification.txt
tectonic -C -Z deterministic-mode main.tex > .lake/typeset.log 2>&1 || { tail -40 .lake/typeset.log; exit 1; }
if grep -Ei 'warning: main\.tex|overfull|underfull|missing character|undefined references' .lake/typeset.log; then exit 1; fi
pdfinfo main.pdf > .lake/metadata.txt
pdftotext -layout main.pdf .lake/manuscript.txt
grep -E '^Pages: +11$' .lake/metadata.txt
if grep -Ei '/(mnt|home|Users)/|d[0-9]{4}-lane|D-[0-9]{4}|[?][?]' .lake/{metadata,manuscript}.txt; then exit 1; fi
if test -f SHA256SUMS.txt; then sha256sum -c SHA256SUMS.txt; fi
