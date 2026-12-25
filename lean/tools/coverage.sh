#!/bin/bash
# usage: tools/coverage.sh <modules.txt> <replay.log>  -- how many listed modules have an OK line
cd "$(dirname "$0")/.."
grep "^OK" "$2" | cut -d' ' -f2 | sort -u > .cov_done.tmp
echo "listed: $(sort -u "$1" | wc -l), replayed OK: $(sort -u "$1" | comm -12 - .cov_done.tmp | wc -l), FAIL lines: $(grep -c '^FAIL' "$2")"
rm .cov_done.tmp
