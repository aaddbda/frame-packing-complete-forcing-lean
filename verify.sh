#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
case "${1:---check}" in
 --quick|--check|--paper) mode=${1:---check} ;;
 *) echo "usage: bash verify.sh [--quick|--check|--paper]" >&2; exit 2 ;;
esac
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
echo "Checking archive hashes"
sha256sum -c --quiet SHA256SUMS.txt
python3 -B src/report.py --check
python3 -B src/families.py --check
python3 -B src/geometry.py
bash src/lean.sh "$tmp/lean"
cmp logs/axioms.txt "$tmp/lean/axioms.txt"
if [[ "$mode" != --quick ]]; then
  gcc -O3 src/plantri/plantri.c -o "$tmp/plantri"
  for i in {6..18}; do "$tmp/plantri" -ba "$i"; done > "$tmp/tri" 2> "$tmp/generator.log"
  cmp results/triangulations.txt "$tmp/tri"
  g++ -O3 -std=c++17 -Wall src/census.cpp -o "$tmp/census"
  echo "Recomputing the C++ census and running the independent Python checker"
  "$tmp/census" "$tmp/extrema" < "$tmp/tri" > "$tmp/census.csv" &
  pid=$!
  python3 -B src/independent.py --check
  python3 -B src/extrema.py --check
  wait "$pid"
  cmp results/census.csv "$tmp/census.csv"
  cmp results/extrema.csv "$tmp/extrema"
fi
if [[ "$mode" == --paper ]]; then
  (cd paper && tectonic -C --reruns 2 --keep-logs -o "$tmp" frames.tex)
  if grep -iE 'Overfull|Underfull|Warning:|undefined|Missing character:' "$tmp/frames.log"; then exit 1; fi
  pdftotext -layout paper/frames.pdf "$tmp/frozen.txt"
  pdftotext -layout "$tmp/frames.pdf" "$tmp/new.txt"
  cmp "$tmp/frozen.txt" "$tmp/new.txt"
fi
sha256sum -c --quiet SHA256SUMS.txt
echo "PASS $mode (hashes unchanged)"
