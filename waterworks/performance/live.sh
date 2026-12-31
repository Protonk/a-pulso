#!/bin/sh
# Run from the repository root. Verify both clocks in lockstep before
# timing either one. The timed processes have no shadow or replay.
set -eu
if [ "$#" -lt 1 ] || [ "$#" -gt 2 ] || [ ! -f waterworks/contest.ml ]; then
  echo 'Run sh waterworks/performance/live.sh NEW_DIRECTORY [480|960] from the repository root' >&2
  exit 2
fi
out=$1
case ${2-both} in
  both) clocks='4 8' ;;
  480) clocks=4 ;;
  960) clocks=8 ;;
  *) echo 'Choose 480 or 960 Hz' >&2; exit 2 ;;
esac
revision=$(git rev-parse HEAD)
dirty=$(git status --porcelain -- site ':(glob)waterworks/*' \
  waterworks/performance/damping.ml waterworks/performance/dune waterworks/performance/live.sh)
mkdir "$out"
{
  echo "revision $revision"
  if [ -n "$dirty" ]; then
    echo 'local changes in benchmark inputs'
  fi
  date -u '+%Y-%m-%dT%H:%M:%SZ'
  uname -sm
  deno --version
  echo "OCaml $(ocamlopt -version)"
  echo "Dune $(dune --version)"
} > "$out/environment.txt"

(cd waterworks && dune build contest.exe performance/damping.exe)
bin=waterworks/_build/default
for n in $clocks; do
  echo "Checking $((120*n)) Hz"
  "$bin/contest.exe" --layers 8 --near-dose --subdivisions "$n" --check-paired \
    > "$out/check-$((120*n)).txt"
done
"$bin/performance/damping.exe" > "$out/columns.txt"
for n in $clocks; do
  hz=$((120*n))
  echo "Timing $hz Hz"
  log=$out/time-$hz.txt
  for mode in separate paired paired separate; do
    set -- --layers 8 --near-dose --subdivisions "$n" --profile
    if [ "$mode" = paired ]; then
      set -- "$@" --paired
    fi
    echo "$mode" >> "$log"
    /usr/bin/time -p "$bin/contest.exe" "$@" > "$out/latest.txt" 2>> "$log"
    if [ ! -f "$out/result-$hz.txt" ]; then
      cp "$out/latest.txt" "$out/result-$hz.txt"
    fi
    cmp "$out/latest.txt" "$out/result-$hz.txt"
  done
done
echo "Saved live checks and timings in $out"
