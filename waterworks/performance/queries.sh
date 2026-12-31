#!/bin/sh
# Run from the repository root. Save the prior binary cases intact and
# add the density sweep and a release with six earlier discharges.
set -eu
if [ "$#" -ne 1 ] || [ ! -f waterworks/performance/reuse.js ]; then
  echo 'Run sh waterworks/performance/queries.sh NEW_DIRECTORY from the repository root' >&2
  exit 2
fi
out=$1
case "$out" in
  /*) ;;
  *) out=$PWD/$out ;;
esac
revision=$(git rev-parse HEAD)
dirty=$(git status --porcelain -- waterworks site deno.json)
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

(cd waterworks && dune build performance/cube.exe performance/native_fold.exe performance/damping.exe)
bin=waterworks/_build/default/performance
lab=waterworks/performance
buffers=$out/buffers
deno run --cached-only "--allow-write=$buffers" "$lab/fixtures.js" "$buffers"
"$bin/cube.exe" --export "$buffers" > "$out/cube-check.txt"
"$bin/damping.exe" --export "$buffers" > "$out/damping-check.txt"
deno run --cached-only "--allow-read=$buffers" "$lab/damping.js" "$buffers" > "$out/damping-deno.txt"
deno run --cached-only "--allow-write=$buffers" "$lab/placement.js" --export "$buffers"
deno run --cached-only "--allow-write=$buffers" "$lab/reuse.js" --export "$buffers" > "$out/history-check.txt"
(cd "$buffers" && export LC_ALL=C && shasum -a 256 *) > "$out/SHA256SUMS"
"$bin/native_fold.exe" "$buffers" --sweep > "$out/fold-check.txt"

echo 'Timing direct placement in Deno and OCaml'
deno run --cached-only "$lab/placement.js" > "$out/placement.txt"
"$bin/native_fold.exe" "$buffers" --sweep --time > "$out/native.txt"
echo 'Timing repeated outlet queries'
deno run --cached-only "$lab/reuse.js" > "$out/reuse.txt"
echo "Saved checked buffers and timings in $out"
