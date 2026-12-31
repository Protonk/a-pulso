#!/bin/sh
# Run from the repository root. Keep inputs and returned fields beside
# the timings so a second backend can consume exactly the same bytes.
set -eu
if [ "$#" -ne 1 ] || [ ! -f waterworks/performance/time.js ]; then
  echo 'Run sh waterworks/performance/record.sh NEW_DIRECTORY from the repository root' >&2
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

(
  cd waterworks
  dune build performance/cube.exe performance/native_fold.exe
)
bin=waterworks/_build/default/performance
deno run --cached-only "--allow-write=$out/buffers" waterworks/performance/fixtures.js "$out/buffers"
"$bin/cube.exe" --export "$out/buffers" > "$out/cube-check.txt"
"$bin/native_fold.exe" "$out/buffers" > "$out/fold-check.txt"
deno run --cached-only waterworks/performance/path.js > "$out/path.txt"
deno run --cached-only waterworks/performance/time.js > "$out/deno.txt"
"$bin/native_fold.exe" "$out/buffers" --time > "$out/native-fold.txt"
"$bin/cube.exe" --time > "$out/cube.txt"
echo "Saved checked buffers and CPU measurements in $out"
