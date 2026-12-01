#!/bin/sh
# Builds without CMake. usage: tools/build.sh OUTDIR [main source] [extra compiler flags...]
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
out=$1; main=${2:-$root/src/cli/main.cpp}
[ $# -ge 2 ] && shift 2 || shift 1
mkdir -p "$out"
for f in $(find "$root/src" -name '*.cpp' ! -name main.cpp) "$main"; do
  o="$out/$(basename "$f" .cpp).o"
  [ "$o" -nt "$f" ] || ${CXX:-c++} -std=c++20 -O2 -ffp-contract=off -Wall -Wextra -Wpedantic -Wshadow -I"$root/src" "$@" -c "$f" -o "$o"
done
name=$(basename "$main" .cpp); [ "$name" = main ] && name=abacist
[ "$(uname)" = Darwin ] && LDFLAGS="${LDFLAGS:-} -Wl,-adhoc_codesign"
objs=""; for f in $(find "$root/src" -name '*.cpp' ! -name main.cpp) "$main"; do objs="$objs $out/$(basename "$f" .cpp).o"; done
${CXX:-c++} $objs ${LDFLAGS:-} -pthread -o "$out/$name"
