#!/bin/sh
# Checks the whole development with Lean 4.19.0 (core only, no other library). One to four minutes, depending on load.
# Usage: sh build.sh        (LEAN=/path/to/lean sh build.sh to choose the program)
set -e
cd "$(dirname "$0")"
LEAN=${LEAN:-lean}
mkdir -p build/Moments build/RelRoots
LEAN_PATH="$PWD/build"
export LEAN_PATH
if grep -n -w -E 'sorry|admit|axiom|unsafe|native_decide|implemented_by' Moments/*.lean RelRoots/*.lean; then
  echo "forbidden word found"; exit 1
fi
for m in Ring Powers Field Order Rationals Sequences Reals; do
  echo "$m"
  "$LEAN" -j1 -o "build/RelRoots/$m.olean" "RelRoots/$m.lean"
done
for m in Sums Defs Mirror Identity Full Interleave Alphabet Examples Square Pivot Measure \
    Counting Bridge Assign Bounds Combine Reduce Asymp Cyclic Poly Factor Count \
    Theorem1 Family AlphabetProb Explicit Checks RealMass RealBinary RealAlphabet Main; do
  echo "$m"
  "$LEAN" -j1 -o "build/Moments/$m.olean" "Moments/$m.lean"
done
echo "all files checked"
