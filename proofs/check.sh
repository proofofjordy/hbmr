#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p .build/experimental
export LEAN_PATH="$PWD/.build"
lean --version
lean -DwarningAsError=true -o .build/HBMR.olean HBMR.lean
for module in Transcript Equation Allocator Tables Stream Inverse Paths Fields Framing Complete experimental/GridSalt; do
  lean -DwarningAsError=true -o ".build/$module.olean" "$module.lean"
done
lean -DwarningAsError=true test/Check.lean
lean -DwarningAsError=true experimental/Check.lean
lean -DwarningAsError=true --run test/Replay.lean ../test/vectors/kat512_* ../test/vectors/kat1024_*
