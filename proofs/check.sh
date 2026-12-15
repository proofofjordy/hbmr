#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p .build
export LEAN_PATH="$PWD/.build"
lean --version
lean -DwarningAsError=true -o .build/HBMR.olean HBMR.lean
lean -DwarningAsError=true test/Check.lean
lean -DwarningAsError=true --run test/Replay.lean ../test/vectors/kat512_* ../test/vectors/kat1024_*
