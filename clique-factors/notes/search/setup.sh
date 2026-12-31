#!/bin/sh
# Builds the helpers in every version folder. Needs g++, python3 with python-sat and ortools.
# For runs that write and check proofs also set
#   CADICAL    = path of the cadical binary (3.x with --lrat)
#   LRAT_TOOLS = folder that contains drat-trim/lrat-check and cake_lpr/cake_lpr
# Run every script from inside its own version folder: modules with the same name differ between versions.
cd "$(dirname "$0")" || exit 1
for d in v*; do
  [ -f $d/equi.cpp ] && g++ -O2 -shared -fPIC -o $d/equi.so $d/equi.cpp
  [ -f $d/lratchk2.cpp ] && g++ -O2 -o $d/lratchk2 $d/lratchk2.cpp
  [ -f $d/lrattrim.cpp ] && g++ -O2 -o $d/lrattrim $d/lrattrim.cpp
done
echo built
