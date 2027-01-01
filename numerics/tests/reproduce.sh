#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -f "$build/integer" "$build/trace.csv" "$build/weights"; rmdir "$build"' EXIT
"${CXX:-c++}" -std=c++17 -O3 -pthread -Wall -Wextra integer.cpp -o "$build/integer"
python3 -B integerWeights.py > "$build/weights"
"$build/integer" "${THREADS:-3}" < "$build/weights" > "$build/trace.csv"
cmp "$build/trace.csv" integer.csv
python3 -B counts.py
