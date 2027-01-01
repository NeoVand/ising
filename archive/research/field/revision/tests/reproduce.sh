#!/bin/sh
# Regenerate both the integer test and the two floating checks.
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d ./build.XXXXXX)
cleanup() {
    for file in integer traces probe5 exact approx integer.csv traces.csv probe5.csv; do
        if [ -f "$build/$file" ]; then unlink "$build/$file"; fi
    done
    rmdir "$build"
}
trap cleanup EXIT
compiler=${CXX:-c++}
threads=${THREADS:-3}
for source in integer traces probe5; do
    "$compiler" -std=c++17 -O3 -ffp-contract=off -pthread -Wall -Wextra \
        "$source.cpp" -o "$build/$source"
done
python3 -B integerWeights.py > "$build/exact"
python3 -B weights.py > "$build/approx"
"$build/integer" "$threads" < "$build/exact" > "$build/integer.csv"
"$build/traces" "$threads" < "$build/approx" > "$build/traces.csv"
"$build/probe5" "$threads" > "$build/probe5.csv"
cp "$build/"*.csv .
python3 -B tests.py
python3 -B counts.py
