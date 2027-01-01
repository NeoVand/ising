#!/bin/zsh
# fresh parameter points, none used to tune the method (earlier rounds used K=0.221654626 in 3D). usage: run_fresh.sh BIN OUT small|big
P=("0.15 0.4" "0.18 0.3" "0.26 0.5" "0.30 0.4" "0.26 0.3")
if [[ $3 == small ]]; then S=("3 3" "4 3" "4 4" "5 3" "5 4" "6 3"); else S=("5 5"); P=("0.15 0.4" "0.18 0.3" "0.26 0.3"); fi
for p in $P; do for s in $S; do echo "## K h = $p section $s"; $1 ${=p} ${=s} ${4:-8} ${5:-2}; done; done > $2
