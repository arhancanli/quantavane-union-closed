#!/bin/sh
# Round 16 red controls: each control must make BOTH programs FAIL (and the point control must be POSITIVE in both).
# Usage: sh run_red_r16.sh PYTHON params.json certs.json
# Builds the red inputs with make_red.py in a temporary directory, runs Program A (certA_r16.py) and Program B (certB_r16.py) on
# each, and prints one line per control and program. Exit status 0 only if every control is refused by both programs.
set -u
cd "$(dirname "$0")"
PY=$1; P=$2; C=$3
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
"$PY" -I make_red.py "$P" "$C" "$T" || { echo "make_red.py failed"; exit 1; }
bad=0
run() {  # run PROG LABEL PARAMS CERTS GROUP
  out=$("$PY" -I cert$1_r16.py "$3" "$4" "$5" 2>&1 | grep -E "^$5: (PASS|FAIL)" | head -1)
  case "$out" in
    "$5: FAIL"*) echo "  $2, Program $1: refused ($(echo "$out" | cut -c1-150))" ;;
    *) echo "  $2, Program $1: NOT REFUSED ($out)"; bad=1 ;;
  esac
}
for prog in A B; do
  run $prog "y0 of the hardest certificate lowered by 1e-4" "$P" "$T/red_y0.json" N8
  run $prog "hardest box given a neighbouring box's multipliers" "$P" "$T/red_swap.json" N8
  run $prog "one box removed (coverage)" "$P" "$T/red_nobox.json" N8
  run $prog "one branch removed" "$P" "$T/red_nobranch.json" N8
  run $prog "Psi = 3/200 (below the per-law sup)" "$T/params_red_Psi.json" "$T/certs_hardfirst.json" N8
  run $prog "eps = 19/50000 (N5)" "$T/params_red_eps.json" "$C" N5
done
for prog in A B; do
  out=$("$PY" -I redpoint_r16.py $prog "$T/params_red_Psi.json" 2>&1 | tail -1)
  echo "  point control at mu* with Psi = 3/200, Program $prog: $(echo "$out" | cut -c1-170)"
  echo "$out" | grep -q "POSITIVE" || bad=1
done
if [ $bad = 0 ]; then echo "RED CONTROLS: every control refused by both programs"; else echo "RED CONTROLS: SOME CONTROL WAS NOT REFUSED"; fi
exit $bad
