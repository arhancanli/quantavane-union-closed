#!/bin/sh
# One command:
#   sh check.sh          standard check of the current value c_UC >= c* + 9/25000 (round 16, about 2 hours on one core):
#                        Program A and Program B, written separately, on every finite inequality it uses (N5, N8, N2, N4) for
#                        r16/params_r16_e360.json and r16/cert_r16_e360.json; the round-16 red controls in both programs;
#                        then Proposition P, the translate computations (small groups) and the Lemma F checks
#   sh check.sh r16e365  the same with c_UC >= c* + 73/200000 = c* + 3.65e-4 (r16/params_r16_e365.json, r16/cert_r16_e365.json, 684 boxes, 5,472 certificates)
#   sh check.sh r16e369  the same with c_UC >= c* + 369/1000000 (r16/params_r16_e369.json, r16/cert_r16_e369.json); scalar layer also in Lean (r16/lean)
#   sh check.sh r16e368  the same with c_UC >= c* + 46/125000 (r16/params_r16_e368.json, r16/cert_r16_e368.json); scalar layer also in Lean (r16/lean)
#   sh check.sh r15      the previous value c* + 3.0e-4 (round 15) instead of round 16: Program A on N1-N7 (about 1.5-2 hours),
#                        Program B on N5, N1, N2, N6, N7, the red control for N5; then the same last three steps
#   sh check.sh r15full  as r15, plus Program B on N4 and N3 (about 16-18 hours; N3 has 226 million boxes)
# Needs one Python with python-flint (0.9.0 used here) and mpmath (1.3.0 used here): set PYTHON=/path/to/python.
# The certified inputs (I1)-(I9) and Boppana's inequality (I6) have their own programs and logs (see README.md).
set -eu
cd "$(dirname "$0")"
MODE=${1:-standard}
PY=${PYTHON:-python3}
fail() { echo "CHECK FAILED: $*"; exit 1; }
"$PY" -c 'import flint, mpmath' 2>/dev/null || fail "PYTHON needs python-flint and mpmath (pip install python-flint==0.9.0 mpmath)"
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT

[ "$MODE" = full ] && MODE=r15full   # the name used before 22 Nov 2026
case "$MODE" in standard|r16e365|r16e368|r16e369|r15|r15full) ;; *) fail "unknown mode $MODE (use: standard, r16e365, r16e368, r16e369, r15, r15full)";; esac
if [ "$MODE" = standard ] || [ "$MODE" = r16e365 ] || [ "$MODE" = r16e368 ] || [ "$MODE" = r16e369 ]; then
TAG=e360; [ "$MODE" = r16e365 ] && TAG=e365; [ "$MODE" = r16e368 ] && TAG=e368; [ "$MODE" = r16e369 ] && TAG=e369
echo "1. Program A (python-flint, Arb balls), round 16: r16/params_r16_$TAG.json, r16/cert_r16_$TAG.json: N5 N8 N2 N4"
"$PY" -I r16/certA_r16.py r16/params_r16_$TAG.json r16/cert_r16_$TAG.json N5 N8 N2 N4 | tee "$T/A.txt" | grep -E "^N[0-9]:"
for g in N5 N8 N2 N4; do grep -q "^$g: PASS" "$T/A.txt" || fail "Program A, $g"; done

echo "2. Program B (binary64 outward intervals + mpmath.iv), written separately: N5 N8 N2 N4"
"$PY" -I r16/certB_r16.py r16/params_r16_$TAG.json r16/cert_r16_$TAG.json N5 N8 N2 N4 | tee "$T/B.txt" | grep -E "^N[0-9]:"
for g in N5 N8 N2 N4; do grep -q "^$g: PASS" "$T/B.txt" || fail "Program B, $g"; done

echo "3. Red controls (each must be refused by both programs): y0 lowered, box swap, box removed, branch removed, Psi = 3/200"
echo "   (with the point control at the binding two-atom law), eps = 19/50000"
sh r16/run_red_r16.sh "$PY" params_r16_$TAG.json cert_r16_$TAG.json || fail "a round-16 red control was not refused"
else
echo "1. Program A (python-flint, Arb balls), parameters r13/params_r15_e300.json (eps = 3/10000): N5 N1 N2 N6 N7 N4 N3"
"$PY" -I r13/certA_v2.py r13/params_r15_e300.json N5 N1 N2 N6 N7 N4 N3 | tee "$T/A.txt" | grep -E "^N[0-9]:"
for g in N5 N1 N2 N6 N7 N4 N3; do grep -q "^$g: PASS" "$T/A.txt" || fail "Program A, $g"; done

echo "2. Program B (binary64 outward intervals + mpmath.iv), written separately"
if [ "$MODE" = r15full ]; then GB="N5 N1 N2 N6 N7 N4 N3"; else GB="N5 N1 N2 N6 N7"; fi
"$PY" -I r13/certB_v2.py r13/params_r15_e300.json $GB | tee "$T/B.txt" | grep -E "^N[0-9]:"
for g in $GB; do grep -q "^$g: PASS" "$T/B.txt" || fail "Program B, $g"; done

echo "3. Red control: eps = 61/200000 (3.05e-4) must fail N5 in both programs"
"$PY" -I r13/certA_v2.py r13/red300_eps305.json N5 | grep -q "^N5: FAIL" || fail "Program A accepted eps = 3.05e-4"
"$PY" -I r13/certB_v2.py r13/red300_eps305.json N5 | grep -q "^N5: FAIL" || fail "Program B accepted eps = 3.05e-4"
echo "   refused by both"
fi

echo "4. Proposition P (barrier): PASS at eps = 1205/10^6, FAIL just below eps_P (12044/10^7), in both programs"
"$PY" -I barrier/d2_certP_A.py 1205 1000000 | grep -q "RESULT: PASS" || fail "Proposition P, program A"
"$PY" -I barrier/d2_certP_B.py 1205 1000000 | grep -q "RESULT: PASS" || fail "Proposition P, program B"
"$PY" -I barrier/d2_certP_A.py 12044 10000000 | grep -q "RESULT: FAIL" || fail "Proposition P red control, program A"
"$PY" -I barrier/d2_certP_B.py 12044 10000000 | grep -q "RESULT: FAIL" || fail "Proposition P red control, program B"
"$PY" -I barrier/referee/p_barrier.py > "$T/P.txt" 2>&1 || fail "Proposition P, referee program"
grep -q "eps in \[1205e-6, m-1/2\]): PASS" "$T/P.txt" || fail "Proposition P, referee range check"
echo "   ok"

echo "5. Translates: exhaustive check of the reciprocity and of Frankl's condition in Z6, S3, D4, Q8, D5"
"$PY" -I translates/referee/groups_check.py small > "$T/G.txt"
[ "$(grep -c 'step failures: 0 \[\]' "$T/G.txt")" = 5 ] || fail "translate step failures"
[ "$(grep -c 'Frankl failures: 0' "$T/G.txt")" = 5 ] || fail "translate Frankl failures"
echo "   ok"
echo "6. Lemma F: identity and inequality on random union-closed families (check B, exact rationals + mpmath), red controls"
"$PY" -I lemma_f/lemma_f_check_b.py | grep -q "RESULT: PASS" || fail "Lemma F, check B"
"$PY" -I lemma_f/lemma_f_check_b.py --red | grep -q "RESULT: FAIL" || fail "Lemma F red control 1 did not fail"
"$PY" -I lemma_f/lemma_f_check_b.py --red2 | grep -q "RESULT: FAIL" || fail "Lemma F red control 2 did not fail"
if "$PY" -I -c 'import numpy' 2>/dev/null; then
  "$PY" -I -W ignore lemma_f/lemma_f_check_a.py 1 1500 > "$T/LF.txt"
  grep -q "Lemma F violations 0; two-sided version violations 0" "$T/LF.txt" || fail "Lemma F, check A"
  grep -Eq 'log\|F\| - sum U\) - sum E d\| = [0-9.]+e-(1[2-9]|[2-9][0-9]);' "$T/LF.txt" || fail "Lemma F, check A identity residual"
  echo "   ok (checks A and B)"
else
  echo "   ok (check B; check A skipped: numpy not installed)"
fi
if [ "$MODE" = standard ]; then V="c_UC >= c* + 9/25000 = 0.38324525996679779..."; elif [ "$MODE" = r16e368 ]; then V="c_UC >= c* + 46/125000 = 0.38325325996679779..."; elif [ "$MODE" = r16e369 ]; then V="c_UC >= c* + 369/1000000 = 0.38325425996679779..."; elif [ "$MODE" = r16e365 ]; then V="c_UC >= c* + 73/200000 = 0.38325025996679779..."; else V="c_UC >= c* + 3/10000 = 0.38318525996679779..."; fi
echo "ALL CHECKS PASSED ($MODE): $V; Proposition P; translate computations; Lemma F."
