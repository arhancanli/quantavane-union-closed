#!/bin/zsh
# D2 step 28: FOREGROUND driver. Builds, in the order of BUILD_ORDER.txt, the next COUNT files that have no .olean yet
# (one at a time via build_v2.zsh / lean_slot), and stops at the first rc != 0. Usage: zsh next_parts.zsh COUNT  (6 ~ 7 min)
V=/Users/arhancanli/quantavane-hq/research/tier2/union-closed/r16/lean/enc/n8d_v2; c=0
for f in $(cat $V/BUILD_ORDER.txt); do
  [ -f $V/$f.olean ] && continue
  [ $c -ge ${1:-6} ] && break
  out=$(zsh $V/build_v2.zsh $f); echo "$out" | cut -c1-200; c=$((c+1))
  echo "$out" | grep -q ' rc=0 ' || { echo "STOP first failure $f"; break; }
done
echo "remaining=$(for f in $(cat $V/BUILD_ORDER.txt); do [ -f $V/$f.olean ] || echo $f; done | wc -l | tr -d ' ')"
