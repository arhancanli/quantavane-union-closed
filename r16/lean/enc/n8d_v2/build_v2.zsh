#!/bin/zsh
# D2 step 28: foreground build of ONE n8d_v2 file through lean_slot (small FIFO), alarm 460 s (< 8 min). Usage: build_v2.zsh NAME
# Writes NAME.olean next to NAME.lean in n8d_v2 only; n8d_v2 comes first on LEAN_PATH so the combiner UCBoxN8d_e369_cK found
# here shadows nothing on disk (box/ holds no UCBoxN8d_e369_cK.olean). Log: n8d_v2/build_v2.log (START/RESULT lines).
V=/Users/arhancanli/quantavane-hq/research/tier2/union-closed/r16/lean/enc/n8d_v2; BOX=$V/../../box; LOG=$V/build_v2.log; f=$1
LEANB=/Users/arhancanli/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean
LP=$(tr ':' '\n' < /Users/arhancanli/quantavane-hq/research/tier1/ramsey-below3/twobook/logs/r1574/lp.txt | grep -v 'ramsey-below3' | paste -sd: -)
O="-o $V/$f.olean"; case $f in *_red) O="";; esac
t0=$(date +%s); echo "$(date '+%F %T') START $f load=$(sysctl -n vm.loadavg | awk '{print $2}')" >> $LOG
QV_LEAN_SMALL=1 ~/quantavane-hq/scripts/lean_slot.sh /usr/bin/time -l env LEAN_PATH=$LP:$V:$BOX perl -e "alarm 460; exec @ARGV" $LEANB ${=O} $V/$f.lean > $V/$f.out 2>&1 < /dev/null
rc=$?
echo "$(date '+%F %T') RESULT $f rc=$rc secs=$(( $(date +%s)-t0 )) maxrss=$(grep 'maximum resident' $V/$f.out | awk '{print $1}') errors=$(grep -c ': error' $V/$f.out) stdaxioms=$(grep -c 'propext' $V/$f.out) sorry=$(grep -c sorryAx $V/$f.out) native=$(grep -c 'ofReduceBool' $V/$f.out) firsterr=$(grep -m1 ': error' $V/$f.out | cut -c1-160)" >> $LOG
tail -1 $LOG
