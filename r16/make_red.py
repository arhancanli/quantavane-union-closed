# Round 16: build the red-control inputs from a certificate file (each must make BOTH checkers FAIL).
#   red_y0      the hardest certificate first, with y0 lowered by 1e-4 (Phi becomes negative near the touching point x ~ 0.65)
#   red_swap    the hardest box's 8 branches carry the multipliers of a neighbouring box (same t-range, next s-box)
#   red_nobox   all 8 branches of one box removed (coverage (a) fails)
#   red_nobranch one branch of one box removed ((b) fails)
#   params_red_Psi  Psi lowered to 3/200 = 0.0150 (below the float per-law sup 0.015325 at these parameters); same certificates
#   params_red_eps  eps raised to 19/50000 = 3.8e-4 (N5 fails)
# Usage: make_red.py params.json certs.json outdir
import sys, json, copy
from fractions import Fraction as Fr
P = json.load(open(sys.argv[1])); C = json.load(open(sys.argv[2])); out = sys.argv[3]
certs = C['certs']
k = max(range(len(certs)), key=lambda i: certs[i]['float_bound'])
def dump(name, cs):
    json.dump(dict(params=C['params'], certs=cs), open(f"{out}/{name}.json", 'w'))
c0 = copy.deepcopy(certs[k]); c0['y'][0] = str(Fr(c0['y'][0]) - Fr(1, 10000))
dump('red_y0', [c0] + [c for i, c in enumerate(certs) if i != k])
bx = certs[k]['box']; dump('red_nobox', [c for c in certs if c['box'] != bx])
dump('red_nobranch', [c for i, c in enumerate(certs) if i != k])
# swap: find the box sharing the t-range and touching the hardest box in s; give the hardest box's branches its multipliers (listed first)
hb = certs[k]['box']
# (22 Nov 05:0x: if no box has the same t-range and touches in s, as for the e365 certificates, whose hardest box lies on the edge
#  s = m - eps, take the box that touches it in s with an overlapping t-range, else one that touches it in t with the same s-range;
#  the first rule, used for the e360 certificates, is unchanged)
_touch_s = lambda b: b[0] == hb[1] or b[1] == hb[0]
_tov = lambda b: Fr(b[2]) < Fr(hb[3]) and Fr(b[3]) > Fr(hb[2])
nb = next((c['box'] for c in certs if c['box'] != hb and c['box'][2] == hb[2] and c['box'][3] == hb[3] and _touch_s(c['box'])), None)
if nb is None: nb = next((c['box'] for c in certs if c['box'] != hb and _touch_s(c['box']) and _tov(c['box'])), None)
if nb is None: nb = next(c['box'] for c in certs if c['box'] != hb and c['box'][0] == hb[0] and c['box'][1] == hb[1] and (c['box'][2] == hb[3] or c['box'][3] == hb[2]))
print("swap neighbour box", nb)
ymap = {(c['sig'], c['beta'], c['dlt']): c['y'] for c in certs if c['box'] == nb}
sw = [dict(c, y=ymap[(c['sig'], c['beta'], c['dlt'])]) for c in certs if c['box'] == hb]
dump('red_swap', sw + [c for c in certs if c['box'] != hb])
P1 = dict(P); P1['Psi'] = '3/200'; json.dump(P1, open(f"{out}/params_red_Psi.json", 'w'))
P2 = dict(P); P2['eps'] = '19/50000'; json.dump(P2, open(f"{out}/params_red_eps.json", 'w'))
# for the Psi control, put the hardest certificate first so the FAIL comes early
dump('certs_hardfirst', [certs[k]] + [c for i, c in enumerate(certs) if i != k])
print("hardest certificate index", k, certs[k]['box'], certs[k]['sig'], certs[k]['beta'], certs[k]['dlt'], certs[k]['float_bound'])
