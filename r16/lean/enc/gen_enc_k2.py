# D2 step 20 (12 Dec 2026): enclosure layer E4b, copy of gen_enc_k.py with exp. K2P, K2M (the two box-layer constants that
# need exp: b0 = exp(beta log a0)) as reflective
# expressions E in the root r; checked in Lean by one kernel decide each (UCEncEval.chk) on X = [RL2, RH2] (UCEncR).
# Program 1: an exact Fraction replica of UCEncEval.E.enc (same rounding, same log reduction) predicts the Lean result.
# Program 2: python-flint arb (400 bits) evaluates the same formulas on the ball [RL2, RH2]; both must sit inside Program A's
# enclosures [KxL, KxH] (read from ../box/UCBoxCore_e369.lean). Writes UCEncK.lean and UCEncK_red.lean (K1 lower := K1H: must FAIL).
import os, re, math
from fractions import Fraction as Fr
from flint import arb, ctx
D = os.path.dirname(os.path.abspath(__file__)); ctx.prec = 400
P, N = 224, 216
src = open(os.path.join(D, 'UCEncR.lean')).read()
def qdef(name, text):
    m = re.search(r'def %s : ℚ := \((-?\d+) / (\d+) : ℚ\)' % name, text); return Fr(int(m.group(1)), int(m.group(2)))
RL2, RH2, L2L, L2H = (qdef(k, src) for k in ('RL2', 'RH2', 'L2L', 'L2H'))
core = open(os.path.join(D, '..', 'box', 'UCBoxCore_e369.lean')).read()
K = {}
for k in ('K2PL', 'K2PH', 'K2ML', 'K2MH'):
    m = re.search(r'def %s : Rat := q \(?(-?\d+)\)? (\d+)' % k, core); K[k] = Fr(int(m.group(1)), int(m.group(2)))
class X:
    def __init__(s, *t): s.t = t
    def __add__(s, o): return X('add', s, cv(o))
    def __radd__(s, o): return X('add', cv(o), s)
    def __sub__(s, o): return X('sub', s, cv(o))
    def __rsub__(s, o): return X('sub', cv(o), s)
    def __mul__(s, o): return X('mul', s, cv(o))
    def __rmul__(s, o): return X('mul', cv(o), s)
    def __truediv__(s, o): return X('div', s, cv(o))
    def __rtruediv__(s, o): return X('div', cv(o), s)
def cv(o): return o if isinstance(o, X) else X('c', Fr(o))
def log(a): return X('log', a)
def exp(a): return X('exp', a)
v = X('v')
# formulas (certA_r16.py lines 57-61, gen_lean_box.py line 43-44): natural log, L = log 2, C_cov = 13/25
L = log(cv(2)); m = Fr(1, 2) + (1 - v) * log(1 + v) / (2 * L); q = 2 * m - 1; qL = q * L
hr = (0 - v * log(v)) - (1 - v) * log(1 - v); p = log((1 - v) / v)
gam = hr / v; alpha = 1 - gam / p; t0 = v - m; Dd = (0 - hr) / (p * alpha) - t0; Cc = Fr(13, 25)
hr2 = (0 - (v * v) * log(v * v)) - (1 - v * v) * log(1 - v * v)
astar = m * hr2 / (v * hr); a_s = m / v; cc = v - hr / p; d0 = 2 * m - astar + 2 * qL * a_s / (p * cc)
kap = Fr(39, 100); a0 = Fr(9, 50); MU = Fr(14, 5); TH = Fr(23)   # params_r16_e369.json: a0 = 9/50, mu = 14/5, theta = 23
beta = 1 - Dd / kap; b0 = exp(beta * log(cv(a0)))
W = (kap - Dd) / (1 - b0); eta = (kap - Dd) / Dd * (b0 - a0) / (1 - b0); A0 = W / 2
Bp = eta * (t0 + Dd) + W * (a0 - Fr(1, 2)) - MU * d0
EX = dict(K2P=(0 - (A0 + Bp)) - MU * (astar + d0) - 2 * TH * m, K2M=(A0 - Bp) - MU * (astar + d0) - 2 * TH * m)
# ---- program 1: replica of E.enc ----
def rdn(x): return Fr(math.floor(x * 2 ** P), 2 ** P)
def rup(x): return Fr(math.ceil(x * 2 ** P), 2 ** P)
def S(u, n):
    s = Fr(0); pw = Fr(1)
    for i in range(n): pw *= u; s += pw / (i + 1)
    return s
def lo1(u, n): return -S(u, n) - u ** (n + 1) / (1 - u)
def hi1(u, n): return -S(u, n) + u ** (n + 1) / (1 - u)
def kdn(f, y): return (kdn(f - 1, y * 2) + 1 if y * 2 <= 1 else 0) if f > 0 else 0
def kup(f, y): return (kup(f - 1, y / 2) + 1 if 1 < y else 0) if f > 0 else 0
cache = {}
def logPt(x):
    if x in cache: return cache[x]
    if x <= 1:
        k = kdn(200, x); u = 1 - x * 2 ** k
        assert 0 < x and 0 <= u < 1; r = (lo1(u, N) - k * L2H, hi1(u, N) - k * L2L)
    else:
        k = kup(200, x); u = 1 - x / Fr(2) ** k
        assert 0 <= u < 1; r = (lo1(u, N) + k * L2L, hi1(u, N) + k * L2H)
    cache[x] = r; return r
def T(y, n):
    s = Fr(0)
    for k in range(n): s += y ** k / math.factorial(k)
    return s
def kex(f, y): return (kex(f - 1, y / 2) + 1 if Fr(1, 2) < abs(y) else 0) if f > 0 else 0
def expPt(x):
    k = kex(64, x); y = x / Fr(2) ** k; n = 60; assert abs(y) <= 1
    err = abs(y) ** n * (Fr(n + 1) / (math.factorial(n) * n)); I = (T(y, n) - err, T(y, n) + err)
    for _ in range(k):
        assert I[0] >= 0; I = (rdn(I[0] * I[0]), rup(I[1] * I[1]))
    return I
def enc(e, Xr):
    t = e.t
    if t[0] == 'exp':
        a = enc(t[1], Xr); return (expPt(a[0])[0], expPt(a[1])[1])
    if t[0] == 'c': return (rdn(t[1]), rup(t[1]))
    if t[0] == 'v': return Xr
    if t[0] == 'log':
        a = enc(t[1], Xr); return (rdn(logPt(a[0])[0]), rup(logPt(a[1])[1]))
    a, b = enc(t[1], Xr), enc(t[2], Xr)
    if t[0] == 'add': return (rdn(a[0] + b[0]), rup(a[1] + b[1]))
    if t[0] == 'sub': return (rdn(a[0] - b[1]), rup(a[1] - b[0]))
    if t[0] == 'div':
        assert b[0] > 0 or b[1] < 0; b = (rdn(1 / b[1]), rup(1 / b[0]))
    pr = [a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]]; return (rdn(min(pr)), rup(max(pr)))
# ---- program 2: flint ----
def ev(e, r):
    t = e.t
    if t[0] == 'c': return arb(t[1].numerator) / t[1].denominator
    if t[0] == 'v': return r
    if t[0] == 'log': return ev(t[1], r).log()
    if t[0] == 'exp': return ev(t[1], r).exp()
    a, b = ev(t[1], r), ev(t[2], r)
    return {'add': a + b, 'sub': a - b, 'mul': a * b, 'div': a / b}[t[0]]
rb = (arb(RL2.numerator) / RL2.denominator).union(arb(RH2.numerator) / RH2.denominator)
def A(f): return arb(f.numerator) / f.denominator
out = {}
for k, e in EX.items():
    lo, hi = enc(e, (RL2, RH2)); fb = ev(e, rb)
    ok1 = K[k + 'L'] <= lo and hi <= K[k + 'H']; ok2 = A(K[k + 'L']) < fb.lower() and fb.upper() < A(K[k + 'H'])
    ok3 = A(lo) <= fb.upper() and fb.lower() <= A(hi)   # both enclose the true value: they must overlap
    out[k] = (lo, hi); print(k, "lean-replica width %.2e" % float(hi - lo), "margin to A %.2e" % float(min(lo - K[k + 'L'], K[k + 'H'] - hi)), ok1, ok2, ok3)
    assert ok1 and ok2 and ok3, k
names = {}
def lean(e):
    t = e.t
    if id(e) in names: return names[id(e)]
    if t[0] == 'c': return f"(E.c ({t[1].numerator} / {t[1].denominator} : ℚ))"
    if t[0] == 'v': return "E.v"
    if t[0] == 'log': return f"(E.log {lean(t[1])})"
    if t[0] == 'exp': return f"(E.exp {lean(t[1])})"
    return f"(E.{t[0]} {lean(t[1])} {lean(t[2])})"
defs = []
for nm, e in (('eL2', L), ('eM', m), ('eQL', qL), ('eHr', hr), ('eP', p), ('eAlpha', alpha), ('eD', Dd), ('eAstar', astar), ('eD0', d0), ('eB0', b0), ('eW', W), ('eEta', eta), ('eBp', Bp)):
    defs.append(f"def {nm}' : E := {lean(e)}"); names[id(e)] = nm + "'"
for k, e in EX.items(): defs.append(f"def e{k}' : E := {lean(e)}")
Kd = "\n".join(f"def {k} : ℚ := ({x.numerator} / {x.denominator} : ℚ)" for k, x in K.items())
def body(red):
    chks = "\n".join(f"theorem {k}_chk : chk {P} {N} XR e{k}' {k}L {k}H = true := by decide +kernel" for k in EX)
    rd = f"\ntheorem K2P_RED : chk {P} {N} XR eK2P' K2PH K2PH = true := by decide +kernel\n" if red else ""
    return f'''import UCEncK

/-! Union-closed round 16, e369: enclosure layer E4b (generated by r16/lean/enc/gen_enc_k2.py, D2 step 20).
K2P = -(A0+B') - mu(a*+d0) - 2 theta m and K2M = (A0-B') - mu(a*+d0) - 2 theta m at the root r lie in Program A's enclosures,
with a* = m h(r^2)/(r h(r)), d0 = 2m - a* + 2 qL (m/r)/(p c), c = r - h(r)/p, kappa = 39/100, a0 = 9/50, mu = 14/5, theta = 23,
beta = 1 - D/kappa, b0 = exp(beta log a0), W = (kappa-D)/(1-b0), eta = (kappa-D)/D (b0-a0)/(1-b0), A0 = W/2,
B' = eta (t0+D) + W (a0 - 1/2) - mu d0 (certA_r16.py lines 57-73). Evaluator UCEncEval with exp (grid 2^-{P}, {N} log terms,
60 exp terms). The sub-expressions eL2, eM, eQL, eHr, eP, eAlpha, eD are re-defined here as eL2', ... (same terms). -/
namespace UCEnc

{Kd}

{chr(10).join(defs)}

{chks}
{rd}
/-- for the root r of froot in [RL, RH]: K2P, K2M lie in Program A's enclosures -/
theorem K2_root (r : ℝ) (h1 : ((RL : ℚ) : ℝ) ≤ r) (h2 : r ≤ ((RH : ℚ) : ℝ)) (hr : froot r = 0) :
    (((K2PL : ℚ) : ℝ) ≤ eK2P'.eval r ∧ eK2P'.eval r ≤ ((K2PH : ℚ) : ℝ)) ∧
    (((K2ML : ℚ) : ℝ) ≤ eK2M'.eval r ∧ eK2M'.eval r ≤ ((K2MH : ℚ) : ℝ)) := by
  obtain ⟨a, b⟩ := root_in_RL2_RH2 r h1 h2 hr
  have hx : XR.mem r := And.intro a b
  exact ⟨chk_sound _ _ _ _ _ _ K2P_chk r hx, chk_sound _ _ _ _ _ _ K2M_chk r hx⟩

end UCEnc

#print axioms UCEnc.K2_root
'''
open(os.path.join(D, 'UCEncK2.lean'), 'w').write(body(False))
open(os.path.join(D, 'UCEncK2_red.lean'), 'w').write(body(True))
print("RESULT gen_enc_k2 ok P", P, "N", N)
