# D2 step 19 (12 Dec 2026): enclosure layer E4a. K1, K3, K4, K5 (the box-layer constants that need no exp) as reflective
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
for k in ('K1L', 'K1H', 'K3L', 'K3H', 'K4L', 'K4H', 'K5L', 'K5H'):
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
v = X('v')
# formulas (certA_r16.py lines 57-61, gen_lean_box.py line 43-44): natural log, L = log 2, C_cov = 13/25
L = log(cv(2)); m = Fr(1, 2) + (1 - v) * log(1 + v) / (2 * L); q = 2 * m - 1; qL = q * L
hr = (0 - v * log(v)) - (1 - v) * log(1 - v); p = log((1 - v) / v)
gam = hr / v; alpha = 1 - gam / p; t0 = v - m; Dd = (0 - hr) / (p * alpha) - t0; Cc = Fr(13, 25)
EX = dict(K1=Cc * hr / qL, K3=(0 - m) + Dd + Cc * v / qL, K4=qL, K5=(0 - cv(Cc)) / qL)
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
def enc(e, Xr):
    t = e.t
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
    return f"(E.{t[0]} {lean(t[1])} {lean(t[2])})"
defs = []
for nm, e in (('eL2', L), ('eM', m), ('eQL', qL), ('eHr', hr), ('eP', p), ('eAlpha', alpha), ('eD', Dd)):
    defs.append(f"def {nm} : E := {lean(e)}"); names[id(e)] = nm
for k, e in EX.items(): defs.append(f"def e{k} : E := {lean(e)}")
Kd = "\n".join(f"def {k} : ℚ := ({x.numerator} / {x.denominator} : ℚ)" for k, x in K.items())
def body(red):
    chks = "\n".join(f"theorem {k}_chk : chk {P} {N} XR e{k} {k}L {k}H = true := by decide +kernel" for k in EX)
    rd = f"\ntheorem K1_RED : chk {P} {N} XR eK1 K1H K1H = true := by decide +kernel\n" if red else ""
    return f'''import UCEncEval

/-! Union-closed round 16, e369: enclosure layer E4a (generated by r16/lean/enc/gen_enc_k.py, D2 step 19).
The box-layer constants K1 = C_cov h(r)/(qL), K3 = -m + D + C_cov r/(qL), K4 = qL, K5 = -C_cov/(qL) (L = log 2, C_cov = 13/25,
m = 1/2 + (1-r) log(1+r)/(2L), q = 2m-1, h(r) = -r log r - (1-r) log(1-r), p = log((1-r)/r), gamma = h(r)/r,
alpha = 1 - gamma/p, t0 = r - m, D = -h(r)/(p alpha) - t0) at the root r lie in Program A's enclosures [KxL, KxH]
(the KR.ok hypothesis of UCBoxSound_e369, for these four constants). Evaluator UCEncEval (grid 2^-{P}, {N} Taylor terms). -/
namespace UCEnc

{Kd}

def XR : IQ := ⟨RL2, RH2⟩
{chr(10).join(defs)}

{chks}
{rd}
/-- for the root r of froot in [RL, RH]: K1, K3, K4, K5 (as E-expressions in r) lie in Program A's enclosures -/
theorem K1345_root (r : ℝ) (h1 : ((RL : ℚ) : ℝ) ≤ r) (h2 : r ≤ ((RH : ℚ) : ℝ)) (hr : froot r = 0) :
    (((K1L : ℚ) : ℝ) ≤ eK1.eval r ∧ eK1.eval r ≤ ((K1H : ℚ) : ℝ)) ∧ (((K3L : ℚ) : ℝ) ≤ eK3.eval r ∧ eK3.eval r ≤ ((K3H : ℚ) : ℝ)) ∧
    (((K4L : ℚ) : ℝ) ≤ eK4.eval r ∧ eK4.eval r ≤ ((K4H : ℚ) : ℝ)) ∧ (((K5L : ℚ) : ℝ) ≤ eK5.eval r ∧ eK5.eval r ≤ ((K5H : ℚ) : ℝ)) := by
  obtain ⟨a, b⟩ := root_in_RL2_RH2 r h1 h2 hr
  have hx : XR.mem r := And.intro a b
  exact ⟨chk_sound _ _ _ _ _ _ K1_chk r hx, chk_sound _ _ _ _ _ _ K3_chk r hx, chk_sound _ _ _ _ _ _ K4_chk r hx,
    chk_sound _ _ _ _ _ _ K5_chk r hx⟩

end UCEnc

#print axioms UCEnc.K1345_root
'''
open(os.path.join(D, 'UCEncK.lean'), 'w').write(body(False))
open(os.path.join(D, 'UCEncK_red.lean'), 'w').write(body(True))
print("RESULT gen_enc_k ok P", P, "N", N)
