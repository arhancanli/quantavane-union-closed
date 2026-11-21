# Round 16, Program B (written separately from certA_r16.py). Binary64 intervals with one-ulp outward widening after every
# operation (math.nextafter); constants, scalar bounds and transcendental point values from mpmath.iv (60 digits).
# Quantavane union-closed lane, 22 Nov 2026. Certifies for (params JSON, certificate JSON):
#   N8  (a) coverage of [m - eps, 1] x [0, 1] by the boxes (strip-by-strip chaining in t, different from Program A's area+overlap test);
#       (b) all 8 branches per box; (c) y1..y6 >= 0 and the scalar bound <= 0 (mpmath.iv); (d) Phi >= 0 on [0,1] by breadth-first
#       bisection, Phi = RHS - psi evaluated with B's own grouping: zeta as ONE enclosure through R (one term at a time), omega from
#       endpoint values of num and the derivative bound -2 ln 2 <= num' <= 2/e (ROUND16 Lemma 6.6(vii)), divided by B's phi enclosure;
#       end intervals by Lemma 6.6(v) (at 0) and (vi) (at 1).
#   N2, N4, N5 as certB_v2.py (T side).   Usage: python certB_r16.py params.json certs.json [N8 N2 N4 N5]
# Notation as certA_r16.py / NOTEBOOK 13.15.
import sys, json, math, time
from collections import deque
from fractions import Fraction
import mpmath
from mpmath import iv
iv.dps = 60
INF = math.inf
dn = lambda v: math.nextafter(v, -INF)
up = lambda v: math.nextafter(v, INF)

class X:
    __slots__ = ('a', 'b')
    def __init__(s, a, b=None):
        s.a = a; s.b = a if b is None else b
    def __add__(s, o):
        o = cv(o); return X(dn(s.a + o.a), up(s.b + o.b))
    __radd__ = __add__
    def __neg__(s): return X(-s.b, -s.a)
    def __sub__(s, o):
        o = cv(o); return X(dn(s.a - o.b), up(s.b - o.a))
    def __rsub__(s, o): return cv(o) - s
    def __mul__(s, o):
        o = cv(o); ps = (s.a * o.a, s.a * o.b, s.b * o.a, s.b * o.b)
        return X(dn(min(ps)), up(max(ps)))
    __rmul__ = __mul__
    def __truediv__(s, o):
        o = cv(o)
        assert o.a > 0 or o.b < 0, "division by interval containing 0"
        qs = (s.a / o.a, s.a / o.b, s.b / o.a, s.b / o.b)
        return X(dn(min(qs)), up(max(qs)))
    def __rtruediv__(s, o): return cv(o) / s
    def __repr__(s): return f"[{s.a!r}, {s.b!r}]"
def cv(v):
    if isinstance(v, X): return v
    if isinstance(v, int) and abs(v) < 2**52: return X(float(v))
    if isinstance(v, Fraction):
        f = float(v)
        return X(f) if Fraction(f) == v else X(dn(f), up(f))
    if isinstance(v, float): return X(v)
    raise TypeError(type(v))
def fromiv(w):       # mpmath interval -> outward binary64 interval
    return X(dn(float(w.a)), up(float(w.b)))
def hull(*xs): return X(min(x.a for x in xs), max(x.b for x in xs))
def vmax(x, y): return X(max(x.a, y.a), max(x.b, y.b))
def ppos(x): return X(max(x.a, 0.0), max(x.b, 0.0))
def sqr(x):
    lo_ = 0.0 if x.a <= 0 <= x.b else min(abs(x.a), abs(x.b))
    hi_ = max(abs(x.a), abs(x.b))
    return X(dn(lo_ * lo_) if lo_ > 0 else 0.0, up(hi_ * hi_))
def xsqrt(x):
    assert x.a >= 0 or x.a > -1e-300
    return X(dn(math.sqrt(max(x.a, 0.0))) if x.a > 0 else 0.0, up(math.sqrt(x.b)))

# ---- constants via mpmath.iv -------------------------------------------------------------------------------------
def ent_iv(x):   # x: mpmath iv point/interval strictly inside (0,1)
    return -x * iv.log(x) - (1 - x) * iv.log(1 - x)
def rootfun(x): return -(1 - x) * iv.log(1 - x) - x * iv.log(1 + x)
mpmath.mp.dps = 60
r_f = mpmath.findroot(lambda x: -(1 - x) * mpmath.log(1 - x) - x * mpmath.log(1 + x), 0.69)
rlo, rhi = r_f - mpmath.mpf(10) ** -50, r_f + mpmath.mpf(10) ** -50
assert rootfun(iv.mpf(rlo)).a > 0 and rootfun(iv.mpf(rhi)).b < 0, "root bracket"
R_ = iv.mpf([rlo, rhi]); L_ = iv.log(2)
M_ = iv.mpf(1) / 2 + (1 - R_) * iv.log(1 + R_) / (2 * L_); Q_ = 2 * M_ - 1
TAU_ = (iv.mpf(1) / 2 - R_ ** 2) / (R_ ** 2 * (1 - R_) ** 2)
HR_ = ent_iv(R_); P_ = iv.log((1 - R_) / R_); C_ = R_ - HR_ / P_
GAM_ = HR_ / R_; ALP_ = 1 - GAM_ / P_; T0_ = R_ - M_; BM_ = -HR_ * GAM_ / (P_ * ALP_)
D_ = HR_ / (abs(P_) * ALP_) - T0_          # = -h_r/(p alpha) - t0, written with |p|
ES_ = GAM_ * M_; AST_ = M_ * ent_iv(R_ ** 2) / (R_ * HR_)
D0_ = 2 * M_ - AST_ - 2 * Q_ * L_ * (M_ / R_) / (abs(P_) * C_)
DB_ = iv.mpf(11) / (1 - 1 / (44 * Q_ * L_))
KAP_ = iv.mpf(39) / 100; CC_ = iv.mpf(13) / 25; KE_ = iv.mpf(11) / 50; KF_ = iv.mpf(1) / 20

Pj = json.load(open(sys.argv[1]))
fr = lambda k: Fraction(Pj[k])
EPSf, Zf, A0f, MUf, THf, PSIf, RMAXf, E1f = (fr(k) for k in ['eps', 'z', 'a0', 'mu', 'theta', 'Psi', 'Rmax', 'e1'])
mpq = lambda f: iv.mpf(f.numerator) / f.denominator
EPS_, A0_, MU_, TH_, PSI_ = mpq(EPSf), mpq(A0f), mpq(MUf), mpq(THf), mpq(PSIf)
BETA_ = 1 - D_ / KAP_
B0_ = iv.exp(BETA_ * iv.log(A0_))
W_ = (KAP_ - D_) / (1 - B0_); ETA_ = (KAP_ - D_) / D_ * (B0_ - A0_) / (1 - B0_)
AA_ = W_ / 2; BP_ = ETA_ * (T0_ + D_) + W_ * (A0_ - iv.mpf(1) / 2) - MU_ * D0_
G0_ = ETA_ * T0_ - MU_ * (1 - AST_)
assert BETA_.a > 0 and (AA_ - BP_).a > 0

r, L, m, q, hr, p, c = map(fromiv, (R_, L_, M_, Q_, HR_, P_, C_))
tau, gam, t0, bm, D, es, astar, d0, Db = map(fromiv, (TAU_, GAM_, T0_, BM_, D_, ES_, AST_, D0_, DB_))
kE, kF, Ccov = fromiv(KE_), fromiv(KF_), fromiv(CC_)
eps, mu, th, Psi = map(fromiv, (EPS_, MU_, TH_, PSI_))
Apl, Amn, Gamma0 = fromiv(AA_ + BP_), fromiv(AA_ - BP_), fromiv(G0_)
sqrtL = fromiv(iv.sqrt(L_))
MINS = [tuple(cv(Fraction(v)) for v in row) for row in Pj['minorants']]
F45, F65, F75, F9825 = cv(Fraction(4, 5)), cv(Fraction(6, 5)), cv(Fraction(7, 5)), cv(Fraction(98, 25))
# ---- point values and monotone enclosures ------------------------------------------------------------------------
def ent_at(x):          # x a float in [0,1]; returns outward interval of h(x)
    if x <= 0.0 or x >= 1.0: return X(0.0)
    return fromiv(ent_iv(iv.mpf(x)))
_cache_phi = {}
def phi_at(x):
    if x <= 0.0 or x >= 1.0: return X(0.0)
    if x in _cache_phi: return _cache_phi[x]
    xx = iv.mpf(x); Ixx = xx * xx * (1 + TAU_ * (1 - xx) ** 2)
    v = fromiv(iv.sqrt(ent_iv(Ixx) / L_)); _cache_phi[x] = v; return v
def ent_box(xa, xb):    # h increasing on [0,1/2], decreasing on [1/2,1]
    ha, hb = ent_at(xa), ent_at(xb)
    if xb <= 0.5: return X(ha.a, hb.b)
    if xa >= 0.5: return X(hb.a, ha.b)
    return X(min(ha.a, hb.a), L.b)
def phi_box(xa, xb):    # phi increasing on [0,r], decreasing on [r,1]  (I(x,x) increasing; h(I) peaks at I = 1/2 <=> x = r)
    pa, pb = phi_at(xa), phi_at(xb)
    if xb < r.a: return X(pa.a, pb.b)
    if xa > r.b: return X(pb.a, pa.b)
    return X(min(pa.a, pb.a), 1.0)


def run1d(name, ok, minw=1e-13, cap=3_000_000):
    q_ = deque([(0.0, 1.0)]); n = 0
    while q_:
        a_, b_ = q_.popleft(); n += 1
        if n > cap: raise RuntimeError(f"{name}: cap")
        if ok(a_, b_): continue
        if b_ - a_ < minw: raise RuntimeError(f"{name}: FAIL near {a_!r}")
        md = 0.5 * (a_ + b_); q_.append((a_, md)); q_.append((md, b_))
    return n

# ---- round 16 additions -------------------------------------------------------------------------------------------
_cache_ent = {}
def ent_at(x):          # (replaces the PV version: cached) outward interval of h(x), x a float in [0,1]
    if x <= 0.0 or x >= 1.0: return X(0.0)
    v = _cache_ent.get(x)
    if v is None: v = fromiv(ent_iv(iv.mpf(x))); _cache_ent[x] = v
    return v
_cache_g = {}
def g_at(u):            # g(u) = u + (1 - u) ln(1 - u) at a float u in [0,1]  (mpmath.iv), g(0) = 0, g(1) = 1
    if u <= 0.0: return X(0.0)
    if u >= 1.0: return X(1.0)
    v = _cache_g.get(u)
    if v is None:
        uu = iv.mpf(u); v = fromiv(uu + (1 - uu) * iv.log(1 - uu)); _cache_g[u] = v
    return v
def num_at(x):          # num(x) = x^2 - 2 x g(x) + g(x^2) at a float x (x^2 enclosed outward, g increasing)
    xx = X(x) * X(x)
    gsq = X(g_at(max(xx.a, 0.0)).a, g_at(min(xx.b, 1.0)).b)
    return xx - 2 * X(x) * g_at(x) + gsq
NUM_DLO, NUM_DHI = -1.3862943611198908, 0.73575888234288467   # >= -2 ln 2 - 1e-16 and >= 2/e (checked below in mpmath)
assert (iv.mpf(NUM_DLO) + 2 * iv.log(2)).b <= 0 and (iv.mpf(NUM_DHI) - 2 * iv.exp(-1)).a >= 0, "derivative bounds of num"
B_SMALL, B_NEAR1 = 1e-4, 1e-4
def om_box(xa, xb):
    """Enclosure of omega on [xa, xb] (floats); None if B cannot enclose it there."""
    if xa == 0.0:              # omega <= x sqrt(L / (2 ln(1/x))), increasing (Lemma 6.6(v))
        if xb > B_SMALL: return None
        lg = fromiv(iv.log(1 / iv.mpf(xb)))
        return X(0.0, (X(xb) * xsqrt(L / (2 * lg))).b)
    if xb == 1.0:              # omega <= sqrt(L b ln(1/b)) / (1 - b), b = 1 - xa (Lemma 6.6(vi))
        if xa < 1.0 - B_NEAR1: return None
        bb_ = X(1.0) - X(xa)
        if bb_.a <= 0: return None
        lg = fromiv(iv.log(1 / iv.mpf(bb_.b)))
        return X(0.0, (xsqrt(L * X(bb_.b) * lg) / (X(1.0) - X(bb_.b))).b)
    na, nb = num_at(xa), num_at(xb); w = X(xb) - X(xa)
    lo_ = max((na - X(-NUM_DLO) * w).a, (nb - X(NUM_DHI) * w).a, 0.0)      # num' in [-2 ln 2, 2/e]
    hi_ = min((na + X(NUM_DHI) * w).b, (nb + X(-NUM_DLO) * w).b)
    ph = phi_box(xa, xb)
    if ph.a <= 0: return None
    return X(lo_, max(lo_, hi_)) / ph
def R_box(xa, xb):      # R(x) = [h(r x) + qL phi(x) - x h_r - r h(x)]/(qL), one term at a time
    qL = q * L
    rxa, rxb = max((r * X(xa)).a, 0.0), min((r * X(xb)).b, 1.0)
    numr = ent_box(rxa, rxb) + qL * phi_box(xa, xb) - X(xa, xb) * hr - r * ent_box(xa, xb)
    return numr / qL
def zeta_box(xa, xb):   # zeta = C R - (x - m) h - D h  (D: SU's constant)
    hb = ent_box(xa, xb)
    return Ccov * R_box(xa, xb) - (X(xa, xb) - m) * hb - D * hb

def frx(v):             # Fraction -> outward float interval
    f = float(v)
    if Fraction(f) == v: return X(f)
    return X(dn(f), up(f))
def mpq_(f): return iv.mpf(f.numerator) / f.denominator

def coverageB(boxes):
    sm = min(b[0] for b in boxes)
    assert mpq_(sm).b <= (M_ - EPS_).a, "N8 (a): bottom edge above m - eps"
    assert max(b[1] for b in boxes) == 1 and min(b[2] for b in boxes) == 0 and max(b[3] for b in boxes) == 1, "N8 (a): edges"
    cuts = sorted(set([b[0] for b in boxes] + [b[1] for b in boxes]))
    for k in range(len(cuts) - 1):
        a_, b_ = cuts[k], cuts[k + 1]
        strip = sorted((bx[2], bx[3]) for bx in boxes if bx[0] <= a_ and b_ <= bx[1])
        assert all(not (bx[0] < b_ and a_ < bx[1]) or (bx[0] <= a_ and b_ <= bx[1]) for bx in boxes), "N8 (a): box not aligned to strips"
        tcur = Fraction(0)
        for (u, v) in strip:
            assert u == tcur, f"N8 (a): gap or overlap in strip [{float(a_)}, {float(b_)}] at t = {float(tcur)}"
            tcur = v
        assert tcur == 1, f"N8 (a): strip [{float(a_)}, {float(b_)}] ends at t = {float(tcur)}"
    return len(cuts) - 1

def N8(i0=0, i1=None, step=1):
    C = json.load(open(sys.argv[2]))
    certs = [(tuple(Fraction(v) for v in cc['box']), int(cc['sig']), int(cc['beta']), int(cc['dlt']), tuple(Fraction(v) for v in cc['y']))
             for cc in C['certs']]
    boxes = sorted(set(b for b, *_ in certs))
    br = {}
    for b, s_, be, dl, y in certs: br.setdefault(b, []).append((s_, be, dl))
    for b in boxes: assert sorted(br[b]) == sorted((s_, be, dl) for s_ in (1, -1) for be in (0, 1) for dl in (1, -1)), "N8 (b)"
    nstrips = coverageB(boxes)
    QL_ = Q_ * L_; MT_ = MU_ + TH_; Zq = mpq_(Zf)
    tot = 0; worst = -mpmath.inf; t1 = time.time()
    i1 = len(certs) if i1 is None else min(i1, len(certs))
    for i, (box, sg, be, dl, y) in enumerate(certs):
        if not (i0 <= i < i1 and (i - i0) % step == 0): continue
        assert min(y[1:]) >= 0, "N8 (c): negative multiplier"
        sl, sh, tl, tu = (mpq_(v) for v in box); Y = [mpq_(v) for v in y]
        lx_ = AA_ + BP_ if sg > 0 else -(AA_ - BP_)
        ch_ = lx_ + MU_ * (AST_ + D0_) - 2 * MT_ * sl + 2 * TH_ * (M_ - EPS_) - PSI_
        ts_ = tl if dl > 0 else tu
        K0_ = (-(AA_ + BP_) * ES_ if sg > 0 else (AA_ - BP_) * ES_) + be * BM_ * M_ - MU_ * D0_ * ES_ - MU_ * QL_ * tl * tu + 2 * MT_ * Zq * sl
        bound = K0_ + Y[0] + Y[1] * sh - Y[2] * sl + Y[3] * tu - Y[4] * tl - Y[5] * Zq
        assert bound.b <= 0, f"N8 (c): scalar bound {bound} > 0 at cert {i}"
        worst = max(worst, bound.b)
        # B's own grouping (independent of Program A's a0..a6 expansion): zeta is enclosed as ONE function through R
        # (zeta_box: C R - (x - m) h - D h, R one term at a time), the other terms are collected by basis function.
        cx = fromiv(Y[1] - Y[2] + 2 * MT_ * Zq)
        cH = fromiv(-Y[5] - ch_)
        cP = fromiv(Y[3] - Y[4] - Y[6] * dl * QL_ - MU_ * QL_ * (tl + tu) + MT_ * ts_ * QL_)
        cO = fromiv(Y[6] * dl - MT_ * ts_)
        c1 = fromiv(Y[0])
        def val(xa, xb):
            om = om_box(xa, xb)
            if om is None: return None
            v = c1 + cx * X(xa, xb) + cH * ent_box(xa, xb) + cP * phi_box(xa, xb) + cO * om
            if be: v = v - zeta_box(xa, xb)
            return v
        def ok(xa, xb):
            v = val(xa, xb)
            if v is not None and v.a > 0: return True
            md = 0.5 * (xa + xb); vm = val(md, md)          # rigorous value at a point: a negative upper bound is a located failure
            if vm is not None and vm.b < 0: raise RuntimeError(f"N8[{i}]: Phi({md!r}) <= {vm.b!r} < 0 (located)")
            return False
        tot += run1d(f'N8[{i}]', ok, minw=1e-13, cap=4_000_000)
        if i % 500 == 0: print(f"  N8 progress {i}/{len(certs)}: {tot} intervals, {time.time()-t1:.0f}s", flush=True)
    return f"certificates [{i0}, {i1}) step {step} of {len(certs)}: {len(boxes)} boxes in {nstrips} strips, {len(certs)} branches, {tot} intervals; worst scalar bound {float(worst):.6e}"
def N2():
    tot = 0
    for k, (a_, b_, c_, d_) in enumerate(MINS):
        def ok(xa, xb, a_=a_, b_=b_, c_=c_, d_=d_):
            hb = ent_box(xa, xb); pb = phi_box(xa, xb); xx = X(xa, xb)
            rhs = a_ * pb + b_ * hb + c_ * xx + d_
            if rhs.b < 0: return True
            pl = dn(xa * hb.a) if (xa > 0 and hb.a > 0) else 0.0
            lhs_lo = dn(math.sqrt(pl)) if pl > 0 else 0.0
            return lhs_lo > rhs.b
        tot += run1d(f'N2[{k}]', ok)
    return tot

SMIN = (m - eps).a          # float <= m - eps
ZG = dn(float(Zf)) if Fraction(float(Zf)) > Zf else float(Zf)      # <= z
ZT = up(float(Zf)) if Fraction(float(Zf)) < Zf else float(Zf)      # >= z
E1 = dn(float(E1f)) if Fraction(float(E1f)) > E1f else float(E1f)  # <= e1
RMX = up(float(RMAXf))

def N4(cap=60_000_000):
    Pm = mu * (2 * (m - eps) - 1) - m - Gamma0 + Psi
    assert (th - 12.5 * mu * q).a > 0, "theta >= 12.5 mu q"
    assert Pm.a > 0 and (cv(E1f) * F9825 * mu * q - Pm).b < 0, "e1 small enough"
    dom = ((E1, ZT), (0.0, 1.0), (SMIN, 1.0))
    q_ = deque([dom]); n = 0
    while q_:
        B = q_.pop(); n += 1
        if n > cap: raise RuntimeError("N4 cap")
        e, t, s = (X(a_, b_) for a_, b_ in B)
        if (e - F45 * t - cv(Fraction(27, 400))).a > 0: continue
        if (e - F65 * t - cv(Fraction(21, 10000))).a > 0: continue
        if (e - ent_box(B[2][0], min(B[2][1], 1.0))).a > 0: continue
        tt = sqr(t)
        U0 = vmax(cv(Fraction(809, 500)) * s * e, 2 * s * e - q * L * tt)
        g1 = U0 + q * L * tt - 2 * s * e
        g2 = 2 * kE * t * sqr(e - hr * t)
        g3 = tt / Db * ppos(s - e / p - c * t)
        g4 = cv(Fraction(4, 25)) * sqr(ppos(sqrtL * t - F75 * e))
        glo = vmax(vmax(g1, g2), vmax(g3, g4))
        sig = X(0.0)
        for (a_, b_, c_, d_) in MINS: sig = vmax(sig, a_ * t + b_ * e + c_ * s + d_)
        v = (Gamma0 + m + mu - Psi) * e - sqr(sig) - mu * U0 - th * (glo + 2 * (s - m + eps) * e)
        if v.b <= 0: continue
        sc = [3.0, 1.5, 60.0]
        k = max(range(3), key=lambda i: (B[i][1] - B[i][0]) * sc[i])
        if B[k][1] - B[k][0] < 1e-13: raise RuntimeError(f"N4 FAIL box {B} upper {v.b}")
        md = 0.5 * (B[k][0] + B[k][1])
        B1 = list(B); B2 = list(B); B1[k] = (B[k][0], md); B2[k] = (md, B[k][1])
        q_.append(tuple(B1)); q_.append(tuple(B2))
    return n

def N5():
    v = G0_ - PSI_ - 2 * EPS_ * TH_
    assert v.a > 0, f"N5 FAIL {v}"
    return float(v.a)


if __name__ == '__main__':
    which = sys.argv[3:] or ['N5', 'N8', 'N2', 'N4']
    print(f"Program B r16 (binary64 outward + mpmath.iv); params {sys.argv[1]}; certificates {sys.argv[2]}")
    print(f"m in {m}, Gamma0 in {Gamma0}, A0+B' in {Apl}, A0-B' in {Amn}, SMIN = {SMIN!r}")
    for w in which:
        t1 = time.time()
        try:
            out = N8(*map(int, w.split(':')[1:])) if w.startswith('N8:') else globals()[w]()
            print(f"{w}: PASS ({out}) [{time.time()-t1:.1f}s]", flush=True)
        except (AssertionError, RuntimeError) as ex:
            print(f"{w}: FAIL: {ex} [{time.time()-t1:.1f}s]", flush=True)
