# Round 16, Program A (python-flint / Arb ball arithmetic). Quantavane union-closed lane, 21-22 Nov 2026.
# Certifies, for a params JSON file and a certificate JSON file (from gen_cert.py, untrusted):
#   N8  the G-side inequality (P_G) of Theorem JB in LP-dual form with the omega bound (Lemma 6.6, NOTEBOOK 13.15):
#       (a) the boxes [s_lo,s_hi] x [t_lo,t_hi] cover [m - eps, 1] x [0, 1] (total area exact, interiors pairwise disjoint);
#       (b) every box carries the 8 branches (sig, beta, dlt) in {+1,-1} x {0,1} x {+1,-1};
#       (c) for each branch, y1..y6 >= 0 and the scalar bound K0 + y0 + y1 s_hi - y2 s_lo + y3 t_hi - y4 t_lo - y5 z <= 0;
#       (d) for each branch, Phi(x) >= 0 on [0,1] (1-D bisection with enclosures), where Phi is RECOMPUTED here from the
#           parameters, the box, the branch and y (the certificate file carries only the box, the branch and y).
#   N2  sqrt(x h(x)) >= a_k phi(x) + b_k h(x) + c_k x + d_k on [0,1] (minorants used by N4)        [as certA_v2.py]
#   N4  Lambda_T(e,t,s) - Psi e <= 0 on D_T (T side, Lemma 13.3)                                     [as certA_v2.py]
#   N5  Gamma0 - Psi - 2 eps theta > 0                                                                 [as certA_v2.py]
# Phi(x) = y0 + (y1 - y2) x + (y3 - y4) phi - y5 h - y6 dlt (qL phi - omega) - psi(x),
# psi(x) = c_h h + beta zeta + mu qL (t_lo + t_hi) phi - 2 (mu + theta) z x - (mu + theta) t_* (qL phi - omega),
# c_h = lx_sig + mu (a* + d0) - 2 (mu + theta) s_lo + 2 theta (m - eps) - Psi, lx_+ = A0 + B', lx_- = -(A0 - B'),
# K0 = (sig=+: -(A0+B') e*; sig=-: (A0-B') e*) + beta b_m m - mu d0 e* - mu qL t_lo t_hi + 2 (mu + theta) z s_lo,
# t_* = t_lo if dlt = +1 else t_hi, zeta = C R - (x - m) h - D h, R = [h(r x) + qL phi - x h_r - r h]/(qL),
# omega(x) = [x^2 - 2 x g(x) + g(x^2)] / phi(x) (0 at x = 0, 1), g(u) = u + (1 - u) ln(1 - u).
# Usage: python certA_r16.py params.json certs.json [N8 N2 N4 N5]
import sys, json, time
from fractions import Fraction as Fr
from flint import arb, ctx
ctx.prec = 160

def A(v):
    if isinstance(v, arb): return v
    if isinstance(v, Fr): return arb(v.numerator) / v.denominator
    if isinstance(v, int): return arb(v)
    if isinstance(v, float): return arb(Fr(v).numerator) / Fr(v).denominator
    return arb(v)
def iv(lo_, hi_): return A(lo_).union(A(hi_))
def lo(a): return a.lower()
def hi(a): return a.upper()
def amax(a, b):
    l = lo(a) if lo(a) >= lo(b) else lo(b)
    h_ = hi(a) if hi(a) >= hi(b) else hi(b)
    return l.union(h_)
def pos(a): return amax(a, arb(0))
def sq(a):
    al, ah = a.abs_lower(), a.abs_upper()
    return (al * al).union(ah * ah)

# ---- constants (as certA_v2.py) --------------------------------------------------------------------------------
L = arb(2).log()
def h_pt(x):
    x = A(x)
    if x == 0 or x == 1: return arb(0)
    return -x * x.log() - (1 - x) * (1 - x).log()
def froot(x): x = A(x); return -(1 - x) * (1 - x).log() - x * (1 + x).log()
rl, rh = Fr('0.69090773872540775'), Fr('0.69090773872540776')
assert froot(rl) > 0 and froot(rh) < 0, "r enclosure"
for _ in range(80):
    mid = (rl + rh) / 2; v = froot(mid)
    if v > 0: rl = mid
    elif v < 0: rh = mid
    else: break
assert froot(rl) > 0 and froot(rh) < 0
r = iv(rl, rh)
m = arb(1) / 2 + (1 - r) * (1 + r).log() / (2 * L); q = 2 * m - 1
tau = (arb(1) / 2 - r * r) / (r * r * (1 - r) ** 2)
hr = h_pt(r); p = ((1 - r) / r).log(); c = r - hr / p
gam = hr / r; alpha = 1 - gam / p; t0 = r - m; bm = -hr * gam / (p * alpha); D = -hr / (p * alpha) - t0
es = gam * m; astar = m * h_pt(r * r) / (r * hr); a_s = m / r; d0 = 2 * m - astar + 2 * q * L * a_s / (p * c)
Db = arb(11) / (1 - 1 / (44 * q * L)); kE = arb(11) / 50; kap = arb(39) / 100; Ccov = arb(13) / 25
assert (bm - (t0 + D) * gam).abs_upper() < arb('1e-40'), "identity b_m = (t0+D) gamma"
assert hi(tau) < 0.5 and lo(tau) > 0

P = json.load(open(sys.argv[1]))
EPS = Fr(P['eps']); Z = Fr(P['z']); A0f = Fr(P['a0']); MU = Fr(P['mu']); TH = Fr(P['theta']); PSI = Fr(P['Psi'])
E1 = Fr(P['e1']); MINS = [tuple(Fr(c_) for c_ in row) for row in P['minorants']]
eps, z, a0, mu, theta, Psi = A(EPS), A(Z), A(A0f), A(MU), A(TH), A(PSI)
beta_ = 1 - D / kap; b0 = (beta_ * a0.log()).exp()
W = (kap - D) / (1 - b0); eta = (kap - D) / D * (b0 - a0) / (1 - b0); A0 = W / 2
Bp = eta * (t0 + D) + W * (a0 - arb(1) / 2) - mu * d0; Gamma0 = eta * t0 - mu * (1 - astar)
assert beta_ > 0 and A0 + Bp > 0 and A0 - Bp > 0

# ---- enclosures ------------------------------------------------------------------------------------------------
def h_iv(xl, xh):       # h increasing on [0,1/2], decreasing on [1/2,1]
    vl, vh = h_pt(xl), h_pt(xh)
    if xh <= Fr(1, 2): return lo(vl).union(hi(vh))
    if xl >= Fr(1, 2): return lo(vh).union(hi(vl))
    lw = lo(vl) if lo(vl) <= lo(vh) else lo(vh)
    return lw.union(hi(L))
def h_arbiv(al, ah):    # same for arb endpoints
    vl, vh = h_pt(al), h_pt(ah)
    if ah <= arb(1) / 2: return lo(vl).union(hi(vh))
    if al >= arb(1) / 2: return lo(vh).union(hi(vl))
    lw = lo(vl) if lo(vl) <= lo(vh) else lo(vh)
    return lw.union(hi(L))
def Ixx_pt(x): x = A(x); return x * x * (1 + tau * (1 - x) ** 2)
def phi_pt(x):
    x = A(x)
    if x == 0 or x == 1: return arb(0)
    return (h_pt(Ixx_pt(x)) / L).sqrt()
# I(x,x) increases on [0,1] (derivative 2x[1 + tau(1-x)(1-2x)] > 0 since tau < 1/2) and I(r,r) = 1/2, so phi increases on [0,r]
# and decreases on [r,1]; phi(r) = 1.
def phi_iv(xl, xh):
    vl, vh = phi_pt(xl), phi_pt(xh)
    if A(xh) < r: return lo(vl).union(hi(vh))
    if A(xl) > r: return lo(vh).union(hi(vl))
    lw = lo(vl) if lo(vl) <= lo(vh) else lo(vh)
    return lw.union(arb(1))
def g_pt(u):            # g(u) = u + (1-u) ln(1-u), increasing on [0,1], g(0) = 0, g(1) = 1
    u = A(u)
    if u == 1: return arb(1)
    if u == 0: return arb(0)
    return u + (1 - u) * (1 - u).log()
OMEGA_SMALL = Fr(1, 1000)     # on (0, x] with x <= 1/1000: omega <= x sqrt(L / (2 ln(1/x)))   (ROUND16 Lemma 6.6(v))
OMEGA_NEAR1 = Fr(1, 1000)     # on [1 - b, 1) with b <= 1/1000: omega <= sqrt(L b ln(1/b)) / (1 - b)  (ROUND16 Lemma 6.6(vi))
def omega_iv(xl, xh):
    """Enclosure of omega on [xl, xh] (exact rationals, 0 <= xl < xh <= 1); None if not available (the caller splits)."""
    if xl == 0:
        if xh > OMEGA_SMALL: return None
        ub = A(xh) * (L / (2 * (1 / A(xh)).log())).sqrt()          # Lemma 6.6(v)
        return arb(0).union(hi(ub))
    if xh == 1:
        if 1 - xl > OMEGA_NEAR1: return None
        b = 1 - A(xl)
        ub = (L * b * (1 / b).log()).sqrt() / (1 - b)               # Lemma 6.6(vi)
        return arb(0).union(hi(ub))
    # 0 < xl < xh < 1: num = x^2 - 2 x g(x) + g(x^2) >= 0 with x^2, x g(x), g(x^2) increasing; phi > 0 on [xl, xh]
    Xl, Xh = A(xl), A(xh)
    nlo = Xl * Xl - 2 * Xh * g_pt(Xh) + g_pt(Xl * Xl)
    nhi = Xh * Xh - 2 * Xl * g_pt(Xl) + g_pt(Xh * Xh)
    nlo = lo(nlo) if lo(nlo) > 0 else arb(0)
    num = nlo.union(hi(nhi))
    ph = phi_iv(xl, xh)
    if not lo(ph) > 0: return None
    return num / ph

def bisect1d(name, test, a=Fr(0), b=Fr(1), minw=Fr(1, 10**14), cap=4_000_000):
    stack = [(a, b)]; n = 0
    while stack:
        xl, xh = stack.pop(); n += 1
        if n > cap: raise RuntimeError(f"{name}: box cap exceeded")
        if test(xl, xh): continue
        if xh - xl < minw: raise RuntimeError(f"{name}: FAIL near x = {float(xl):.15g}")
        mid = (xl + xh) / 2; stack += [(xl, mid), (mid, xh)]
    return n

# ---- N8 --------------------------------------------------------------------------------------------------------
def load_certs():
    C = json.load(open(sys.argv[2]))
    out = []
    for cc in C['certs']:
        out.append((tuple(Fr(v) for v in cc['box']), int(cc['sig']), int(cc['beta']), int(cc['dlt']), tuple(Fr(v) for v in cc['y'])))
    return out

def phi_coeffs(box, sig, beta, dlt, y):
    sl, sh, tl, th_ = (A(v) for v in box)
    y0, y1, y2, y3, y4, y5, y6 = (A(v) for v in y)
    lxs = (A0 + Bp) if sig > 0 else -(A0 - Bp)
    ch = lxs + mu * (astar + d0) - 2 * (mu + theta) * sl + 2 * theta * (m - eps) - Psi
    ts = tl if dlt > 0 else th_
    K0 = (-(A0 + Bp) * es if sig > 0 else (A0 - Bp) * es) + beta * bm * m - mu * d0 * es - mu * q * L * tl * th_ + 2 * (mu + theta) * z * sl
    bound = K0 + y0 + y1 * sh - y2 * sl + y3 * th_ - y4 * tl - y5 * z
    qL = q * L
    # -beta zeta = -beta C R + beta x h - beta m h + beta D h,  R = [h(rx) + qL phi - x h_r - r h]/(qL)
    cf = dict(
        one=y0,
        x=(y1 - y2) + 2 * (mu + theta) * z + beta * Ccov * hr / qL,
        h=-y5 - ch - beta * m + beta * D + beta * Ccov * r / qL,
        ph=(y3 - y4) - y6 * dlt * qL - mu * qL * (tl + th_) + (mu + theta) * ts * qL - beta * Ccov,
        om=y6 * dlt - (mu + theta) * ts,
        xh=arb(beta),
        hr_=-beta * Ccov / qL)
    return cf, bound

def phi_lower(cf, xl, xh):
    X = iv(xl, xh); hv = h_iv(xl, xh); pv = phi_iv(xl, xh)
    rxl, rxh = lo(r * A(xl)), hi(r * A(xh))
    if rxl < 0: rxl = arb(0)
    om = omega_iv(xl, xh)
    if om is None: return arb(-1)
    val = cf['one'] + cf['x'] * X + cf['h'] * hv + cf['ph'] * pv + cf['om'] * om + cf['hr_'] * h_arbiv(rxl, rxh)
    if cf['xh'] != 0:
        xhv = (A(xl) * lo(hv)).union(A(xh) * hi(hv))     # x h(x) on [xl, xh]: x >= 0, h >= 0
        val = val + cf['xh'] * xhv
    return lo(val)

def phi_upper_pt(cf, x):
    """Upper end of an enclosure of Phi at the exact point 0 < x < 1."""
    X_ = A(x); hv = h_pt(X_); pv = phi_pt(X_)
    om = (X_ * X_ - 2 * X_ * g_pt(X_) + g_pt(X_ * X_)) / pv
    val = cf['one'] + cf['x'] * X_ + cf['h'] * hv + cf['ph'] * pv + cf['om'] * om + cf['hr_'] * h_pt(r * X_) + cf['xh'] * X_ * hv
    return hi(val)

def coverage(certs):
    smin_ok = None
    boxes = sorted(set(b for b, *_ in certs))
    by = {}
    for b, sig, beta, dlt, y in certs: by.setdefault(b, set()).add((sig, beta, dlt))
    full = {(s_, b_, d_) for s_ in (1, -1) for b_ in (0, 1) for d_ in (1, -1)}
    assert all(v == full for v in by.values()), "N8 (b): some box lacks a branch"
    S0 = min(b[0] for b in boxes); S1 = max(b[1] for b in boxes); T0 = min(b[2] for b in boxes); T1 = max(b[3] for b in boxes)
    assert A(S0) <= m - eps, "N8 (a): boxes start above m - eps"
    assert S1 == 1 and T0 == 0 and T1 == 1, "N8 (a): domain edges"
    assert all(b[0] < b[1] and b[2] < b[3] for b in boxes)
    area = sum((b[1] - b[0]) * (b[3] - b[2]) for b in boxes)
    assert area == (S1 - S0) * (T1 - T0), f"N8 (a): area {float(area)} != {float((S1 - S0) * (T1 - T0))}"
    # pairwise disjoint interiors: sweep over s
    bs = sorted(boxes)
    active = []
    for b in bs:
        active = [a for a in active if a[1] > b[0]]
        for a in active:
            assert not (a[2] < b[3] and b[2] < a[3]), f"N8 (a): overlap {a} {b}"
        active.append(b)
    return len(boxes), float(S0)

def N8(i0=0, i1=None, step=1):
    certs = load_certs()
    nb, s0 = coverage(certs)
    tot = 0; worst = None; t1 = time.time()
    i1 = len(certs) if i1 is None else min(i1, len(certs))
    for i, (box, sig, beta, dlt, y) in enumerate(certs):
        if not (i0 <= i < i1 and (i - i0) % step == 0): continue
        assert all(v >= 0 for v in y[1:]), f"N8 (c): negative multiplier in cert {i}"
        cf, bound = phi_coeffs(box, sig, beta, dlt, y)
        assert hi(bound) <= 0, f"N8 (c): scalar bound {bound.str(10)} > 0 in cert {i} box {[float(v) for v in box]} branch {(sig, beta, dlt)}"
        if worst is None or hi(bound) > worst: worst = hi(bound)
        def test(xl, xh, cf=cf, i=i):
            if phi_lower(cf, xl, xh) > 0: return True
            md = (xl + xh) / 2; up_ = phi_upper_pt(cf, md)        # rigorous value at a point: negative upper bound => located failure
            if up_ is not None and up_ < 0: raise RuntimeError(f"N8[{i}]: Phi({float(md)!r}) <= {up_.str(6)} < 0 (located)")
            return False
        tot += bisect1d(f'N8[{i}] box {[float(v) for v in box]} branch {(sig, beta, dlt)}', test)
        if i % 500 == 0: print(f"  N8 progress: {i}/{len(certs)} certificates, {tot} intervals, {time.time()-t1:.0f}s", flush=True)
    return f"certificates [{i0}, {i1}) step {step} of {len(certs)}: {nb} boxes, {len(certs)} branches, {tot} intervals; s from {s0:.17g}; worst scalar bound {worst.str(6)}"

# ---- N2, N4, N5 (T side and scalar), unchanged from certA_v2.py ------------------------------------------------
def N2():
    tot = 0
    for k, (a_, b_, c_, d_) in enumerate(MINS):
        def test(xl, xh, a_=a_, b_=b_, c_=c_, d_=d_):
            hiv = h_iv(xl, xh); ph = phi_iv(xl, xh)
            lhs_lo = (A(xl) * lo(hiv)).sqrt() if lo(hiv) > 0 else arb(0)
            rhs = A(a_) * ph + A(b_) * hiv + A(c_) * iv(xl, xh) + A(d_)
            return lo(lhs_lo) > hi(rhs) or hi(rhs) < 0
        tot += bisect1d(f'N2[{k}]', test, minw=Fr(1, 10**12), cap=2_000_000)
    return tot

SMIN = Fr(lo(m - eps).str(40, radius=False)) - Fr(1, 10**35)
assert A(SMIN) <= m - eps

def N4(cap=30_000_000):
    Pm = mu * (2 * (m - eps) - 1) - m - Gamma0 + Psi
    assert theta - arb(25) / 2 * mu * q > 0, "N4 analytic: theta >= 12.5 mu q"
    assert Pm > 0 and A(E1) * arb(98) / 25 * mu * q - Pm < 0, "N4 analytic: e1 <= Pm/(3.92 mu q)"
    dom = [(E1, Z), (Fr(0), Fr(1)), (SMIN, Fr(1))]
    wts = [Fr(4), Fr(2), Fr(80)]
    stack = [dom]; n = 0
    rL = L.sqrt()
    while stack:
        B = stack.pop(); n += 1
        if n > cap: raise RuntimeError("N4 box cap exceeded")
        e, t, s = (iv(a_, b_) for a_, b_ in B)
        if lo(e - arb(4) / 5 * t - arb(27) / 400) > 0: continue
        if lo(e - arb(6) / 5 * t - arb(21) / 10000) > 0: continue
        if lo(e - h_iv(B[2][0], B[2][1])) > 0: continue
        U0 = amax(arb(809) / 500 * s * e, 2 * s * e - q * L * sq(t))
        g_lo = amax(amax(U0 + q * L * sq(t) - 2 * s * e, 2 * kE * t * sq(e - hr * t)),
                    amax(sq(t) / Db * pos(s - e / p - c * t), arb(4) / 25 * sq(pos(rL * t - arb(7) / 5 * e))))
        sig = arb(0)
        for (a_, b_, c_, d_) in MINS:
            sig = amax(sig, A(a_) * t + A(b_) * e + A(c_) * s + A(d_))
        val = (Gamma0 + m + mu - Psi) * e - sq(sig) - mu * U0 - theta * (g_lo + 2 * (s - m + eps) * e)
        if hi(val) <= 0: continue
        k = max(range(3), key=lambda i: (B[i][1] - B[i][0]) * wts[i])
        if (B[k][1] - B[k][0]) < Fr(1, 10**13):
            raise RuntimeError(f"N4 FAIL at box {[(float(a_), float(b_)) for a_, b_ in B]} upper {hi(val)}")
        mid = (B[k][0] + B[k][1]) / 2
        B1 = list(B); B2 = list(B); B1[k] = (B[k][0], mid); B2[k] = (mid, B[k][1])
        stack += [B1, B2]
    return n

def N5():
    v = Gamma0 - Psi - 2 * eps * theta
    assert v > 0, f"N5 FAIL {v}"
    return v

if __name__ == '__main__':
    which = [a for a in sys.argv[3:] if not a.startswith('--')] or ['N5', 'N8', 'N2', 'N4']
    print(f"Program A r16 (Arb, prec {ctx.prec}); params {sys.argv[1]}; certificates {sys.argv[2]}")
    print(f"  eps={P['eps']} z={P['z']} a0={P['a0']} mu={P['mu']} theta={P['theta']} Psi={P['Psi']}")
    print(f"r in [{float(rl):.17f}, {float(rh):.17f}], m = {m.str(20)}, c* + eps = {(1 - m + eps).str(20)}")
    print(f"eta = {eta.str(12)} W = {W.str(12)} A0 = {A0.str(12)} B' = {Bp.str(12)} Gamma0 = {Gamma0.str(12)}")
    for w in which:
        t1 = time.time()
        try:
            out = N8(*map(int, w.split(':')[1:])) if w.startswith('N8:') else globals()[w]()
            print(f"{w}: PASS ({out if not isinstance(out, arb) else out.str(12)}) [{time.time()-t1:.1f}s]", flush=True)
        except (AssertionError, RuntimeError) as ex:
            print(f"{w}: FAIL: {ex} [{time.time()-t1:.1f}s]", flush=True)
