# Round 16: certificate GENERATOR (float, untrusted) for N8, the LP-dual form of (P_G) with the omega bound (Lemma 6.6).
# For each box [s_lo,s_hi] x [t_lo,t_hi] and branch (sig, beta, dlt) it solves the dual LP on a grid and writes rational multipliers
# y = (y0..y6). The checkers (Programs A and B) recompute everything else from the parameters and prove Phi >= 0 on [0,1] and the
# scalar bound <= 0 rigorously.   Usage: gen_cert.py params.json out.json [delta_grid]
#   psi(x) = c_h h + beta zeta + mu qL (t_lo + t_hi) phi - 2 (mu+th) z x - (mu+th) t_* (qL phi - omega)
#   c_h    = lx_sig + mu (a* + d0) - 2 (mu+th) s_lo + 2 th (m - eps) - Psi,  lx_+ = A0 + B', lx_- = -(A0 - B')
#   K0     = (sig=+: -(A0+B') e*; sig=-: (A0-B') e*) + beta b_m m - mu d0 e* - mu qL t_lo t_hi + 2 (mu+th) z s_lo
#   t_*    = t_lo (dlt = +, D >= 0) or t_hi (dlt = -, D <= 0);  D = E(qL phi - omega)
#   Phi(x) = y0 + (y1 - y2) x + (y3 - y4) phi - y5 h - y6 dlt (qL phi - omega) - psi(x)  >= 0 on [0,1]
#   bound  = K0 + y0 + y1 s_hi - y2 s_lo + y3 t_hi - y4 t_lo - y5 z  <= 0
import sys, json, time
from fractions import Fraction as Fr
from lib16 import *
from scipy.optimize import linprog
from cs_test import omega
P = json.load(open(sys.argv[1])); OUT = sys.argv[2]; DG = float(sys.argv[3]) if len(sys.argv) > 3 else 2e-5
eps, z, a0, mu_, th, Psi = (float(Fr(P[k])) for k in ('eps', 'z', 'a0', 'mu', 'theta', 'Psi'))
cfg = Cfg(eps=eps, mu=mu_, a0=a0, z=z)
xg0 = np.unique(np.concatenate([np.linspace(0, 1, 4001), np.logspace(-14, -2, 200), 1 - np.logspace(-14, -2, 200), np.linspace(0.5, 0.8, 6001)]))
xf = np.unique(np.concatenate([np.linspace(0, 1, 400001), np.logspace(-15, -2, 2000), 1 - np.logspace(-15, -2, 2000)]))   # fine check grid
def basis(xx):
    return dict(one=np.ones_like(xx), x=xx, h=h(xx), ph=phi(xx), om=omega(xx), zeta=cfg.C * R(xx) - (xx - m) * h(xx) - D * h(xx))
FX0, FXF = basis(xg0), basis(xf)
YMAX = 1e3
def branch_lp(sl, sh, tl, thi, sig, beta, dlt):
    ch = (cfg.A0 + cfg.Bp if sig > 0 else -(cfg.A0 - cfg.Bp)) + mu_ * (astar + d0) - 2 * (mu_ + th) * sl + 2 * th * (m - eps) - Psi
    ts = tl if dlt > 0 else thi
    K0 = (-(cfg.A0 + cfg.Bp) * es if sig > 0 else (cfg.A0 - cfg.Bp) * es) + beta * bm * m - mu_ * d0 * es - mu_ * q * L * tl * thi + 2 * (mu_ + th) * z * sl
    cobj = np.array([1.0, sh, -sl, thi, -tl, -z, 0.0])
    def parts(fx):
        psi = ch * fx['h'] + beta * fx['zeta'] + mu_ * q * L * (tl + thi) * fx['ph'] - 2 * (mu_ + th) * z * fx['x'] - (mu_ + th) * ts * (q * L * fx['ph'] - fx['om'])
        Dx = q * L * fx['ph'] - fx['om']
        M = np.stack([fx['one'], fx['x'], -fx['x'], fx['ph'], -fx['ph'], -fx['h'], -dlt * Dx], axis=1)   # Phi = M y - psi
        return M, psi
    M0, psi0 = parts(FX0); MF, psiF = parts(FXF)
    extra_idx = np.array([], dtype=int); dg = DG
    for it in range(8):
        Mg = np.vstack([M0, MF[extra_idx]]); pg = np.concatenate([psi0, psiF[extra_idx]])
        res = linprog(cobj, A_ub=-Mg, b_ub=-(pg + dg), bounds=[(-YMAX, YMAX)] + [(0, YMAX)] * 6, method='highs')
        if res.status != 0: return None, np.inf
        bd = K0 + res.fun
        if it == 0 and bd < -20 * DG:          # easy branch: re-solve with a larger 1-D margin (cheaper checks later)
            dg = min(-bd / 4, 1e-2); continue
        phiF = MF @ res.x - psiF
        bad = np.where(phiF < dg / 2)[0]
        if len(bad) == 0: return res.x, bd
        extra_idx = np.unique(np.concatenate([extra_idx, bad[np.argsort(phiF[bad])[:200]]]))
    return res.x, np.inf                        # not settled: the box will be split
def cert_box(sl, sh, tl, thi):
    out = []; worst = -np.inf
    for sig in (1, -1):
        for beta in (0, 1):
            for dlt in (1, -1):
                y, bd = branch_lp(sl, sh, tl, thi, sig, beta, dlt)
                worst = max(worst, bd); out.append((sig, beta, dlt, y, bd))
    return worst, out
if __name__ == '__main__':
    SMIN = m - eps - 1e-12
    MARG = float(P.get('cert_margin', '1e-6'))
    # initial s-levels (geometric from SMIN) and t-levels (uniform), adaptive split until every branch bound <= -MARG
    a = float(P.get('s_first', '4e-6')); sl = [SMIN]
    while sl[-1] + a < 1: sl.append(sl[-1] + a); a *= 2
    sl.append(1.0)
    tl = list(np.linspace(0, 1, int(P.get('t_boxes', '40')) + 1))
    queue = [(sl[i], sl[i + 1], tl[j], tl[j + 1]) for i in range(len(sl) - 1) for j in range(len(tl) - 1)]
    done = []; t1 = time.time(); nlp = 0
    while queue:
        B = queue.pop(); w, out = cert_box(*B); nlp += 8
        if w <= -MARG: done.append((B, out)); continue
        s0, s1, t0_, t1_ = B
        if (s1 - s0) * 40 > (t1_ - t0_):     # split the relatively wider side (s weighted 40x)
            mid = (s0 + s1) / 2; queue += [(s0, mid, t0_, t1_), (mid, s1, t0_, t1_)]
        else:
            mid = (t0_ + t1_) / 2; queue += [(s0, s1, t0_, mid), (s0, s1, mid, t1_)]
        if min(s1 - s0, t1_ - t0_) < 1e-9: raise SystemExit(f"cannot certify box {B}: worst {w}")
    print(f"{len(done)} boxes, {nlp} LPs, {time.time()-t1:.0f}s; worst bound {max(max(o[4] for o in out) for B, out in done):.3e}", flush=True)
    # rationalise: box ends to exact binary fractions, multipliers to 15 significant digits
    def R_(v): return str(Fr(float(v)).limit_denominator(10**15)) if abs(v) > 0 else "0"
    certs = []
    for (s0, s1, t0_, t1_), out in done:
        for sig, beta, dlt, y, bd in out:
            certs.append(dict(box=[str(Fr(s0)), str(Fr(s1)), str(Fr(t0_)), str(Fr(t1_))], sig=sig, beta=beta, dlt=dlt,
                              y=[R_(v) for v in y], float_bound=bd))
    json.dump(dict(params=P, smin_note="first box starts at float(m - eps - 1e-12); checkers verify s_lo <= m - eps and coverage",
                   certs=certs), open(OUT, 'w'))
    print(f"wrote {len(certs)} certificates to {OUT}")
