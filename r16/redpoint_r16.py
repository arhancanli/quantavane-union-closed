# Round 16 point control: at the law mu* = (1 - pi) delta_0 + pi delta_y (y = 0.650936409890, pi just above (m - eps)/y, the float maximiser
# of the LP relaxation at the r16 parameters), evaluate N(mu*) - Psi e(mu*) with the program's OWN arithmetic (A: Arb via certA_r16.py's
# preamble; B: mpmath.iv via certB_r16.py's preamble). N8 asserts N(mu) - Psi e(mu) <= 0 for every law with s >= m - eps, e >= z, so a
# strictly positive value for a red parameter file proves that NO certificate can pass N8 there.   Usage: redpoint_r16.py A|B params.json
import sys, os
from fractions import Fraction as Fr
prog, pfile = sys.argv[1], sys.argv[2]
sys.argv = [f'cert{prog}_r16.py', pfile, 'unused.json']
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), f'cert{prog}_r16.py')).read().split("if __name__ == '__main__':")[0]
exec(src)
Y = Fr(650936409890, 10**12)
if prog == 'A':
    yy = A(Y); PI0 = (m - eps) / yy
    PI = Fr(PI0.upper().str(30, radius=False)) + Fr(1, 10**12); pi = A(PI)
    hy = h_pt(yy); py_ = phi_pt(yy)
    gy = g_pt(yy); num = yy * yy - 2 * yy * gy + g_pt(yy * yy); om = num / py_
    Ry = (h_pt(r * yy) + q * L * py_ - yy * hr - r * hy) / (q * L)
    zeta = Ccov * Ry - (yy - m) * hy - D * hy
    s, e, t = pi * yy, pi * hy, pi * py_; Dm = pi * (q * L * py_ - om); Zt = pi * zeta
    x_ = e - es
    lx = (A0 + Bp) * pos(x_) + (A0 - Bp) * pos(-x_)
    N = lx + pos(Zt + bm * m) + mu * (astar * e + d0 * x_) + mu * q * L * t * t - 2 * mu * s * e - 2 * theta * (s - m + eps) * e - (mu + theta) * t * Dm
    val = N - Psi * e
    assert lo(s - (m - eps)) >= 0 and lo(e - z) > 0, "law not admissible"
    print(f"A point control: Psi = {P['Psi']}, s - (m - eps) = {(s - m + eps).str(5)}, e = {e.str(8)}, N - Psi e = {val.str(10)} -> "
          f"{'POSITIVE: no certificate can pass N8 (red control FAILS as required)' if lo(val) > 0 else 'not positive'}")
else:
    yy = iv.mpf(Y.numerator) / Y.denominator; PI0 = (M_ - EPS_) / yy
    PI = Fr(str(mpmath.mpf(PI0.b))) + Fr(1, 10**12); pi = iv.mpf(PI.numerator) / PI.denominator
    hy = ent_iv(yy); Iy = yy * yy * (1 + TAU_ * (1 - yy) ** 2); py_ = iv.sqrt(ent_iv(Iy) / L_)
    gfun = lambda u: u + (1 - u) * iv.log(1 - u)
    om = (yy * yy - 2 * yy * gfun(yy) + gfun(yy * yy)) / py_
    Ry = (ent_iv(R_ * yy) + Q_ * L_ * py_ - yy * HR_ - R_ * hy) / (Q_ * L_)
    zeta = CC_ * Ry - (yy - M_) * hy - D_ * hy
    s, e, t = pi * yy, pi * hy, pi * py_; Dm = pi * (Q_ * L_ * py_ - om); Zt = pi * zeta
    x_ = e - ES_
    posi = lambda v: v if v.a > 0 else (iv.mpf(0) if v.b < 0 else iv.mpf([0, v.b]))
    lx = (AA_ + BP_) * posi(x_) + (AA_ - BP_) * posi(-x_)
    N = lx + posi(Zt + BM_ * M_) + MU_ * (AST_ * e + D0_ * x_) + MU_ * Q_ * L_ * t * t - 2 * MU_ * s * e - 2 * TH_ * (s - M_ + EPS_) * e - (MU_ + TH_) * t * Dm
    val = N - PSI_ * e
    assert (s - (M_ - EPS_)).a >= 0 and (e - mpq(Zf)).a > 0, "law not admissible"
    print(f"B point control: Psi = {Pj['Psi']}, N - Psi e in {iv.nstr(val, 12)} -> "
          f"{'POSITIVE: no certificate can pass N8 (red control FAILS as required)' if val.a > 0 else 'not positive'}")
