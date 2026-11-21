# Round 16 (FLOAT, untrusted): shared helpers. Imports the round-13 float library (gateA) and the round-15 relaxation.
import sys, os, json, numpy as np
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); R13 = os.path.join(HERE, '..', 'r13')
sys.path.insert(0, R13)
_argv = sys.argv; sys.argv = sys.argv[:1]
from gateA import *            # h, phi, F, R, vfun, bfun, Cfg, constants
sys.argv = _argv
def load_cuts():
    c5 = [np.append(np.array([float(Fr(v)) for v in row]), 0.0) for row in json.load(open(os.path.join(R13, 'r14_cuts_rat.json')))]
    c6 = [np.array([float(Fr(v)) for v in row]) for row in json.load(open(os.path.join(R13, 'r15_cuts6_rat.json')))]
    return c5 + c6
PAIRS = [(0.22, 0.0), (0.0, 0.05), (0.15, 0.0255)]; RMAX = 431 / 2000
def relax_terms(S, E, BB, RB, cfg, theta, cuts, pairs=PAIRS, Wext=None):
    """Lambda_G pieces of the certified round-15 relaxation at moment points (arrays)."""
    T = (S - E / p - BB) / c
    ok = (T > 0) & (T <= 1) & (E <= 0.8 * T + 27 / 400) & (E <= h(S))
    vb = E - hr * T; Wlo = vb * vb
    for a in cuts:
        lin = a[0] + a[1] * S + a[2] * E + a[3] * T + a[4] * RB
        if a[5] > 1e-12: Wlo = np.maximum(Wlo, -lin / a[5])
        else: ok &= (lin >= 0)
    if Wext is not None: Wlo = np.maximum(Wlo, Wext)
    x = E - es
    EF = np.max([2 * T * (a_ * Wlo + k_ * RB) for a_, k_ in pairs], axis=0)
    Jp = np.maximum(0.0, q * BB * (2 * T / 5 - 1 / (25 * L)) - 11 * q / 25 * RB)
    lx = (cfg.A0 + cfg.Bp) * np.maximum(x, 0) + (cfg.A0 - cfg.Bp) * np.maximum(-x, 0)
    lb = np.maximum(0.0, bm * BB + (1 + cfg.C) * RB + bm * (m - S))
    return dict(T=T, ok=ok, W=Wlo, EF=EF, Jp=Jp, lx=lx, lb=lb, x=x)
def lam_from(S, E, cfg, theta, EF, Jp, lx, lb, T, x):
    U = EF - q * L * T * T + 2 * S * E
    beta = EF + Jp + 2 * (S - m + cfg.eps) * E
    return (lx + lb + cfg.mu * (astar * E + d0 * x - U) - theta * beta) / E
