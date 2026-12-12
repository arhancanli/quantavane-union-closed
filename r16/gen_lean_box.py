# D2 desk step 10, 12 Dec 2026: Lean box layer part 2 = N8 (d) (Phi_b >= 0 on [0,1] for all 5480 branches) and N2
# (sqrt(x h) >= a phi + b h + c x + d on [0,1], 8 minorants), core Lean (no Mathlib), kernel `decide +kernel` on rational data.
# Design (D2_STATE step 5 plan, refined):
#  * every inequality is a LINEAR FORM  sum_j cf_j f_j(x) >= 0 on [0,1] over 8 functions
#      f = (1, x, h, phi, omega, x h, h(r x), sqrt(x h)), all >= 0 on [0,1];
#  * ONE shared dyadic ENCLOSURE TREE (root [0,1], children = halves). A node may carry a CONSTANT enclosure
#    (lo <= f_j <= hi on the node) and/or a CENTRED enclosure (f_j(c) in [lo,hi] at the midpoint c, and on the node
#    f_j(x) = f_j(c) + s (x - c) with s in [dl, dh] (mean value form)). The tree is computed ONCE by Arb (Program A's
#    monotone enclosures for the constant kind; Arb ball evaluation of f_j' for slopes). Its validity is the one
#    hypothesis of the soundness file (outside Lean, stated plainly), like the constant enclosures of the scalar layer.
#  * each form carries a SHAPE (binary split tree); the kernel walks shape and table together (no list lookups) and at
#    each leaf checks, in exact rationals, constant:  cl_1 + lt(cl_x,a,b) + sum lt(cl_j,lo_j,hi_j) >= 0, or
#    centred: Phi_lo(c) - (w/2) max(Ph, -Pl) >= 0 with [Pl,Ph] = sum of interval products [cl_j,ch_j] x [dl_j,dh_j].
#    lt(c,lo,hi) = c lo if c >= 0 else c hi (valid since f >= lo >= 0 and cf >= cl).
#  * N8 coefficients are computed IN LEAN from the branch data (sig, beta, dlt, y, s_lo, t_lo, t_hi) and rational outward
#    enclosures of six constants K1..K5 (Arb 160 bits, radius 1e-30); N2 coefficients are exact rationals.
# Usage: python -I gen_lean_box.py params.json cert.json TAG [--limit N] [--chunk B] [--emit]
import sys, os, math, json, time
from fractions import Fraction as Fr
D = os.path.dirname(os.path.abspath(__file__))
args = [a for a in sys.argv[1:] if not a.startswith('--')]
opt = {a.split('=')[0]: (a.split('=')[1] if '=' in a else '1') for a in sys.argv[1:] if a.startswith('--')}
params, certf, TAG = args[0], args[1], args[2]
LIMIT = int(opt.get('--limit', '0')); CHUNK = int(opt.get('--chunk', '600')); EMIT = '--emit' in opt
src = open(os.path.join(D, 'certA_r16.py')).read().split('# ---- N2, N4, N5')[0]
G = {'__name__': 'genbox'}; sys.argv = ['certA_r16.py', params, certf]
exec(compile(src, 'certA_r16.py(head)', 'exec'), G)
from flint import arb
A, lo, hi, iv = G['A'], G['lo'], G['hi'], G['iv']
h_pt, phi_pt, g_pt, h_iv, phi_iv, omega_iv, h_arbiv = (G[k] for k in ('h_pt', 'phi_pt', 'g_pt', 'h_iv', 'phi_iv', 'omega_iv', 'h_arbiv'))
r, tau, L, m, q, hr, Dd, A0, Bp, astar, d0, Ccov = (G[k] for k in ('r', 'tau', 'L', 'm', 'q', 'hr', 'D', 'A0', 'Bp', 'astar', 'd0', 'Ccov'))
EPS, Z, MU, TH, PSI, MINS = G['EPS'], G['Z'], G['MU'], G['TH'], G['PSI'], G['MINS']
def exact(a):
    mnt, e = a.man_exp(); mnt, e = int(mnt), int(e); return Fr(mnt) * (Fr(2) ** e if e >= 0 else Fr(1, 2 ** (-e)))
SC = 10 ** 30; DEN = 10 ** 24
def lo_r(a): return Fr(math.floor(exact(a.lower()) * SC), SC)
def hi_r(a): return Fr(math.ceil(exact(a.upper()) * SC), SC)
def fin(a): return math.isfinite(float(a.mid())) and math.isfinite(float(a.rad()))
def lo_n(a): return math.floor(exact(a.lower()) * DEN)
def hi_n(a): return math.ceil(exact(a.upper()) * DEN)
qL = q * L; CC = Fr(13, 25)
assert abs(float((Ccov - arb(13) / 25).mid())) == 0
KA = dict(K1=Ccov * hr / qL, K2P=-(A0 + Bp) - A(MU) * (astar + d0) - 2 * A(TH) * m, K2M=(A0 - Bp) - A(MU) * (astar + d0) - 2 * A(TH) * m,
          K3=-m + Dd + Ccov * r / qL, K4=qL, K5=-Ccov / qL)
K = {k: (lo_r(v), hi_r(v)) for k, v in KA.items()}
# ---------------- forms ----------------
def ltf(c, l, h): return c * l if c >= 0 else c * h
def cfN8(sp, be, dl, y, sl, tl, th):
    y0, y1, y2, y3, y4, y5, y6 = y; bb = 1 if be else 0; y6d = y6 if dl else -y6; ts = tl if dl else th
    bx = y1 - y2 + 2 * (MU + TH) * Z
    bh = -y5 + 2 * (MU + TH) * sl + 2 * TH * EPS + PSI
    k2 = K['K2P'] if sp else K['K2M']
    c4 = -y6d - MU * (tl + th) + (MU + TH) * ts
    bp = y3 - y4 - (CC if be else 0)
    cl = [y0, bx + (K['K1'][0] if be else 0), bh + k2[0] + (K['K3'][0] if be else 0), bp + ltf(c4, K['K4'][0], K['K4'][1]),
          y6d - (MU + TH) * ts, Fr(bb), K['K5'][0] if be else Fr(0), Fr(0)]
    ch = [y0, bx + (K['K1'][1] if be else 0), bh + k2[1] + (K['K3'][1] if be else 0), bp + (c4 * K['K4'][1] if c4 >= 0 else c4 * K['K4'][0]),
          y6d - (MU + TH) * ts, Fr(bb), K['K5'][1] if be else Fr(0), Fr(0)]
    return cl, ch
def cfN2(a_, b_, c_, d_):
    v = [-d_, -c_, -b_, -a_, Fr(0), Fr(0), Fr(0), Fr(1)]; return v, list(v)
certs = G['load_certs']()
forms = []   # (kind, data, cl, ch)
for (box, sig, beta, dlt, y) in certs:
    sl, sh, tl, th = box; sp, be, dl = sig > 0, beta == 1, dlt > 0
    cl, ch = cfN8(sp, be, dl, y, sl, tl, th)
    cfa, _ = G['phi_coeffs'](box, sig, beta, dlt, y)        # cross-check against Program A's own coefficients
    for j, k_ in enumerate(('one', 'x', 'h', 'ph', 'om', 'xh', 'hr_')):
        assert cl[j] <= ch[j] and A(cl[j]) - 1e-25 <= cfa[k_].mid() <= A(ch[j]) + 1e-25, (j, float(cl[j]), cfa[k_].str(20))
    forms.append(('N8', (sp, be, dl, y, sl, tl, th), cl, ch))
if LIMIT: forms = forms[:LIMIT]
n8n = len(forms)
for mn in MINS: cl, ch = cfN2(*mn); forms.append(('N2', mn, cl, ch))
print(f"START forms N8 {n8n} N2 {len(forms) - n8n}; K = {{{', '.join(f'{k}: {float(v[0]):.12g}' for k, v in K.items())}}}", flush=True)
# ---------------- enclosure tree (memoised by dyadic node) ----------------
CE, DE = {}, {}
def const_enc(a, b):
    if (a, b) in CE: return CE[(a, b)]
    e = None
    try:
        hv = h_iv(a, b); pv = phi_iv(a, b); om = omega_iv(a, b)
        if om is not None:
            rxl = lo(r * A(a)); rxl = arb(0) if rxl < 0 else rxl
            hrv = h_arbiv(rxl, hi(r * A(b)))
            xl_, xh_ = A(a) * lo(hv), A(b) * hi(hv)
            sql = (A(a) * lo(hv)).sqrt() if lo(hv) > 0 else arb(0); sqh = (A(b) * hi(hv)).sqrt()
            vals = [(hv, hv), (pv, pv), (om, om), (xl_, xh_), (hrv, hrv), (sql, sqh)]
            if all(fin(u) and fin(w) for u, w in vals):
                # all six functions are >= 0 on [0,1] (h, phi = sqrt(h(I)/L), omega = num/phi with num >= 0, x h, h(rx),
                # sqrt(x h)), so a negative Arb lower end (ball rounding around 0) is replaced by 0: still a valid enclosure.
                e = [[max(0, lo_n(u)), hi_n(w)] for u, w in vals]
    except Exception: e = None
    CE[(a, b)] = e; return e
def g_d(u): return -(1 - u).log()
def cent_enc(a, b):
    if (a, b) in DE: return DE[(a, b)]
    e = None
    if a > 0 and b < 1:
        try:
            c = A((a + b) / 2); X = iv(a, b)
            hc = h_pt(c); pc = phi_pt(c); numc = c * c - 2 * c * g_pt(c) + g_pt(c * c)
            cv = [hc, pc, numc / pc, c * hc, h_pt(r * c), (c * hc).sqrt()]
            hX = -X * X.log() - (1 - X) * (1 - X).log(); hdX = ((1 - X) / X).log()
            I = X * X * (1 + tau * (1 - X) ** 2); Id = 2 * X * (1 + tau * (1 - X) ** 2) - 2 * tau * X * X * (1 - X)
            pX = phi_iv(a, b); pdX = ((1 - I) / I).log() * Id / (2 * L * pX)
            nX = X * X - 2 * X * g_pt(X) + g_pt(X * X); ndX = 2 * X - 2 * g_pt(X) - 2 * X * g_d(X) + 2 * X * g_d(X * X)
            odX = (ndX * pX - nX * pdX) / (pX * pX)
            rX = r * X; hrdX = r * ((1 - rX) / rX).log()
            sX = (X * hX).sqrt(); sdX = (hX + X * hdX) / (2 * sX)
            dv = [hdX, pdX, odX, hX + X * hdX, hrdX, sdX]
            if all(fin(u) for u in cv + dv) and all(lo(u) >= 0 for u in cv):
                e = ([[max(0, lo_n(u)), hi_n(u)] for u in cv], [[lo_n(u), hi_n(u)] for u in dv])
        except Exception: e = None
    DE[(a, b)] = e; return e
# ---------------- exact leaf checks (mirror of the Lean core functions) ----------------
def V(n): return Fr(n, DEN)
def mn(x, y): return x if x <= y else y
def mx(x, y): return y if x <= y else x
def const_ok(cl, ch, a, b, e):
    if e is None or a < 0: return False
    s = cl[0] + ltf(cl[1], a, b)
    for j in range(6): s += ltf(cl[j + 2], V(e[j][0]), V(e[j][1]))
    return s >= 0
def cent_ok(cl, ch, a, b, e):
    if e is None: return False
    cv, dv = e; c = (a + b) / 2; w = b - a
    s = cl[0] + ltf(cl[1], c, c)
    for j in range(6): s += ltf(cl[j + 2], V(cv[j][0]), V(cv[j][1]))
    pl, ph = cl[1], ch[1]
    for j in range(6):
        u, v_ = V(dv[j][0]), V(dv[j][1]); p = (cl[j + 2] * u, cl[j + 2] * v_, ch[j + 2] * u, ch[j + 2] * v_)
        pl += mn(mn(p[0], p[1]), mn(p[2], p[3])); ph += mx(mx(p[0], p[1]), mx(p[2], p[3]))
    return s - (w / 2) * mx(ph, -pl) >= 0
USED = {}     # path -> set of kinds used
def shape(cl, ch, a, b, path, depth):
    if cent_ok(cl, ch, a, b, cent_enc(a, b)): USED.setdefault(path, set()).add('d'); return 't', 1
    if const_ok(cl, ch, a, b, const_enc(a, b)): USED.setdefault(path, set()).add('c'); return 't', 1
    if depth >= 46: raise RuntimeError(f"FAIL near x = {float(a):.15g} (depth {depth})")
    USED.setdefault(path, set()); mid = (a + b) / 2
    l, nl = shape(cl, ch, a, mid, path + '0', depth + 1); r_, nr = shape(cl, ch, mid, b, path + '1', depth + 1)
    return ('s', l, r_), nl + nr
t0 = time.time(); shapes = []; leaves = 0; maxleaf = 0
for i, (kind, dat, cl, ch) in enumerate(forms):
    s_, n_ = shape(cl, ch, Fr(0), Fr(1), '', 0); shapes.append(s_); leaves += n_; maxleaf = max(maxleaf, n_)
    if i % 500 == 0: print(f"  form {i}/{len(forms)} leaves {leaves} nodes {len(USED)} {time.time() - t0:.0f}s", flush=True)
nd = sum(1 for p in USED if 'd' in USED[p]); nc = sum(1 for p in USED if 'c' in USED[p])
print(f"RESULT precheck PASS forms {len(forms)} leaves {leaves} (max per form {maxleaf}) table nodes {len(USED)} (centred {nd}, const {nc}) {time.time() - t0:.0f}s", flush=True)
def walk(cl, ch, s_, a, b, path):      # mirror of Lean chk with the stored table kinds
    if s_ == 't':
        k = USED.get(path, set())
        return (('d' in k and cent_ok(cl, ch, a, b, cent_enc(a, b))) or ('c' in k and const_ok(cl, ch, a, b, const_enc(a, b))))
    mid = (a + b) / 2
    return walk(cl, ch, s_[1], a, mid, path + '0') and walk(cl, ch, s_[2], mid, b, path + '1')
assert all(walk(f[2], f[3], s_, Fr(0), Fr(1), '') for f, s_ in zip(forms, shapes)), "replay"
k_, f_ = 3, forms[3]; rl = [f_[2][0] - 1000000] + f_[2][1:]; rh = [f_[3][0] - 1000000] + f_[3][1:]
red8 = walk(rl, rh, shapes[3], Fr(0), Fr(1), '')
f_ = forms[n8n]; rl = [f_[2][0] - Fr(1, 100)] + f_[2][1:]
red2 = walk(rl, rl, shapes[n8n], Fr(0), Fr(1), '')
print(f"RESULT replay ok; red N8 passes={red8} (must be False); red N2 passes={red2} (must be False)", flush=True)
assert not red8 and not red2
if not EMIT: sys.exit(0)
# ---------------- emit Lean ----------------
OUT = os.path.join(D, 'lean', 'box'); os.makedirs(OUT, exist_ok=True)
def Rq(v):
    v = Fr(v); return f"q ({v.numerator}) {v.denominator}" if v.numerator < 0 else f"q {v.numerator} {v.denominator}"
def I_(n): return f"({n})" if n < 0 else str(n)
B = lambda x: 'true' if x else 'false'
def node_path(p):
    a, w = Fr(0), Fr(1)
    for ch_ in p: w /= 2; a += w if ch_ == '1' else 0
    return a, a + w
def tree_text(p):
    if p not in USED: return '.z'
    a, b = node_path(p); k = USED[p]
    ce = const_enc(a, b) if 'c' in k else None; de = cent_enc(a, b) if 'd' in k else None
    cs = f"(some ⟨{', '.join(I_(x) for pr in ce for x in pr)}⟩)" if ce else 'none'
    ds = f"(some ⟨⟨{', '.join(I_(x) for pr in de[0] for x in pr)}⟩, ⟨{', '.join(I_(x) for pr in de[1] for x in pr)}⟩⟩)" if de else 'none'
    return f"(.n {cs} {ds} {sub(p + '0')} {sub(p + '1')})"
SPLITD = 4; NS = f"UCBox{TAG}"
def sub(p):
    if len(p) == SPLITD and p in USED: return f"tab_{p}"
    return tree_text(p)
def shape_text(s_): return '.t' if s_ == 't' else f"(.s {shape_text(s_[1])} {shape_text(s_[2])})"
hdr = "set_option maxRecDepth 200000\n"
core = f"""/-! Union-closed round 16, {TAG}: Lean box layer part 2, core definitions (no Mathlib). Generated by r16/gen_lean_box.py.
Linear forms sum_j cf_j f_j(x) >= 0 on [0,1], f = (1, x, h, phi, omega, x h, h(r x), sqrt(x h)); a shared dyadic enclosure
tree (constant and centred nodes; numerators over DEN = 10^24); each form walks its own split shape through the tree. -/
{hdr}namespace {NS}
def DEN : Nat := {DEN}
def v (n : Int) : Rat := mkRat n DEN
def q (n : Int) (d : Nat) : Rat := mkRat n d
/-- constant node: lo/hi for h, phi, omega, x h, h(r x), sqrt(x h) (numerators over DEN) -/
structure CE where
  hl : Int
  hh : Int
  pl : Int
  ph : Int
  ol : Int
  oh : Int
  xl : Int
  xh : Int
  rl : Int
  rh : Int
  sl : Int
  sh : Int
/-- centred node: midpoint enclosures (as CE) and slope enclosures for the same six functions -/
structure DE where
  c : CE
  d : CE
inductive T where
  | z : T
  | n : Option CE → Option DE → T → T → T
inductive S where
  | t : S
  | s : S → S → S
/-- lower and upper coefficient bounds for (1, x, h, phi, omega, x h, h(r x), sqrt(x h)) -/
structure CF where
  l : List Rat
  u : List Rat
def lt (c lo hi : Rat) : Rat := if 0 ≤ c then c * lo else c * hi
def mn (x y : Rat) : Rat := if x ≤ y then x else y
def mx (x y : Rat) : Rat := if x ≤ y then y else x
def los (e : CE) : List Rat := [v e.hl, v e.pl, v e.ol, v e.xl, v e.rl, v e.sl]
def his (e : CE) : List Rat := [v e.hh, v e.ph, v e.oh, v e.xh, v e.rh, v e.sh]
def sumLt : List Rat → List Rat → List Rat → Rat
  | c :: cs, l :: ls, h :: hs => lt c l h + sumLt cs ls hs
  | _, _, _ => 0
def mulLo (cl cu dl du : Rat) : Rat := mn (mn (cl * dl) (cl * du)) (mn (cu * dl) (cu * du))
def mulHi (cl cu dl du : Rat) : Rat := mx (mx (cl * dl) (cl * du)) (mx (cu * dl) (cu * du))
def sumLo : List Rat → List Rat → List Rat → List Rat → Rat
  | cl :: cls, cu :: cus, l :: ls, h :: hs => mulLo cl cu l h + sumLo cls cus ls hs
  | _, _, _, _ => 0
def sumHi : List Rat → List Rat → List Rat → List Rat → Rat
  | cl :: cls, cu :: cus, l :: ls, h :: hs => mulHi cl cu l h + sumHi cls cus ls hs
  | _, _, _, _ => 0
def nonneg (e : CE) : Bool := (los e).all fun x => decide (0 ≤ x)
def constOK (f : CF) (a b : Rat) (e : CE) : Bool :=
  match f.l with
  | c1 :: cx :: cs => nonneg e && decide (0 ≤ a) && decide (0 ≤ c1 + lt cx a b + sumLt cs (los e) (his e))
  | _ => false
def centOK (f : CF) (a b : Rat) (e : DE) : Bool :=
  match f.l, f.u with
  | c1 :: cx :: cs, _ :: ux :: us =>
    let c := (a + b) / 2
    let pl := cx + sumLo cs us (los e.d) (his e.d)
    let ph := ux + sumHi cs us (los e.d) (his e.d)
    nonneg e.c && decide (0 ≤ c) && decide (0 ≤ c1 + lt cx c c + sumLt cs (los e.c) (his e.c) - (b - a) / 2 * mx ph (-pl))
  | _, _ => false
def leafOK (f : CF) (a b : Rat) : Option CE → Option DE → Bool
  | ce, some d => centOK f a b d || (match ce with | some e => constOK f a b e | none => false)
  | some e, none => constOK f a b e
  | none, none => false
def chk (f : CF) : S → T → Rat → Rat → Bool
  | .t, .n ce de _ _, a, b => leafOK f a b ce de
  | .s l r, .n _ _ tl tr, a, b => chk f l tl a ((a + b) / 2) && chk f r tr ((a + b) / 2) b
  | _, _, _, _ => false
/-- Program A outward enclosures (Arb 160 bits, radius 1e-30) of K1 = C_cov h_r/(qL), K2P = -(A0+B') - mu(a*+d0) - 2 theta m,
K2M = (A0-B') - mu(a*+d0) - 2 theta m, K3 = -m + D + C_cov r/(qL), K4 = qL, K5 = -C_cov/(qL). -/
{chr(10).join(f"def {k}L : Rat := {Rq(v[0])}{chr(10)}def {k}H : Rat := {Rq(v[1])}" for k, v in K.items())}
def EPS : Rat := {Rq(EPS)}
def MU : Rat := {Rq(MU)}
def TH : Rat := {Rq(TH)}
def ZZ : Rat := {Rq(Z)}
def PSI : Rat := {Rq(PSI)}
def CC : Rat := 13 / 25
/-- an N8 branch: sig > 0, beta = 1, dlt > 0, multipliers y0..y6, s_lo, t_lo, t_hi, and its split shape -/
structure Br where
  sp : Bool
  be : Bool
  dl : Bool
  y : List Rat
  sl : Rat
  tl : Rat
  th : Rat
  sh : S
def ltK (c kl kh : Rat) : Rat := if 0 ≤ c then c * kl else c * kh
def cfN8 (b : Br) : CF :=
  match b.y with
  | [y0, y1, y2, y3, y4, y5, y6] =>
    let y6d := if b.dl then y6 else -y6
    let ts := if b.dl then b.tl else b.th
    let bx := y1 - y2 + 2 * (MU + TH) * ZZ
    let bh := -y5 + 2 * (MU + TH) * b.sl + 2 * TH * EPS + PSI
    let c4 := -y6d - MU * (b.tl + b.th) + (MU + TH) * ts
    let bp := y3 - y4 - (if b.be then CC else 0)
    let om := y6d - (MU + TH) * ts
    ⟨[y0, bx + (if b.be then K1L else 0), bh + (if b.sp then K2PL else K2ML) + (if b.be then K3L else 0), bp + ltK c4 K4L K4H,
      om, if b.be then 1 else 0, if b.be then K5L else 0, 0],
     [y0, bx + (if b.be then K1H else 0), bh + (if b.sp then K2PH else K2MH) + (if b.be then K3H else 0), bp + ltK c4 K4H K4L,
      om, if b.be then 1 else 0, if b.be then K5H else 0, 0]⟩
  | _ => ⟨[], []⟩
/-- an N2 minorant (a, b, c, d): the form sqrt(x h) - a phi - b h - c x - d -/
structure Mn where
  a : Rat
  b : Rat
  c : Rat
  d : Rat
  sh : S
def cfN2 (m : Mn) : CF := ⟨[-m.d, -m.c, -m.b, -m.a, 0, 0, 0, 1], [-m.d, -m.c, -m.b, -m.a, 0, 0, 0, 1]⟩
end {NS}
"""
files = {f"UCBoxCore_{TAG}.lean": core}
subs = sorted(p for p in USED if len(p) == SPLITD)
for p in subs:
    files[f"UCBoxTab_{TAG}_{p}.lean"] = f"import UCBoxCore_{TAG}\n{hdr}namespace {NS}\ndef tab_{p} : T :=\n  {tree_text(p)}\nend {NS}\n"
files[f"UCBoxTable_{TAG}.lean"] = ("".join(f"import UCBoxTab_{TAG}_{p}\n" for p in subs) + (f"import UCBoxCore_{TAG}\n" if not subs else '')
    + f"{hdr}namespace {NS}\n/-- the shared enclosure tree (root = [0,1]) -/\ndef table : T :=\n  {tree_text('')}\nend {NS}\n")
def br_text(i, red=False):
    _, (sp, be, dl, y, sl, tl, th), _, _ = forms[i]; yy = list(y)
    if red: yy[0] = yy[0] - 1000000
    return f"⟨{B(sp)}, {B(be)}, {B(dl)}, [{', '.join(Rq(x) for x in yy)}], {Rq(sl)}, {Rq(tl)}, {Rq(th)},\n   {shape_text(shapes[i])}⟩"
chunks = [list(range(i, min(i + CHUNK, n8n))) for i in range(0, n8n, CHUNK)]
for ci, idx in enumerate(chunks):
    for red in ((False, True) if ci == 0 else (False,)):
        nm = f"UCBoxN8d_{TAG}_c{ci}{'_red' if red else ''}"
        body = ",\n  ".join(br_text(i, red and k == 3) for k, i in enumerate(idx))
        files[nm + ".lean"] = (f"import UCBoxTable_{TAG}\n/-! N8 (d), {TAG}, branches {idx[0]}..{idx[-1]} of the certificate (same order as UCN8Data_{TAG}). "
            + ("RED CONTROL: planted y0 - 10^6 in branch 3; ok must FAIL. " if red else "") + f"-/\n{hdr}namespace {NS}\n"
            + f"def brs_c{ci} : List Br := [\n  {body}]\nset_option maxHeartbeats 0 in\ntheorem n8d_ok_c{ci} : (brs_c{ci}.all fun b => chk (cfN8 b) b.sh table 0 1) = true := by decide +kernel\nend {NS}\n#print axioms {NS}.n8d_ok_c{ci}\n")
for red in (False, True):
    body = ",\n  ".join(f"⟨{Rq(f[1][0])}, {Rq(f[1][1])}, {Rq(f[1][2])}, {Rq(f[1][3] + (Fr(1, 100) if red and k == 0 else 0))},\n   {shape_text(shapes[n8n + k])}⟩" for k, f in enumerate(forms[n8n:]))
    nm = f"UCBoxN2_{TAG}{'_red' if red else ''}"
    files[nm + ".lean"] = (f"import UCBoxTable_{TAG}\n/-! N2, {TAG}: the 8 minorants sqrt(x h(x)) >= a phi + b h + c x + d on [0,1]. "
        + ("RED CONTROL: d of minorant 0 raised by 1/100; ok must FAIL. " if red else "") + f"-/\n{hdr}namespace {NS}\n"
        + f"def mins : List Mn := [\n  {body}]\nset_option maxHeartbeats 0 in\ntheorem n2_ok : (mins.all fun m => chk (cfN2 m) m.sh table 0 1) = true := by decide +kernel\nend {NS}\n#print axioms {NS}.n2_ok\n")
for fn, txt in files.items(): open(os.path.join(OUT, fn), 'w').write(txt)
json.dump({'chunks': len(chunks), 'subs': subs, 'files': {k: len(v) for k, v in files.items()}}, open(os.path.join(OUT, f'manifest_{TAG}.json'), 'w'), indent=1)
big = max(files.items(), key=lambda kv: len(kv[1]))
print(f"RESULT emit {len(files)} files to {OUT}; chunks {len(chunks)}; table pieces {len(subs)}; total {sum(map(len, files.values()))} bytes; largest {big[0]} {len(big[1])}")
