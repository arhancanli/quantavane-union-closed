# D2 step 37: generator + Program A for checks C3/C4 (App. A.7) -> UCPW34.lean (+ red control).
# Program A: exact Fraction re-check of every box condition (boxQ) + mpmath 50-digit check of every enclosure claim.
# Program B: the Lean kernel (UCPW34.c3_ok, c4_ok by decide +kernel; enclosures recomputed by UCEnc.logPt, Taylor n=32).
import sys, os
from fractions import Fraction as F
import mpmath as mp
mp.mp.dps = 50
D = os.path.dirname(os.path.abspath(__file__)); ENC = os.path.dirname(D)
KAP = F(39, 100); NT = 32; PAD = mp.mpf('2e-9'); S = 2**40
def hm(p):
    p = mp.mpf(p.numerator) / p.denominator
    return mp.mpf(0) if p <= 0 else -p*mp.log(p) - (1-p)*mp.log(1-p)
def lg(p): return mp.log(mp.mpf(p.numerator) / p.denominator)
def up(v): return F(int(mp.ceil((v + PAD) * S)), S)
def dn(v): return F(int(mp.floor((v - PAD) * S)), S)
def boxQ(a0, a1, ha, la, lb, x0, l0, x1, u1):
    K = KAP * (-(1 - x1) * lb - x1 * la - u1)
    return (0 <= x0 <= x1 <= F(1, 2) <= a0 <= a1 < 1 and 0 <= K and (a1 - x0) * (ha - l0) <= K)
def strip(a0, a1):
    ha, la, lb = up(hm(a0)), up(lg(a1)), up(lg(1 - a0))
    xs = []; x0 = F(0); l0 = F(0); st = F(1, 2**12)
    while x0 <= 1 - a0:
        if st < F(1, 2**40) or len(xs) > 300: return None
        x1 = x0 + st; u1 = up(hm(x1)); l1 = dn(hm(x1))
        if boxQ(a0, a1, ha, la, lb, x0, l0, x1, u1):
            xs.append((x1, l1, u1)); x0, l0 = x1, l1; st = min(st * 2, F(1, 8))
        else: st /= 2
    return (a1, ha, la, lb, xs)
strips = []; a = F(2, 3); w = F(1, 2**8); AE = F(9, 10)
while a <= AE:
    s = strip(a, a + w)
    if s is None: w /= 2; continue
    strips.append((a, s)); a = a + w; w = min(w * 2, F(1, 2**5))
assert a < 1
# Program A: independent re-check of every claim
nb = 0; bad = 0; prev = F(2, 3)
for a0, (a1, ha, la, lb, xs) in strips:
    assert a0 == prev; prev = a1
    bad += not (hm(a0) <= ha and lg(a1) <= la and lg(1 - a0) <= lb)
    x0, l0 = F(0), F(0)
    for (x1, l1, u1) in xs:
        nb += 1
        bad += not (boxQ(a0, a1, ha, la, lb, x0, l0, x1, u1) and l1 <= hm(x1) <= u1)
        x0, l0 = x1, l1
    bad += not (1 - a0 < x0)
bad += not (AE < prev)
H9, L9 = up(hm(F(9, 10))), dn(lg(F(9)))
bad += not (0 <= L9 and H9 <= KAP * F(4, 5) * L9)
minmarg = min(KAP * (-(1 - x1) * lb - x1 * la - u1) - (a1 - x0) * (ha - l0)
              for a0, (a1, ha, la, lb, xs) in strips for (x0, l0, _), (x1, _, u1) in zip([(F(0), F(0), 0)] + xs, xs))
print(f"PROGRAM_A strips={len(strips)} boxes={nb} bad={bad} a_end={float(prev):.6f} min_margin={float(minmarg):.3e} H9={float(H9):.6f} L9={float(L9):.6f}")
def q(v): return f"({v.numerator}/{v.denominator} : ℚ)"
def cert(red=False):
    out = []
    for i, (a0, (a1, ha, la, lb, xs)) in enumerate(strips):
        if red and i == 0: ha = ha - F(1, 1000)
        xl = ", ".join(f"({q(x)}, {q(l)}, {q(u)})" for x, l, u in xs)
        out.append(f"  ⟨{q(a1)}, {q(ha)}, {q(la)}, {q(lb)}, [{xl}]⟩")
    return "def c3cert : List St := [\n" + ",\n".join(out) + "]\n"
head = open(os.path.join(D, "UCPW34_head.lean")).read().replace("\nend UCPW34", "")
tail = f"""
def H9 : ℚ := {q(H9)}
def L9 : ℚ := {q(L9)}
theorem c3_ok : aok {NT} (9 / 10) (2 / 3) c3cert = true := by decide +kernel
theorem c4_ok : c4ok {NT} H9 L9 = true := by decide +kernel

/-- checks C3 and C4 of App. A.7: the KL form of PW(a) for every a ∈ [2/3, 1) and x ∈ [0, 1] -/
theorem kl_c34 (a : ℝ) (ha : 2 / 3 ≤ a) (ha1 : a < 1) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : G a x := by
  rcases le_total (1 - a) x with hx | hx
  · exact upper_part a x (by linarith) ha1 hx hx1
  · rcases le_total a (9 / 10) with h9 | h9
    · exact aok_sound {NT} (9 / 10) c3cert (2 / 3) c3_ok a x (by push_cast; linarith) (by push_cast; linarith) hx0 hx
    · exact c4_sound {NT} H9 L9 c4_ok a x h9 ha1 hx0 hx

end UCPW34
#print axioms UCPW34.kl_c34
"""
for name, red in (("UCPW34", False), ("UCPW34_red", True)):
    h2 = head if not red else head.replace("/-! UCPW34 (", "/-! UCPW34_red (RED CONTROL: first strip's h(a0) upper bound lowered by 1/1000; c3_ok must fail) (")
    open(os.path.join(ENC, name + ".lean"), "w").write(h2 + cert(red) + tail)
print("wrote", ENC + "/UCPW34.lean", os.path.getsize(os.path.join(ENC, "UCPW34.lean")), "bytes")
