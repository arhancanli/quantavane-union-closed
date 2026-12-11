# D2 12 Dec 2026: write the Lean form of the round-16 scalar layer (N5 + analytic part of N4) for one params file.
# Rational enclosures of Gamma0 and m = 1 - c* come from Program A's own constant block (Arb, 160 bits), rounded OUTWARD.
# Usage: python -I gen_lean_scalar.py params_r16_<tag>.json <tag> [red_eps]
import sys, re
src = open('certA_r16.py').read()
cut = src.index('assert beta_ > 0 and A0 + Bp > 0')
tag = sys.argv[2]; red = sys.argv[3] if len(sys.argv) > 3 else None
sys.argv = ['certA_r16.py', sys.argv[1], 'none']
g = {}; exec(compile(src[:cut], 'certA_head', 'exec'), g)
Fr, A = g['Fr'], g['A']
def outlo(x): v = Fr(x.lower().str(35, radius=False)) - Fr(1, 10**30); assert A(v) <= x.lower(); return v
def outhi(x): v = Fr(x.upper().str(35, radius=False)) + Fr(1, 10**30); assert A(v) >= x.upper(); return v
G, m = g['Gamma0'], g['m']
Glo, Ghi, mlo, mhi = outlo(G), outhi(G), outlo(m), outhi(m)
eps, Psi, th, mu, e1 = g['EPS'], g['PSI'], g['TH'], g['MU'], g['E1']
def q(x): x = Fr(x); return f"({x.numerator}/{x.denominator} : ℝ)"
def file(e, name, note):
    return f"""import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Union-closed, round 16, {name}: scalar layer of the certificate in exact rational arithmetic.
{note}
eps = {e}, Psi = {Psi}, theta = {th}, mu = {mu}, e1 = {e1}.
Inputs (hypotheses): Gamma0 in [Glo, Ghi] and m = 1 - c* in [mlo, mhi], outward-rounded rational enclosures from Program A
(certA_r16.py constant block, python-flint Arb at 160 bits). The box certificates N8, N2, N4 are checked by Programs A and B, not here. -/

namespace UCr16_{name}

/-- N5: Gamma0 - Psi - 2 eps theta > 0. -/
theorem n5 (G : ℝ) (hG : {q(Glo)} ≤ G) :
    0 < G - {q(Psi)} - 2 * {q(e)} * {q(th)} := by
  linarith

/-- N4 analytic part: theta >= 12.5 mu q with q = 2m - 1. -/
theorem n4_theta (m : ℝ) (hm : m ≤ {q(mhi)}) :
    0 < {q(th)} - 25 / 2 * {q(mu)} * (2 * m - 1) := by
  linarith

/-- N4 analytic part: P_m = mu (2 (m - eps) - 1) - m - Gamma0 + Psi > 0 and e1 * 3.92 mu q < P_m. -/
theorem n4_pm (G m : ℝ) (hG : G ≤ {q(Ghi)}) (hm1 : {q(mlo)} ≤ m) (hm2 : m ≤ {q(mhi)}) :
    0 < {q(mu)} * (2 * (m - {q(e)}) - 1) - m - G + {q(Psi)} ∧
    {q(e1)} * (98 / 25) * {q(mu)} * (2 * m - 1) <
      {q(mu)} * (2 * (m - {q(e)}) - 1) - m - G + {q(Psi)} := by
  constructor <;> nlinarith

/-- The scalar layer at eps = {e}: all four conditions together. -/
theorem scalar_layer (G m : ℝ) (hG1 : {q(Glo)} ≤ G) (hG2 : G ≤ {q(Ghi)})
    (hm1 : {q(mlo)} ≤ m) (hm2 : m ≤ {q(mhi)}) :
    0 < G - {q(Psi)} - 2 * {q(e)} * {q(th)} ∧
    0 < {q(th)} - 25 / 2 * {q(mu)} * (2 * m - 1) ∧
    0 < {q(mu)} * (2 * (m - {q(e)}) - 1) - m - G + {q(Psi)} ∧
    {q(e1)} * (98 / 25) * {q(mu)} * (2 * m - 1) <
      {q(mu)} * (2 * (m - {q(e)}) - 1) - m - G + {q(Psi)} :=
  ⟨n5 G hG1, n4_theta m hm2, (n4_pm G m hG2 hm1 hm2).1, (n4_pm G m hG2 hm1 hm2).2⟩

end UCr16_{name}

#print axioms UCr16_{name}.scalar_layer
"""
nm = tag
open(f'lean/UCScalar_{nm}.lean', 'w').write(file(eps, nm, "GREEN file: must compile with the standard axioms only."))
if red:
    open(f'lean/UCScalar_{nm}_red.lean', 'w').write(file(Fr(red), nm + '_red', f"RED control: eps raised to {red} with the same Psi; n5 must FAIL."))
print(f"RESULT lean written {nm}: Gamma0 in [{float(Glo):.15g}, {float(Ghi):.15g}] m in [{float(mlo):.17g}, {float(mhi):.17g}] N5 margin {float(Glo - Psi - 2*eps*th):.6e}")
