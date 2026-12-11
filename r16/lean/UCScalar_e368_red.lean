import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Union-closed, round 16, e368_red: scalar layer of the certificate in exact rational arithmetic.
RED control: eps raised to 3681/10000000 with the same Psi; n5 must FAIL.
eps = 3681/10000000, Psi = 1549/100000, theta = 23, mu = 14/5, e1 = 1/200.
Inputs (hypotheses): Gamma0 in [Glo, Ghi] and m = 1 - c* in [mlo, mhi], outward-rounded rational enclosures from Program A
(certA_r16.py constant block, python-flint Arb at 160 bits). The box certificates N8, N2, N4 are checked by Programs A and B, not here. -/

namespace UCr16_e368_red

/-- N5: Gamma0 - Psi - 2 eps theta > 0. -/
theorem n5 (G : ℝ) (hG : (16209166560315517352919515486198349/500000000000000000000000000000000000 : ℝ) ≤ G) :
    0 < G - (1549/100000 : ℝ) - 2 * (3681/10000000 : ℝ) * (23/1 : ℝ) := by
  linarith

/-- N4 analytic part: theta >= 12.5 mu q with q = 2m - 1. -/
theorem n4_theta (m : ℝ) (hm : m ≤ (3085573700166011017208977223990451/5000000000000000000000000000000000 : ℝ)) :
    0 < (23/1 : ℝ) - 25 / 2 * (14/5 : ℝ) * (2 * m - 1) := by
  linarith

/-- N4 analytic part: P_m = mu (2 (m - eps) - 1) - m - Gamma0 + Psi > 0 and e1 * 3.92 mu q < P_m. -/
theorem n4_pm (G m : ℝ) (hG : G ≤ (16209166560315517352919515487198349/500000000000000000000000000000000000 : ℝ)) (hm1 : (3085573700166011017208977223980451/5000000000000000000000000000000000 : ℝ) ≤ m) (hm2 : m ≤ (3085573700166011017208977223990451/5000000000000000000000000000000000 : ℝ)) :
    0 < (14/5 : ℝ) * (2 * (m - (3681/10000000 : ℝ)) - 1) - m - G + (1549/100000 : ℝ) ∧
    (1/200 : ℝ) * (98 / 25) * (14/5 : ℝ) * (2 * m - 1) <
      (14/5 : ℝ) * (2 * (m - (3681/10000000 : ℝ)) - 1) - m - G + (1549/100000 : ℝ) := by
  constructor <;> nlinarith

/-- The scalar layer at eps = 3681/10000000: all four conditions together. -/
theorem scalar_layer (G m : ℝ) (hG1 : (16209166560315517352919515486198349/500000000000000000000000000000000000 : ℝ) ≤ G) (hG2 : G ≤ (16209166560315517352919515487198349/500000000000000000000000000000000000 : ℝ))
    (hm1 : (3085573700166011017208977223980451/5000000000000000000000000000000000 : ℝ) ≤ m) (hm2 : m ≤ (3085573700166011017208977223990451/5000000000000000000000000000000000 : ℝ)) :
    0 < G - (1549/100000 : ℝ) - 2 * (3681/10000000 : ℝ) * (23/1 : ℝ) ∧
    0 < (23/1 : ℝ) - 25 / 2 * (14/5 : ℝ) * (2 * m - 1) ∧
    0 < (14/5 : ℝ) * (2 * (m - (3681/10000000 : ℝ)) - 1) - m - G + (1549/100000 : ℝ) ∧
    (1/200 : ℝ) * (98 / 25) * (14/5 : ℝ) * (2 * m - 1) <
      (14/5 : ℝ) * (2 * (m - (3681/10000000 : ℝ)) - 1) - m - G + (1549/100000 : ℝ) :=
  ⟨n5 G hG1, n4_theta m hm2, (n4_pm G m hG2 hm1 hm2).1, (n4_pm G m hG2 hm1 hm2).2⟩

end UCr16_e368_red

#print axioms UCr16_e368_red.scalar_layer
