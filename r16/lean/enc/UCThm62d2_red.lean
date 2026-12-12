import UCThm62d2

/-! RED for UCThm62d2 (D2 step 30, 12 Dec 2026): the total-correlation term with the WRONG sign (+ κ TC instead of
- κ TC). Nothing fixes the sign of κ TC here, so this file MUST fail (linarith). -/

open Real Finset

namespace UCThm62d2_red
open UCEntropy UCProto UCFibre UCThm62c UCThm62d UCThm62d2

theorem real13_1_tc_wrongsign {n N g : ℕ} (hNg : N ≤ g) (hgn : g ≤ n) (p : (Fin n → Bool) → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1) {κ C : ℝ} {R : ℝ → ℝ} (hI8 : I8 κ C R) (m : ℝ)
    (hfib : ∑ k ∈ Ico N n, fibT n p N m k ≤ 0) :
    ∑ k ∈ Ico N g, aT n p C R m k + κ * TCg n N g p + ∑ k ∈ Ico g n, tT n p m k ≤ 0 := by
  have h := real13_1_tc hNg hgn p hp hp1 hI8 m hfib
  linarith

end UCThm62d2_red
