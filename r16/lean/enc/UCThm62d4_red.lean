import UCThm62d4

/-! RED for UCThm62d4 (D2 step 31, 12 Dec 2026): the Theta-average with the WRONG sign on W delta(a0). Nothing makes
delta(a0) vanish, so this file MUST fail (ring). -/

open Real Finset intervalIntegral MeasureTheory
namespace UCThm62d4_red
open UCSubset UCThm62d3 UCThm62d4

theorem avg_theta_wrongsign (d : ℕ) (f : Finset (Fin d) → ℝ) (hf0 : f ∅ = 0) (κ D a0 β b0 K bm : ℝ) (hκ : 0 < κ)
    (ha0 : 0 < a0) (ha1 : a0 < 1) (hβ : β = 1 - D / κ) (hb0 : b0 = a0 ^ β) (hb1 : b0 ≠ 1) (hK : K = β * b0 / (1 - b0)) :
    ∫ t in a0..1, (∑ T, w d T t * Phi d f D κ bm T) * (K * t ^ (-β - 1))
      = (bm * d - D * f univ) * (∫ t in a0..1, t * (K * t ^ (-β - 1))) + (κ - D) / (1 - b0) * delta d f a0 := by
  rw [avg_theta d f hf0 κ D a0 β b0 K bm hκ ha0 ha1 hβ hb0 hb1 hK]; ring

end UCThm62d4_red
