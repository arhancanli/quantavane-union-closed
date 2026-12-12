import UCThm62d3

/-! RED for UCThm62d3 (D2 step 31, 12 Dec 2026): the fixed-Theta average with the WRONG sign on t delta'(t)
(Lemma 5.2 (i) is C = delta - t delta'). Nothing makes t delta'(t) vanish, so this file MUST fail (ring). -/

open Finset
namespace UCThm62d3_red
open UCSubset UCThm62d3

theorem avg_fixed_wrongsign (d : ℕ) (f : Finset (Fin d) → ℝ) (D κ bm t : ℝ) :
    ∑ T, w d T t * Phi d f D κ bm T
      = (bm * d - D * f univ) * t + D * delta d f t - κ * (delta d f t + t * delta' d f t) := by
  rw [avg_fixed d f D κ bm t]; ring

end UCThm62d3_red
