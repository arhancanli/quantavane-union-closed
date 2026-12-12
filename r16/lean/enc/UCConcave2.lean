import UCConcave

/-! Lemma 4.4 consequences (D2 step 22, 12 Dec 2026, hand-written): y h(x) + x h(y) ≤ 2 √(xy) h(√(xy)) on (0,1]², and
SU's reduction lem:prodred: h(t²) ≥ c t h(t) on [0,1] implies h(xy) ≥ (c/2)(y h(x) + x h(y)) (with c = 809/500 this is (I6)). -/

open Real

namespace UCReduction

theorem prod_sqrt_ineq {x y : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1) :
    y * binEntropy x + x * binEntropy y ≤ 2 * sqrt (x * y) * binEntropy (sqrt (x * y)) := by
  have hu : 0 ≤ -log x := neg_nonneg.2 (log_nonpos hx.le hx1)
  have hv : 0 ≤ -log y := neg_nonneg.2 (log_nonpos hy.le hy1)
  have hm := Gfun_midpoint hu hv
  unfold Gfun at hm
  set m := (-log x + -log y) / 2 with hm_def
  set w := exp (-m) with hw_def
  have hw : 0 < w := exp_pos _
  have ex : exp (-(-log x)) = x := by rw [neg_neg, exp_log hx]
  have ey : exp (-(-log y)) = y := by rw [neg_neg, exp_log hy]
  have ex' : exp (-log x) = x⁻¹ := by rw [exp_neg, exp_log hx]
  have ey' : exp (-log y) = y⁻¹ := by rw [exp_neg, exp_log hy]
  have em : exp m = w⁻¹ := by rw [hw_def, exp_neg, inv_inv]
  rw [ex, ey, ex', ey', em] at hm
  have hww : w * w = x * y := by
    rw [hw_def, ← exp_add, show -m + -m = -(-log x) + -(-log y) by rw [hm_def]; ring, exp_add, ex, ey]
  have hsq : sqrt (x * y) = w := by rw [← hww]; exact sqrt_mul_self hw.le
  rw [hsq]
  have h5 := mul_le_mul_of_nonneg_left hm (le_of_lt (mul_pos hx hy))
  have l1 : x * y * (x⁻¹ * binEntropy x + y⁻¹ * binEntropy y) = y * binEntropy x + x * binEntropy y := by
    rw [show x * y * (x⁻¹ * binEntropy x + y⁻¹ * binEntropy y)
        = (x * x⁻¹) * (y * binEntropy x) + (y * y⁻¹) * (x * binEntropy y) by ring,
      mul_inv_cancel₀ hx.ne', mul_inv_cancel₀ hy.ne', one_mul, one_mul]
  have l2 : x * y * (2 * (w⁻¹ * binEntropy w)) = 2 * w * binEntropy w := by
    rw [← hww, show w * w * (2 * (w⁻¹ * binEntropy w)) = 2 * w * ((w * w⁻¹) * binEntropy w) by ring,
      mul_inv_cancel₀ hw.ne', one_mul]
  linarith

/-- SU Lemma lem:prodred (paper Sec. 3.4 / Lemma 4.4 use): h(t²) ≥ c t h(t) on [0,1] ⇒ h(xy) ≥ (c/2)(y h(x) + x h(y)). -/
theorem prodred (c : ℝ) (hc : 0 ≤ c) (H : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → c * t * binEntropy t ≤ binEntropy (t * t))
    {x y : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1) :
    c / 2 * (y * binEntropy x + x * binEntropy y) ≤ binEntropy (x * y) := by
  have hs := prod_sqrt_ineq hx hx1 hy hy1
  have hw0 : 0 ≤ sqrt (x * y) := sqrt_nonneg _
  have hw1 : sqrt (x * y) ≤ 1 := by
    calc sqrt (x * y) ≤ sqrt 1 := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 := sqrt_one
  have hsq : sqrt (x * y) * sqrt (x * y) = x * y := mul_self_sqrt (by positivity)
  have h6 := H _ hw0 hw1
  rw [hsq] at h6
  have h7 := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ c / 2)
  linarith

end UCReduction

#print axioms UCReduction.prod_sqrt_ineq
#print axioms UCReduction.prodred
