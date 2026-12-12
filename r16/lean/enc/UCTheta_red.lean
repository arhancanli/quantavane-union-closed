import UCThm62d4

/-! UCTheta (D2 step 35, 12 Dec 2026; hand-written): Theorem 6.2 (d)-(e), the Theta-integration
(NOTEBOOK 13.3 (e); paper proof r16/ROUND16.md, step 35).
`mass_one`: the density K t^(-beta-1) of Theta (SU (6.3)) has mass 1 on [a0, 1] (beta > 0, b0 = a0^beta, K = beta b0/(1-b0)).
`theta_bracket`: if the fixed-Theta inequality lin(t) <= B holds for every t in [a0, 1], with
lin(t) = (bm d - D f univ) t + D delta(t) - kappa (delta(t) - t delta'(t)) and B constant in t, then
  (bm d - D f univ) eta - (kappa - D)/(1 - b0) delta(a0) <= B,   eta = int_{a0}^{1} t K t^(-beta-1) dt,
by integral monotonicity against the nonnegative density, `mass_one`, and `UCThm62d4.avg_theta` (Lemma 5.2 (ii)). -/

open Real Finset intervalIntegral MeasureTheory

namespace UCTheta_red
open UCSubset UCThm62d3

theorem mass_one (a0 β b0 K : ℝ) (ha0 : 0 < a0) (ha1 : a0 < 1) (hβ0 : 0 < β) (hb0 : b0 = a0 ^ β) (hb1 : b0 ≠ 1)
    (hK : K = β * b0 / (1 - b0)) :
    ∫ t in a0..1, K * t ^ (-β - 1) = 2 := by
  have h0 : (0:ℝ) ∉ Set.uIcc a0 1 := by
    rw [Set.uIcc_of_le ha1.le]; intro h; exact absurd h.1 (not_le.2 ha0)
  have hb0pos : 0 < b0 := by rw [hb0]; exact Real.rpow_pos_of_pos ha0 β
  have h1 : (1:ℝ) - b0 ≠ 0 := sub_ne_zero.2 (Ne.symm hb1)
  have hne : -β - 1 ≠ -1 := by intro h; linarith
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨hne, h0⟩)]
  have e : -β - 1 + 1 = -β := by ring
  rw [e, Real.one_rpow, Real.rpow_neg ha0.le, ← hb0, hK]
  have hβne : β ≠ 0 := hβ0.ne'
  have hb0ne : b0 ≠ 0 := hb0pos.ne'
  first
    | (field_simp; ring)
    | field_simp
    | (rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero h1 (neg_ne_zero.2 hβne))]; field_simp; ring)

theorem theta_bracket (n : ℕ) (f : Finset (Fin n) → ℝ) (hf0 : f ∅ = 0) (κ D a0 β b0 K bm B : ℝ) (hκ : 0 < κ)
    (ha0 : 0 < a0) (ha1 : a0 < 1) (hβ : β = 1 - D / κ) (hβ0 : 0 < β) (hb0 : b0 = a0 ^ β) (hb1 : b0 ≠ 1)
    (hK : K = β * b0 / (1 - b0))
    (hfix : ∀ t : ℝ, a0 ≤ t → t ≤ 1 →
      (bm * n - D * f univ) * t + D * delta n f t - κ * (delta n f t - t * delta' n f t) ≤ B) :
    (bm * n - D * f univ) * (∫ t in a0..1, t * (K * t ^ (-β - 1))) - (κ - D) / (1 - b0) * delta n f a0 ≤ B := by
  have hb0pos : 0 < b0 := by rw [hb0]; exact Real.rpow_pos_of_pos ha0 β
  have hb0lt : b0 < 1 := by rw [hb0]; exact Real.rpow_lt_one ha0.le ha1 hβ0
  have hK0 : 0 ≤ K := by
    rw [hK]; exact div_nonneg (mul_nonneg hβ0.le hb0pos.le) (by linarith)
  have hpos : ∀ t ∈ Set.uIcc a0 1, 0 < t := by
    intro t ht; rw [Set.uIcc_of_le ha1.le] at ht; exact lt_of_lt_of_le ha0 ht.1
  have hck : ContinuousOn (fun t : ℝ => K * t ^ (-β - 1)) (Set.uIcc a0 1) :=
    continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (hpos t ht).ne'))
  have hcd : Continuous (delta n f) :=
    continuous_iff_continuousAt.2 (fun t => (hasDerivAt_delta n f t).continuousAt)
  have hcd' : Continuous (delta' n f) := by
    have e : delta' n f = fun t => ∑ T, w' n T t * f T + f univ := by funext t; rfl
    rw [e]; exact (continuous_finsetSum _ (fun T _ => by show Continuous (fun t => w' n T t * f T); unfold w'; fun_prop)).add continuous_const
  have hlc : Continuous (fun t : ℝ => (bm * n - D * f univ) * t + D * delta n f t - κ * (delta n f t - t * delta' n f t)) := by
    first
      | fun_prop
      | exact ((continuous_const.mul continuous_id).add (continuous_const.mul hcd)).sub
          (continuous_const.mul (hcd.sub (continuous_id.mul hcd')))
  have hlin : IntervalIntegrable (fun t : ℝ => ((bm * n - D * f univ) * t + D * delta n f t
      - κ * (delta n f t - t * delta' n f t)) * (K * t ^ (-β - 1))) volume a0 1 :=
    (hlc.continuousOn.mul hck).intervalIntegrable
  have hBi : IntervalIntegrable (fun t : ℝ => B * (K * t ^ (-β - 1))) volume a0 1 :=
    (continuousOn_const.mul hck).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on ha1.le hlin hBi (fun t ht =>
    mul_le_mul_of_nonneg_right (hfix t ht.1 ht.2) (mul_nonneg hK0 (Real.rpow_nonneg (by linarith [ht.1]) _)))
  rw [intervalIntegral.integral_const_mul, mass_one a0 β b0 K ha0 ha1 hβ0 hb0 hb1 hK, mul_one] at hmono
  have hth := UCThm62d4.avg_theta n f hf0 κ D a0 β b0 K bm hκ ha0 ha1 hβ hb0 hb1 hK
  have e : ∫ t in a0..1, (∑ T, w n T t * Phi n f D κ bm T) * (K * t ^ (-β - 1))
      = ∫ t in a0..1, ((bm * n - D * f univ) * t + D * delta n f t
          - κ * (delta n f t - t * delta' n f t)) * (K * t ^ (-β - 1)) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    beta_reduce
    rw [avg_fixed]
  rw [e] at hth
  linarith

end UCTheta_red

#print axioms UCTheta_red.mass_one
#print axioms UCTheta_red.theta_bracket
