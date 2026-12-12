import UCThm62d3
import UCBeta

/-! UCThm62d4 (D2 step 31, 12 Dec 2026; hand-written): Theorem 6.2 (d) = NOTEBOOK 13.3 (e), the Theta-average.
With Theta of density K t^(-beta-1) on [a0, 1] (SU (6.3)), beta = 1 - D/kappa, b0 = a0^beta, K = beta b0/(1 - b0):
  int_{a0}^{1} E_S[Phi(S_t)] K t^(-beta-1) dt = (bm d - D f G) eta - (kappa - D)/(1 - b0) delta(a0),
  eta = int_{a0}^{1} t K t^(-beta-1) dt,
from avg_fixed (UCThm62d3) and Lemma 5.2 (ii) (UCBeta.lemma52_ii), f(empty) = 0. With lin_part this is
eta t0 H_G - eta (t0 + D) Delta H - W delta(a0), W = (kappa - D)/(1 - b0). -/

open Real Finset intervalIntegral MeasureTheory

namespace UCThm62d4
open UCSubset UCThm62d3

theorem avg_theta (d : ℕ) (f : Finset (Fin d) → ℝ) (hf0 : f ∅ = 0) (κ D a0 β b0 K bm : ℝ) (hκ : 0 < κ)
    (ha0 : 0 < a0) (ha1 : a0 < 1) (hβ : β = 1 - D / κ) (hb0 : b0 = a0 ^ β) (hb1 : b0 ≠ 1) (hK : K = β * b0 / (1 - b0)) :
    ∫ t in a0..1, (∑ T, w d T t * Phi d f D κ bm T) * (K * t ^ (-β - 1))
      = (bm * d - D * f univ) * (∫ t in a0..1, t * (K * t ^ (-β - 1))) - (κ - D) / (1 - b0) * delta d f a0 := by
  have hpos : ∀ t ∈ Set.uIcc a0 1, 0 < t := by
    intro t ht; rw [Set.uIcc_of_le ha1.le] at ht; exact lt_of_lt_of_le ha0 ht.1
  have hck : ContinuousOn (fun t : ℝ => K * t ^ (-β - 1)) (Set.uIcc a0 1) :=
    continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (hpos t ht).ne'))
  have hcd : Continuous (delta d f) :=
    continuous_iff_continuousAt.2 (fun t => (hasDerivAt_delta d f t).continuousAt)
  have hcd' : Continuous (delta' d f) := by
    have e : delta' d f = fun t => ∑ T, w' d T t * f T + f univ := by funext t; rfl
    rw [e]; exact (continuous_finsetSum _ (fun T _ => by show Continuous (fun t => w' d T t * f T); unfold w'; fun_prop)).add continuous_const
  have i1 : IntervalIntegrable (fun t : ℝ => t * (K * t ^ (-β - 1))) volume a0 1 :=
    (continuousOn_id.mul hck).intervalIntegrable
  have i2 : IntervalIntegrable (fun t : ℝ => delta d f t * (K * t ^ (-β - 1))) volume a0 1 :=
    (hcd.continuousOn.mul hck).intervalIntegrable
  have i3 : IntervalIntegrable (fun t : ℝ => (delta d f t - t * delta' d f t) * (K * t ^ (-β - 1))) volume a0 1 :=
    ((hcd.continuousOn.sub (continuousOn_id.mul hcd'.continuousOn)).mul hck).intervalIntegrable
  have hL := UCBeta.lemma52_ii κ D a0 β b0 K hκ ha0 ha1 hβ hb0 hb1 hK (delta d f) (delta' d f)
    (fun t _ => hasDerivAt_delta d f t) hcd'.continuousOn (delta_one d f hf0)
  have e1 : ∫ t in a0..1, (∑ T, w d T t * Phi d f D κ bm T) * (K * t ^ (-β - 1))
      = ∫ t in a0..1, ((bm * d - D * f univ) * (t * (K * t ^ (-β - 1)))
          + (D * (delta d f t * (K * t ^ (-β - 1))) - κ * ((delta d f t - t * delta' d f t) * (K * t ^ (-β - 1))))) := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    beta_reduce
    rw [avg_fixed]; ring
  rw [e1, intervalIntegral.integral_add, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  all_goals first
    | linear_combination (-1 : ℝ) * hL
    | exact i1.const_mul _
    | exact i2.const_mul _
    | exact i3.const_mul _
    | exact (i2.const_mul _).sub (i3.const_mul _)

end UCThm62d4

#print axioms UCThm62d4.avg_theta
