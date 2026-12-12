import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! UCBeta (D2 step 23, 12 Dec 2026; hand-written): Lemma 5.2 (ii) of the paper (v7), the integration by parts.
For κ > 0, 0 < a0 < 1, β = 1 - D/κ, b0 = a0^β ≠ 1, K = β b0 / (1 - b0), density f(t) = K t^(-β-1) on [a0, 1], and any
δ that is differentiable on [a0, 1] with continuous derivative δ' and δ(1) = 0:
   κ ∫_{a0}^1 (δ(t) - t δ'(t)) f(t) dt - D ∫_{a0}^1 δ(t) f(t) dt = W δ(a0),   W = (κ - D)/(1 - b0)
(with C_H = δ - t δ' from Lemma 5.2 (i), this is κ E C_H(Θ) - D E δ(Θ) = W δ(a0)). Proof: t f(t) = K t^(-β) has
derivative -β f(t); integrate t f δ' by parts; κ(1 - β) = D and κ K a0^(-β) = κβ/(1 - b0) = W. Standard axioms only. -/

open Real Set intervalIntegral

namespace UCBeta

theorem lemma52_ii (κ D a0 β b0 K : ℝ) (hκ : 0 < κ) (ha0 : 0 < a0) (ha1 : a0 < 1)
    (hβ : β = 1 - D / κ) (hb0 : b0 = a0 ^ β) (hb1 : b0 ≠ 1) (hK : K = β * b0 / (1 - b0))
    (δ δ' : ℝ → ℝ) (hd : ∀ t ∈ uIcc a0 1, HasDerivAt δ (δ' t) t) (hd' : ContinuousOn δ' (uIcc a0 1))
    (hδ1 : δ 1 = 0) :
    κ * (∫ t in a0..1, (δ t - t * δ' t) * (K * t ^ (-β - 1))) - D * (∫ t in a0..1, δ t * (K * t ^ (-β - 1)))
      = (κ - D) / (1 - b0) * δ a0 := by
  have hI : uIcc a0 1 = Icc a0 1 := uIcc_of_le ha1.le
  have hpos : ∀ t ∈ uIcc a0 1, 0 < t := by intro t ht; rw [hI] at ht; exact lt_of_lt_of_le ha0 ht.1
  have hcδ : ContinuousOn δ (uIcc a0 1) := fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hcp : ∀ p : ℝ, ContinuousOn (fun t : ℝ => t ^ p) (uIcc a0 1) := fun p =>
    ContinuousOn.rpow_const continuousOn_id (fun t ht => Or.inl (hpos t ht).ne')
  have hcf : ContinuousOn (fun t => K * t ^ (-β - 1)) (uIcc a0 1) := continuousOn_const.mul (hcp _)
  have hcg : ContinuousOn (fun t => K * t ^ (-β)) (uIcc a0 1) := continuousOn_const.mul (hcp _)
  have hcg' : ContinuousOn (fun t => K * ((-β) * t ^ (-β - 1))) (uIcc a0 1) :=
    continuousOn_const.mul (continuousOn_const.mul (hcp _))
  have hgd : ∀ t ∈ Ioo (min a0 1) (max a0 1), HasDerivAt (fun t => K * t ^ (-β)) (K * ((-β) * t ^ (-β - 1))) t := by
    intro t ht
    have ht' : t ∈ uIcc a0 1 := Ioo_subset_Icc_self ht
    exact (Real.hasDerivAt_rpow_const (Or.inl (hpos t ht').ne')).const_mul K
  have hδd : ∀ t ∈ Ioo (min a0 1) (max a0 1), HasDerivAt δ (δ' t) t := fun t ht => hd t (Ioo_subset_Icc_self ht)
  have hIBP := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hcg hcδ hgd hδd hcg'.intervalIntegrable
    hd'.intervalIntegrable
  have hsplit : (∫ t in a0..1, (δ t - t * δ' t) * (K * t ^ (-β - 1)))
      = (∫ t in a0..1, δ t * (K * t ^ (-β - 1))) - ∫ t in a0..1, K * t ^ (-β) * δ' t := by
    have i1 : IntervalIntegrable (fun t => δ t * (K * t ^ (-β - 1))) MeasureTheory.volume a0 1 :=
      (hcδ.mul hcf).intervalIntegrable
    have i2 : IntervalIntegrable (fun t => K * t ^ (-β) * δ' t) MeasureTheory.volume a0 1 :=
      (hcg.mul hd').intervalIntegrable
    rw [← integral_sub i1 i2]
    apply integral_congr; intro t ht
    have h0 := (hpos t ht).ne'
    simp only
    rw [Real.rpow_sub_one h0]; field_simp
  have h3 : (∫ t in a0..1, K * ((-β) * t ^ (-β - 1)) * δ t) = -β * ∫ t in a0..1, δ t * (K * t ^ (-β - 1)) := by
    rw [← integral_const_mul]; apply integral_congr; intro t _; simp only; ring
  have hβ' : κ * β = κ - D := by rw [hβ]; field_simp
  have hb0pos : 0 < b0 := by rw [hb0]; exact Real.rpow_pos_of_pos ha0 _
  have h1b : 1 - b0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hb1)
  have hk : κ * (K * a0 ^ (-β)) = (κ - D) / (1 - b0) := by
    rw [Real.rpow_neg ha0.le, ← hb0, hK, ← hβ']; field_simp
  rw [hsplit, hIBP, h3, hδ1]
  linear_combination (δ a0) * hk - (∫ t in a0..1, δ t * (K * t ^ (-β - 1))) * hβ'

end UCBeta

#print axioms UCBeta.lemma52_ii
