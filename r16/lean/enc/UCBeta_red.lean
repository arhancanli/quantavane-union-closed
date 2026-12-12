import UCBeta
open Real Set intervalIntegral UCBeta
-- RED: Lemma 5.2 (ii) with W doubled
example (κ D a0 β b0 K : ℝ) (hκ : 0 < κ) (ha0 : 0 < a0) (ha1 : a0 < 1)
    (hβ : β = 1 - D / κ) (hb0 : b0 = a0 ^ β) (hb1 : b0 ≠ 1) (hK : K = β * b0 / (1 - b0))
    (δ δ' : ℝ → ℝ) (hd : ∀ t ∈ uIcc a0 1, HasDerivAt δ (δ' t) t) (hd' : ContinuousOn δ' (uIcc a0 1))
    (hδ1 : δ 1 = 0) :
    κ * (∫ t in a0..1, (δ t - t * δ' t) * (K * t ^ (-β - 1))) - D * (∫ t in a0..1, δ t * (K * t ^ (-β - 1)))
      = 2 * ((κ - D) / (1 - b0)) * δ a0 := lemma52_ii κ D a0 β b0 K hκ ha0 ha1 hβ hb0 hb1 hK δ δ' hd hd' hδ1
