import UCSeries2
open Real Finset UCSeries
-- RED: Lemma 7.2 (i) with the wrong value lam u + u, and (iv) with t halved
example {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : HasSum (fun k => cc k * u ^ k) (lam u + u) := lam_series h0 h1
example {ι : Type*} [Fintype ι] (μ X φ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hX0 : ∀ i, 0 ≤ X i)
    (hX1 : ∀ i, X i ≤ 1) (hφ0 : ∀ i, 0 ≤ φ i) (hφ : ∀ i, 0 < X i → X i < 1 → 0 < φ i) :
    ∑ i, ∑ j, μ i * μ j * (X j * binEntropy (X i) + X i * binEntropy (X j) - binEntropy (X i * X j))
      ≤ (∑ i, μ i * φ i) / 2 * ∑ i, μ i * omega (X i) (φ i) := EF_lower μ X φ hμ hX0 hX1 hφ0 hφ
