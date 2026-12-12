import UCJ

/-! Union-closed e369, Lemma 4.1 consequences: tau of the manuscript lies in (0, 1/2] for r in [0.6909, 0.691]
(the root enclosure 0.69090773872540775 < r < 0.69090773872540776 is inside), E_K J >= 0 for every finite CIID
coupling, and the gap g >= 0 of Lemma 4.2 (a) once EF >= 0. -/

namespace UCJ2_red
open UCJ

theorem tau_bounds {r : ℝ} (hr0 : 69 / 100 ≤ r) (hr1 : r ≤ 691 / 1000) :
    0 < (1 / 2 - r ^ 2) / (r ^ 2 * (1 - r) ^ 2) ∧ (1 / 2 - r ^ 2) / (r ^ 2 * (1 - r) ^ 2) ≤ 1 / 2 := by
  have hd : 0 < r ^ 2 * (1 - r) ^ 2 := by
    have : 0 < 1 - r := by linarith
    positivity
  have hn : 0 < 1 / 2 - r ^ 2 := by nlinarith
  refine ⟨div_pos hn hd, ?_⟩
  rw [div_le_iff₀ hd]
  have hs : 0 ≤ r - 6909 / 10000 := by linarith
  have hs1 : r - 6909 / 10000 ≤ 1 / 10000 := by linarith
  nlinarith [mul_nonneg hs hs, mul_nonneg (mul_nonneg hs hs) hs, mul_nonneg (mul_nonneg hs hs) (mul_nonneg hs hs),
    mul_nonneg hs (sub_nonneg.mpr hs1)]

/-- E_K J >= 0 for a finite CIID coupling: weights nu on the auxiliary values, conditional laws mu z on a finite
support S, points X x in [0,1]. -/
theorem EKJ_nonneg {ζ ι : Type*} (Z : Finset ζ) (S : Finset ι) (ν : ζ → ℝ) (μ : ζ → ι → ℝ) (X : ι → ℝ)
    {τ L : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1 / 2) (hL : 0 < L) (hν : ∀ z, 0 ≤ ν z) (hμ : ∀ z x, 0 ≤ μ z x)
    (hX0 : ∀ x, 0 ≤ X x) (hX1 : ∀ x, X x ≤ 1) :
    0 ≤ ∑ z ∈ Z, ν z * ∑ x ∈ S, ∑ y ∈ S, μ z x * μ z y * J τ L (X x) (X y) := by
  apply Finset.sum_nonneg; intro z _
  apply mul_nonneg (hν z)
  apply Finset.sum_nonneg; intro x _
  apply Finset.sum_nonneg; intro y _
  exact mul_nonneg (mul_nonneg (hμ z x) (hμ z y)) (lemma41 hτ0 hτ hL (hX0 x) (hX1 x) (hX0 y) (hX1 y))

/-- Lemma 4.2 (a) sign: g = EF + q E_K J + qL Var(t_Z) (UCReduction.local_a, with E_K J = V - L E[t_Z^2] by
UCRedLocal.ekj_eq) is >= 0 when EF >= 0, E_K J >= 0 (Lemma 4.1), q, L >= 0 and t^2 <= E[t_Z^2] (Jensen). -/
theorem gap_nonneg (q L U V s e t Et2 : ℝ) (hEF : 0 ≤ U + q * L * t ^ 2 - 2 * s * e) (hJ : 0 ≤ V - L * Et2)
    (hq : 0 ≤ q) (hL : 0 ≤ L) (hvar : t ^ 2 ≤ Et2) : 0 ≤ U + q * V - 2 * s * e := by
  nlinarith [mul_nonneg hq hJ, mul_nonneg (mul_nonneg hq hL) (sub_nonneg.mpr hvar)]

end UCJ2_red

#print axioms UCJ2_red.tau_bounds
#print axioms UCJ2_red.EKJ_nonneg
#print axioms UCJ2_red.gap_nonneg
