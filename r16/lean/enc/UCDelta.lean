import UCSubset

/-! UCDelta (D2 step 36, 12 Dec 2026; hand-written): the core inequality of the δ(a0) bound for Theorem JB (e)
(paper proof r16/ROUND16.md, step 36). With N ~ Bin(d, 1-t), P_j = P(N > j) ∈ [0,1], Σ_{j<d} P_j = E N = d(1-t), and for
one order σ the prefix increments u_j = f(S(j+1,σ)) - f(S(j,σ)), the order-σ part of δ(t) is Σ_j u_j (P_j - (1-t)), and
for every real e*:
  Σ_j u_j (P_j - (1-t)) ≤ (t - 1/2) Σ_j (u_j - e*) + (1/2) Σ_j |u_j - e*|        (`delta_core`)
(Σ_j (u_j - e*) = f(G) - d e* = ΔH; u_j - e* = x^σ at position j). Glue to UCSubset.delta (prefix law + binomial mean): pending. -/

open Real Finset

namespace UCDelta

theorem delta_core (d : ℕ) (t estar : ℝ) (u P : ℕ → ℝ) (hP0 : ∀ j, 0 ≤ P j) (hP1 : ∀ j, P j ≤ 1)
    (hsum : ∑ j ∈ range d, P j = d * (1 - t)) :
    ∑ j ∈ range d, u j * (P j - (1 - t))
      ≤ (t - 1 / 2) * ∑ j ∈ range d, (u j - estar) + (1 / 2) * ∑ j ∈ range d, |u j - estar| := by
  have key : ∀ j ∈ range d, u j * (P j - (1 - t))
      ≤ (t - 1 / 2) * (u j - estar) + (1 / 2) * |u j - estar| + estar * (P j - (1 - t)) := by
    intro j _
    rcases le_total 0 (u j - estar) with h | h
    · rw [abs_of_nonneg h]; nlinarith [hP0 j, hP1 j, mul_nonneg h (sub_nonneg.2 (hP1 j))]
    · rw [abs_of_nonpos h]; nlinarith [hP0 j, hP1 j, mul_nonneg (neg_nonneg.2 h) (hP0 j)]
  have hs := sum_le_sum key
  have e1 : ∑ j ∈ range d, ((t - 1 / 2) * (u j - estar) + (1 / 2) * |u j - estar| + estar * (P j - (1 - t)))
      = (t - 1 / 2) * ∑ j ∈ range d, (u j - estar) + (1 / 2) * ∑ j ∈ range d, |u j - estar|
        + estar * (∑ j ∈ range d, P j - d * (1 - t)) := by
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    congr 1
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  rw [e1, hsum, sub_self, mul_zero, add_zero] at hs
  exact hs

/-- averaged over orders (weights ρ σ ≥ 0, Σ ρ = 1): the same bound with E_σ Σ_j |x^σ_j| (the triangle-inequality form) -/
theorem delta_core_avg {ι : Type} [Fintype ι] (d : ℕ) (t estar : ℝ) (ρ : ι → ℝ) (hρ : ∀ σ, 0 ≤ ρ σ)
    (u : ι → ℕ → ℝ) (P : ℕ → ℝ) (hP0 : ∀ j, 0 ≤ P j) (hP1 : ∀ j, P j ≤ 1)
    (hsum : ∑ j ∈ range d, P j = d * (1 - t)) :
    ∑ σ, ρ σ * ∑ j ∈ range d, u σ j * (P j - (1 - t))
      ≤ (t - 1 / 2) * ∑ σ, ρ σ * ∑ j ∈ range d, (u σ j - estar)
        + (1 / 2) * ∑ σ, ρ σ * ∑ j ∈ range d, |u σ j - estar| := by
  have h := fun σ => mul_le_mul_of_nonneg_left (delta_core d t estar (u σ) P hP0 hP1 hsum) (hρ σ)
  have hs := sum_le_sum (fun σ (_ : σ ∈ (univ : Finset ι)) => h σ)
  have e : ∑ σ, ρ σ * ((t - 1 / 2) * ∑ j ∈ range d, (u σ j - estar) + (1 / 2) * ∑ j ∈ range d, |u σ j - estar|)
      = (t - 1 / 2) * ∑ σ, ρ σ * ∑ j ∈ range d, (u σ j - estar)
        + (1 / 2) * ∑ σ, ρ σ * ∑ j ∈ range d, |u σ j - estar| := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro σ _; ring
  rw [e] at hs; exact hs

end UCDelta

#print axioms UCDelta.delta_core
#print axioms UCDelta.delta_core_avg
