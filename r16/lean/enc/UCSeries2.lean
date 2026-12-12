import UCSeries

/-! UCSeries2 (D2 step 23, 12 Dec 2026; hand-written): Lemma 7.2 (iv) of the paper (v7) for finite laws, with the
weight φ arbitrary (nonnegative, positive on (0,1)):
  nu x = x^2 - 2 x lam x + lam (x^2) = ∑_k cc k (x - x^k)^2  (`nu_series`),
  omega x f = nu x / f on (0,1), 0 at the ends,
  E_{μ⊗μ}[y h(x) + x h(y) - h(xy)] = ∑_k cc k (E(X - X^k))^2 ≤ t · E omega(X), t = E φ(X)   (`EF_lower`),
by the weighted Cauchy-Schwarz inequality per k (`cs_weighted`) and summation (hasSum_le). With Lemma 7.2 (ii)-(iii) this
is EF ≥ t (qL t - E omega(X)). Standard axioms only. -/

open Real Finset

namespace UCSeries

noncomputable def nu (x : ℝ) : ℝ := x ^ 2 - 2 * x * lam x + lam (x ^ 2)
noncomputable def omega (x f : ℝ) : ℝ := if 0 < x ∧ x < 1 then nu x / f else 0

theorem nu_series {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : HasSum (fun k => cc k * (x - x ^ k) ^ 2) (nu x) := by
  have hx := lam_series h0 h1
  have hx2 := lam_series (sq_nonneg x) (by nlinarith)
  have h := ((cc_sum.mul_right (x ^ 2)).sub (hx.mul_left (2 * x))).add hx2
  convert h using 1
  · funext k; rw [← pow_mul, mul_comm 2 k, pow_mul]; ring
  · simp only [nu]; ring

lemma cs_weighted {ι : Type*} [Fintype ι] (μ φ a b : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hφ : ∀ i, 0 ≤ φ i)
    (hb : ∀ i, 0 ≤ b i) (hab : ∀ i, a i ^ 2 ≤ φ i * b i) :
    (∑ i, μ i * a i) ^ 2 ≤ (∑ i, μ i * φ i) * ∑ i, μ i * b i := by
  have hfg : ∀ i, μ i * |a i| ≤ √(μ i * φ i) * √(μ i * b i) := by
    intro i
    rw [← Real.sqrt_mul (mul_nonneg (hμ i) (hφ i)),
      show μ i * |a i| = √((μ i * |a i|) ^ 2) from (Real.sqrt_sq (mul_nonneg (hμ i) (abs_nonneg _))).symm]
    apply Real.sqrt_le_sqrt
    have : |a i| ^ 2 ≤ φ i * b i := by rw [sq_abs]; exact hab i
    calc (μ i * |a i|) ^ 2 = μ i ^ 2 * |a i| ^ 2 := by ring
      _ ≤ μ i ^ 2 * (φ i * b i) := mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ = μ i * φ i * (μ i * b i) := by ring
  have h1 : |∑ i, μ i * a i| ≤ ∑ i, √(μ i * φ i) * √(μ i * b i) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by rw [abs_mul, abs_of_nonneg (hμ i)]; exact hfg i)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => √(μ i * φ i)) (fun i => √(μ i * b i))
  have hf2 : ∀ i, √(μ i * φ i) ^ 2 = μ i * φ i := fun i => Real.sq_sqrt (mul_nonneg (hμ i) (hφ i))
  have hg2 : ∀ i, √(μ i * b i) ^ 2 = μ i * b i := fun i => Real.sq_sqrt (mul_nonneg (hμ i) (hb i))
  simp only [hf2, hg2] at h2
  have h3 : 0 ≤ |∑ i, μ i * a i| := abs_nonneg _
  calc (∑ i, μ i * a i) ^ 2 = |∑ i, μ i * a i| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ i, √(μ i * φ i) * √(μ i * b i)) ^ 2 := by nlinarith
    _ ≤ _ := h2

theorem EF_lower {ι : Type*} [Fintype ι] (μ X φ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i) (hX0 : ∀ i, 0 ≤ X i)
    (hX1 : ∀ i, X i ≤ 1) (hφ0 : ∀ i, 0 ≤ φ i) (hφ : ∀ i, 0 < X i → X i < 1 → 0 < φ i) :
    ∑ i, ∑ j, μ i * μ j * (X j * binEntropy (X i) + X i * binEntropy (X j) - binEntropy (X i * X j))
      ≤ (∑ i, μ i * φ i) * ∑ i, μ i * omega (X i) (φ i) := by
  set bk : ℕ → ι → ℝ := fun k i => if 0 < X i ∧ X i < 1 then (X i - X i ^ k) ^ 2 / φ i else 0 with hbk
  have hser : ∀ i, HasSum (fun k => cc k * bk k i) (omega (X i) (φ i)) := by
    intro i
    by_cases hi : 0 < X i ∧ X i < 1
    · have := (nu_series (hX0 i) (hX1 i)).div_const (φ i)
      simp only [hbk, omega, hi, and_self, if_true]
      convert this using 1; funext k; ring
    · simp only [hbk, omega, hi, if_false, mul_zero]; exact hasSum_zero
  have hR : HasSum (fun k => (∑ i, μ i * φ i) * ∑ i, μ i * (cc k * bk k i))
      ((∑ i, μ i * φ i) * ∑ i, μ i * omega (X i) (φ i)) :=
    (hasSum_sum (fun i _ => (hser i).mul_left (μ i))).mul_left _
  refine hasSum_le (fun k => ?_) (EF_series μ X hX0 hX1) hR
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp [cc_zero]
  have hb : ∀ i, 0 ≤ bk k i := by
    intro i; simp only [hbk]; split_ifs with hi
    · exact div_nonneg (sq_nonneg _) (hφ0 i)
    · exact le_rfl
  have hab : ∀ i, (X i - X i ^ k) ^ 2 ≤ φ i * bk k i := by
    intro i; simp only [hbk]; split_ifs with hi
    · rw [mul_div_cancel₀ _ (hφ i hi.1 hi.2).ne']
    · have hx : X i = 0 ∨ X i = 1 := by
        rcases eq_or_lt_of_le (hX0 i) with h | h
        · exact Or.inl h.symm
        · exact Or.inr (le_antisymm (hX1 i) (not_lt.mp fun h' => hi ⟨h, h'⟩))
      rcases hx with h | h <;> simp [h, hk.ne']
  have hcs := cs_weighted μ φ (fun i => X i - X i ^ k) (bk k) hμ hφ0 hb hab
  have hcc := cc_nonneg k
  calc cc k * (∑ i, μ i * (X i - X i ^ k)) ^ 2 ≤ cc k * ((∑ i, μ i * φ i) * ∑ i, μ i * bk k i) :=
        mul_le_mul_of_nonneg_left hcs hcc
    _ = (∑ i, μ i * φ i) * ∑ i, μ i * (cc k * bk k i) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; apply sum_congr rfl; intro i _; ring

end UCSeries

#print axioms UCSeries.nu_series
#print axioms UCSeries.cs_weighted
#print axioms UCSeries.EF_lower
